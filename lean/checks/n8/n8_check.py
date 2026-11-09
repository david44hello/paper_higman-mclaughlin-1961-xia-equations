#!/usr/bin/env python3
# n8_check.py - independent check of the n = 8 example (sigma = 2, p = 73, the plane PG(2,8)) of Section 3.2
# Author: Dave Goel. Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
## version 0.20 (plane vectors = 8 shifts; other 8 = negatives)
## version 0.10 (written from Section 2 of the paper only, without reading the first program n8_bruteforce.py)
#
# Usage: nice -n 19 python3 n8_check.py --run      (report to stdout)
#        python3 n8_check.py --test                 (field self-tests)
# Definitions used (paper v3.80, Section 1 display (L1)-(L4), Section 2 Definition "norm-free system"), n = 8, sigma = 2:
#   (L1) y_{s+2} = y_s^3 (all s mod 8);  (L2) y_s y_{s+4} = -1 (s = 0..3);  (L3) sum_t y_t y_{s+t} = 0 (s = 0..3);
#   (L4) sum_t (-1)^t y_t y_{2s-t} = (y_s + y_{s+4}) * sum_t (-1)^t y_t (s = 0..3).
#   Xia's system = (L1)-(L4), y in F_{3^{n/sigma}} = F_81.  Norm-free system = (L1), (L3), R(4) := sum_t y_t y_{t+4} = 1, (L4).
#   Plane: p = 73, H = subgroup of order 9 of F_73^*, C_s = gamma^s H with gamma^2 H = 3H (so 3 C_s = C_{s+2}),
#   eta_s = sum_{x in C_s} zeta^x for a primitive 73rd root of unity zeta, y_s = 8 eta_s reduced mod 3 (here: in F_{3^12}).
# Field construction (my own): F_81 = F_3[x]/(f4), F_{3^12} = F_3[x]/(f12), f4, f12 = first irreducible monic in MY search
# order (coefficients low first, itertools.product order); F_81 embeds in F_{3^12} by x -> each root of f4.

import argparse
import itertools
import sys
from collections import defaultdict

N, SIGMA, P_PLANE = 8, 2, 73
HALF = N // 2
FIRST_PROGRAM_F12 = (2, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 1)  # the modulus of n8_bruteforce.py: mine must differ


class Field:
    """GF(3^d) = F_3[x]/(modulus); elements are tuples of d coefficients, low first."""

    def __init__(self, modulus):
        self.modulus = tuple(modulus)
        self.degree = len(modulus) - 1
        self.zero = (0,) * self.degree
        self.one = (1,) + (0,) * (self.degree - 1)

    def const(self, value):
        return ((value % 3),) + (0,) * (self.degree - 1)

    def gen(self):
        return (0, 1) + (0,) * (self.degree - 2)

    def add(self, left, right):
        return tuple((a + b) % 3 for a, b in zip(left, right))

    def neg(self, value):
        return tuple((-a) % 3 for a in value)

    def mul(self, left, right):
        product = [0] * (2 * self.degree - 1)
        for i, a in enumerate(left):
            if a:
                for j, b in enumerate(right):
                    product[i + j] += a * b
        return self.reduce(product)

    def reduce(self, coefficients):
        work = [c % 3 for c in coefficients]
        for top in range(len(work) - 1, self.degree - 1, -1):
            lead = work[top]
            if lead:
                for j, m in enumerate(self.modulus):
                    work[top - self.degree + j] = (work[top - self.degree + j] - lead * m) % 3
        return tuple(work[: self.degree]) + (0,) * max(0, self.degree - len(work))

    def power(self, base, exponent):
        result, square = self.one, base
        while exponent:
            if exponent & 1:
                result = self.mul(result, square)
            square = self.mul(square, square)
            exponent >>= 1
        return result

    def total(self, values):
        result = self.zero
        for value in values:
            result = self.add(result, value)
        return result

    def elements(self):
        return [tuple(coeffs) for coeffs in itertools.product(range(3), repeat=self.degree)]


def poly_remainder(dividend, divisor):
    """Remainder of dividend by a monic divisor over F_3 (lists low first)."""
    work = [c % 3 for c in dividend]
    shift = len(divisor) - 1
    for top in range(len(work) - 1, shift - 1, -1):
        lead = work[top]
        if lead:
            for j, d in enumerate(divisor):
                work[top - shift + j] = (work[top - shift + j] - lead * d) % 3
    return work[:shift]


def is_irreducible(poly):
    """Trial division by every monic polynomial of degree 1 .. deg/2."""
    degree = len(poly) - 1
    for small in range(1, degree // 2 + 1):
        for lower in itertools.product(range(3), repeat=small):
            if not any(poly_remainder(poly, list(lower) + [1])):
                return False
    return True


def first_irreducible(degree):
    for lower in itertools.product(range(3), repeat=degree):
        if lower[0] and is_irreducible(list(lower) + [1]):
            return tuple(lower) + (1,)
    sys.exit(f"FAIL: no irreducible polynomial of degree {degree}")


def show(value):
    terms = [f"{c}" if k == 0 else (f"{'' if c == 1 else c}x" + (f"^{k}" if k > 1 else "")) for k, c in enumerate(value) if c]
    return "+".join(terms) if terms else "0"


# ---------- the systems in F_81 ----------

def vector_from_pair(field, y0, y1):
    """(L1) with sigma = 2: y_{2k} = y0^(3^k), y_{2k+1} = y1^(3^k)."""
    vector = [None] * N
    for k in range(HALF):
        vector[2 * k] = field.power(y0, 3 ** k)
        vector[2 * k + 1] = field.power(y1, 3 ** k)
    return vector


def satisfies_l1(field, y):
    return all(y[(s + SIGMA) % N] == field.power(y[s], 3) for s in range(N))


def autocorrelation(field, y, shift):
    return field.total(field.mul(y[t], y[(t + shift) % N]) for t in range(N))


def alternating_sum(field, y):
    return field.total(y[t] if t % 2 == 0 else field.neg(y[t]) for t in range(N))


def satisfies_l3(field, y):
    return all(autocorrelation(field, y, s) == field.zero for s in range(HALF))


def satisfies_l4(field, y):
    alt = alternating_sum(field, y)
    for s in range(HALF):
        left = field.total(field.mul(y[t], y[(2 * s - t) % N]) if t % 2 == 0 else field.neg(field.mul(y[t], y[(2 * s - t) % N]))
                           for t in range(N))
        if left != field.mul(field.add(y[s], y[s + HALF]), alt):
            return False
    return True


def satisfies_l2(field, y):
    return all(field.mul(y[s], y[s + HALF]) == field.const(-1) for s in range(HALF))


def norm_free(field, y):
    return satisfies_l1(field, y) and satisfies_l3(field, y) and autocorrelation(field, y, HALF) == field.one and satisfies_l4(field, y)


def xia(field, y):
    return satisfies_l1(field, y) and satisfies_l2(field, y) and satisfies_l3(field, y) and satisfies_l4(field, y)


def solve(field):
    """All y in F_81^8 with (L1) (so y is fixed by (y0, y1)); the norm-free and Xia solution lists."""
    free, full = [], []
    for y0 in field.elements():
        for y1 in field.elements():
            y = vector_from_pair(field, y0, y1)
            if norm_free(field, y):
                free.append(tuple(y))
            if xia(field, y):
                full.append(tuple(y))
    return free, full


# ---------- Fourier values on the 4th roots of unity (the fibre) ----------

def square_root_of_minus_one(field):
    roots = [value for value in field.elements() if field.mul(value, value) == field.const(-1)]
    return roots[0]


def fourier(field, y, xi):
    return field.total(field.mul(y[t], field.power(xi, t)) for t in range(N))


def as_gaussian(field, value, imag):
    """Write an element of F_9 = F_3(i) as 'a+bi' (a, b in F_3)."""
    for a in range(3):
        for b in range(3):
            if field.add(field.const(a), field.mul(field.const(b), imag)) == value:
                return f"{a}+{b}i"
    return "NOT-IN-F9(" + show(value) + ")"


def fibre_key(field, y, imag):
    points = [field.one, field.const(-1), imag, field.neg(imag)]
    return tuple(as_gaussian(field, fourier(field, y, xi), imag) for xi in points)


def norm_q(field, value):
    """N(x) = x * x^Q, Q = 3^(m/2) = 9 (F_81 over F_9)."""
    return field.mul(value, field.power(value, 9))


# ---------- the plane PG(2,8): Gauss periods in F_{3^12} ----------

def subgroup_h():
    return sorted(x for x in range(1, P_PLANE) if pow(x, N + 1, P_PLANE) == 1)


def coset_of(element, subgroup):
    return frozenset((element * h) % P_PLANE for h in subgroup)


def gamma_choices(subgroup):
    """Coset representatives gamma with gamma^2 H = 3H and gamma H of order 8 in F_73^*/H."""
    target, seen, found = coset_of(3, subgroup), set(), []
    for gamma in range(1, P_PLANE):
        coset = coset_of(gamma, subgroup)
        if coset in seen:
            continue
        seen.add(coset)
        if coset_of(gamma * gamma, subgroup) == target and coset_of(pow(gamma, 4, P_PLANE), subgroup) != coset_of(1, subgroup):
            found.append(gamma)
    return found


def primitive_73rd_roots(big):
    """All 72 primitive 73rd roots of unity in F_{3^12} (73 | 3^12 - 1)."""
    cofactor = (3 ** 12 - 1) // P_PLANE
    for candidate in big.elements_iter():
        zeta = big.power(candidate, cofactor)
        if zeta != big.one:
            return [big.power(zeta, k) for k in range(1, P_PLANE)]
    sys.exit("FAIL: no 73rd root of unity found")


def gauss_vector(big, zeta_powers, subgroup, gamma):
    vector = []
    for s in range(N):
        coset = coset_of(pow(gamma, s, P_PLANE), subgroup)
        eta = big.total(zeta_powers[x] for x in coset)
        vector.append(big.mul(big.const(N), eta))
    return vector


def embeddings(small, big):
    """Every field map F_81 -> F_{3^12}: x -> a root of f4 in F_{3^12}; returned as dicts big -> small."""
    cofactor = (3 ** 12 - 1) // 80
    generator = None
    for candidate in big.elements_iter():
        h = big.power(candidate, cofactor)
        if big.power(h, 40) != big.one and big.power(h, 16) != big.one:
            generator = h
            break
    subfield = [big.zero] + [big.power(generator, k) for k in range(80)]
    roots = [r for r in subfield if big.total(big.mul(big.const(c), big.power(r, k)) for k, c in enumerate(small.modulus)) == big.zero]
    maps = []
    for root in roots:
        image = {}
        for value in small.elements():
            image[big.total(big.mul(big.const(c), big.power(root, k)) for k, c in enumerate(value))] = value
        maps.append(image)
    return maps


class BigField(Field):
    def elements_iter(self):
        for coeffs in itertools.product(range(3), repeat=self.degree):
            if any(coeffs):
                yield tuple(coeffs)


# ---------- report ----------

def report_systems(small, free, full):
    print(f"F_81 = F_3[x]/({show(small.modulus)}); elements printed as polynomials in x (the class of x).")
    print(f"(1) norm-free system ((L1), (L3), R(4) = 1, (L4)): {len(free)} solutions (Theorem A for n = 8: 4(3^2-1) = 32).")
    print(f"(2) Xia's system ((L1)-(L4)): {len(full)} solutions.")
    by_norms = [y for y in free if norm_q(small, y[0]) == small.const(-1) and norm_q(small, y[1]) == small.const(-1)]
    print(f"    cross-check Section 2: norm-free solutions with N(y0) = N(y1) = -1: {len(by_norms)}; same set as Xia's: {set(by_norms) == set(full)}")
    signs = defaultdict(int)
    for y in free:
        signs[as_gaussian(small, alternating_sum(small, y), square_root_of_minus_one(small))] += 1
    print(f"    S = sum (-1)^t y_t over the norm-free solutions: {dict(signs)} (Proposition prop:fourier, 2.4 in v3.80: S^2 = 1)")


def report_plane(small, big, full):
    subgroup = subgroup_h()
    gammas = gamma_choices(subgroup)
    zetas = primitive_73rd_roots(big)
    maps = embeddings(small, big)
    print(f"(3) Plane PG(2,8): p = 73, H = {subgroup}; gamma choices (gamma^2 H = 3H, order 8): {gammas}")
    print(f"    F_3^12 = F_3[x]/({show(big.modulus)}); embeddings of F_81: {len(maps)}; primitive 73rd roots: {len(zetas)}")
    hits, vectors, outside = 0, set(), 0
    for gamma in gammas:
        for k in range(len(zetas)):
            powers = {x: big.power(zetas[k], x) for x in range(P_PLANE)}
            vector_big = gauss_vector(big, powers, subgroup, gamma)
            for image in maps:
                if any(value not in image for value in vector_big):
                    outside += 1
                    continue
                vector = tuple(image[value] for value in vector_big)
                vectors.add(vector)
                hits += vector in set(full)
    total = len(gammas) * len(zetas) * len(maps)
    print(f"    {total} (gamma, zeta, embedding) choices: Gauss-period vector outside F_81 in {outside}; solves Xia's system in {hits}.")
    print(f"    distinct Gauss-period vectors: {len(vectors)}; all among Xia's {len(full)}: {vectors <= set(full)}; equal to Xia's set: {vectors == set(full)}")
    return vectors


def report_structure(small, free, full, plane):
    """Which of Xia's solutions the plane gives: shifts of one vector; the rest are their negatives."""
    one = sorted(plane)[0]
    shifts = {tuple(one[(s + b) % N] for s in range(N)) for b in range(N)}
    negatives = {tuple(small.neg(v) for v in y) for y in plane}
    print(f"    the {len(plane)} plane vectors = the {len(shifts)} shifts y_s -> y_(s+b) of one of them: {shifts == plane}")
    print(f"    the other {len(set(full) - plane)} Xia solutions = the negatives -y of the plane vectors: {negatives == set(full) - plane}")
    print(f"    sum_t y_t: plane vectors {sorted({show(small.total(y)) for y in plane})}, the others "
          f"{sorted({show(small.total(y)) for y in set(full) - plane})} (n * sum of all periods = -n = 1 in F_3)")
    print(f"    norm-free set closed under y -> -y: {set(free) == {tuple(small.neg(v) for v in y) for y in free}}")


def report_fibres(small, free, full, plane_vectors):
    imag = square_root_of_minus_one(small)
    print(f"(4) Fibres (same values of y^(xi) = sum_t y_t xi^t on xi = 1, -1, i, -i; i = {show(imag)}, i^2 = -1; values a+bi in F_9):")
    for label, solutions in (("Xia's system", full), ("norm-free system", free)):
        groups = defaultdict(list)
        for y in solutions:
            groups[fibre_key(small, y, imag)].append(y)
        print(f"    {label}: {len(solutions)} solutions in {len(groups)} fibres, sizes {sorted(len(g) for g in groups.values())}")
        for key in sorted(groups):
            inside = sum(1 for y in groups[key] if y in plane_vectors)
            marks = f"   (Gauss-period vectors of the plane here: {inside})"
            print(f"      fibre (y^(1), y^(-1), y^(i), y^(-i)) = {key}: {len(groups[key])}{marks}")
            if label == "Xia's system":
                for y in groups[key]:
                    tag = "  <- a Gauss-period vector of PG(2,8)" if y in plane_vectors else ""
                    print(f"         y0 = {show(y[0]):>14}   y1 = {show(y[1]):>14}{tag}")


def main_check():
    small = Field(first_irreducible(4))
    big = BigField(first_irreducible(12))
    if big.modulus == FIRST_PROGRAM_F12:
        sys.exit("FAIL: my F_3^12 modulus equals that of n8_bruteforce.py; pick another search order")
    free, full = solve(small)
    report_systems(small, free, full)
    plane_vectors = report_plane(small, big, full)
    report_structure(small, free, full, plane_vectors)
    report_fibres(small, free, full, plane_vectors)


def run_tests():
    small = Field(first_irreducible(4))
    checks = [
        ("f4 irreducible", is_irreducible(list(small.modulus))),
        ("x^4+1 reducible over F_3", not is_irreducible([1, 0, 0, 0, 1])),
        ("every element of F_81 satisfies a^81 = a", all(small.power(a, 81) == a for a in small.elements())),
        ("every nonzero element has a^80 = 1", all(small.power(a, 80) == small.one for a in small.elements() if a != small.zero)),
        ("multiplication commutes on a sample", all(small.mul(a, b) == small.mul(b, a) for a in small.elements()[:20] for b in small.elements()[:20])),
        ("i^2 = -1 exists in F_81", small.mul(square_root_of_minus_one(small), square_root_of_minus_one(small)) == small.const(-1)),
        ("H has 9 elements", len(subgroup_h()) == 9),
        ("PG(2,8) coset table: 3 C_s = C_{s+2} for the first gamma", check_cosets()),
    ]
    for name, ok in checks:
        print(("PASS " if ok else "FAIL ") + name)
    sys.exit(0 if all(ok for _name, ok in checks) else 1)


def check_cosets():
    subgroup = subgroup_h()
    gamma = gamma_choices(subgroup)[0]
    cosets = [coset_of(pow(gamma, s, P_PLANE), subgroup) for s in range(N)]
    return len(set(cosets)) == N and all(frozenset((3 * x) % P_PLANE for x in cosets[s]) == cosets[(s + 2) % N] for s in range(N))


def main():
    parser = argparse.ArgumentParser(description="Independent check of the n = 8 example.")
    parser.add_argument("--run", action="store_true", help="solve both systems and check the plane PG(2,8)")
    parser.add_argument("--test", action="store_true", help="field and coset self-tests")
    args = parser.parse_args()
    if args.test:
        run_tests()
    if not args.run:
        parser.error("give --run or --test")
    main_check()


if __name__ == "__main__":
    main()
