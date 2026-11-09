#!/usr/bin/env python3
# n8_bruteforce.py - the worked example n = 8 (sigma = 2) of Section 3.2: brute force, independent of the paper's theory
# Author: Dave Goel. Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
# version 0.10 (the second, independent program is n8_check.py)
# What it does: (1) builds F_{3^12} (contains the 73rd roots of unity, 73 = 8^2+8+1) by log tables; (2) brute-forces all
# (y0, y1) in F_81^2, sets y_{2k} = y0^(3^k), y_{2k+1} = y1^(3^k) (that is (L1) with sigma = 2), and counts the norm-free
# system [(L3), R(4) = 1, (L4)] and Xia's system [+ (L2)]; (3) builds the Gauss-period vector of the plane PG(2,8)
# (H = subgroup of order 9 of F_73^x) and checks that it is one of Xia's solutions.
# Usage: python3 n8_bruteforce.py        (no flags; --test runs the self-checks only)
import sys
from itertools import product

P3 = 3
DEG = 12
N_ORDER = 8
P_PLANE = N_ORDER * N_ORDER + N_ORDER + 1  # 73
SIGMA = 2


def poly_mulmod(a, b, mod):
    """Multiply two F_3 polynomials (lists, low degree first) modulo monic mod."""
    prod = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                prod[i + j] = (prod[i + j] + ai * bj) % P3
    deg = len(mod) - 1
    for k in range(len(prod) - 1, deg - 1, -1):
        c = prod[k]
        if c:
            for j in range(deg + 1):
                prod[k - deg + j] = (prod[k - deg + j] - c * mod[j]) % P3
    return (prod + [0] * deg)[:deg]


def find_primitive_modulus():
    """Return a monic degree-12 polynomial over F_3 for which x is a primitive element (order 3^12 - 1)."""
    from sympy import Poly, symbols, GF  # noqa: F401  (sympy only to test irreducibility)
    xs = symbols('x')
    order = P3 ** DEG - 1
    prime_factors = [2, 5, 7, 13, 73]  # 3^12 - 1 = 531440 = 2^4 * 5 * 7 * 13 * 73
    assert all(order % q == 0 for q in prime_factors)
    for coeffs in product(range(P3), repeat=DEG):
        if coeffs[0] == 0:
            continue
        mod = list(coeffs) + [1]
        if not Poly(list(reversed(mod)), xs, modulus=P3).is_irreducible:
            continue
        if all(field_pow_poly([0, 1], order // q, mod) != one_poly() for q in prime_factors):
            return mod
    raise SystemExit('no primitive modulus found')


def one_poly():
    return [1] + [0] * (DEG - 1)


def field_pow_poly(base, exp, mod):
    result, b = one_poly(), (base + [0] * DEG)[:DEG]
    while exp:
        if exp & 1:
            result = poly_mulmod(result, b, mod)
        b = poly_mulmod(b, b, mod)
        exp >>= 1
    return result


def encode(poly):
    return sum(c * P3 ** i for i, c in enumerate(poly))


def build_tables(mod):
    """exp/log tables of F_{3^12} with generator x; elements encoded as base-3 integers."""
    order = P3 ** DEG - 1
    exp_t = [0] * order
    log_t = {}
    cur = one_poly()
    for k in range(order):
        e = encode(cur)
        exp_t[k] = e
        log_t[e] = k
        cur = poly_mulmod(cur, [0, 1], mod)
    assert len(log_t) == order, 'x is not primitive'
    return exp_t, log_t


class Field:
    """F_{3^12} with log tables; 0 is encoded as 0."""

    def __init__(self, mod):
        self.order = P3 ** DEG - 1
        self.exp_t, self.log_t = build_tables(mod)

    def mul(self, a, b):
        if a == 0 or b == 0:
            return 0
        return self.exp_t[(self.log_t[a] + self.log_t[b]) % self.order]

    def add(self, a, b):
        out, place = 0, 1
        while a or b:
            out += ((a % 3 + b % 3) % 3) * place
            a //= 3
            b //= 3
            place *= 3
        return out

    def neg(self, a):
        return self.mul(a, self.exp_t[self.order // 2])  # -1 = x^((3^12-1)/2)

    def power(self, a, e):
        if a == 0:
            return 0 if e else self.exp_t[0]
        return self.exp_t[(self.log_t[a] * e) % self.order]

    def one(self):
        return self.exp_t[0]


def y_from_pair(fld, y0, y1):
    """(L1) with sigma = 2: y_{2k} = y0^(3^k), y_{2k+1} = y1^(3^k), k = 0..3."""
    y = [0] * N_ORDER
    for k in range(N_ORDER // 2):
        y[2 * k] = fld.power(y0, 3 ** k)
        y[2 * k + 1] = fld.power(y1, 3 ** k)
    return y


def autocorr(fld, y, s):
    acc = 0
    for t in range(N_ORDER):
        acc = fld.add(acc, fld.mul(y[t], y[(t + s) % N_ORDER]))
    return acc


def check_l1(fld, y):
    return all(y[(s + SIGMA) % N_ORDER] == fld.power(y[s], 3) for s in range(N_ORDER))


def check_l3_and_sum(fld, y):
    """(L3) R(s) = 0 for s = 0..n/2-1, and R(n/2) = 1 (the sum of (L2))."""
    if any(autocorr(fld, y, s) != 0 for s in range(N_ORDER // 2)):
        return False
    return autocorr(fld, y, N_ORDER // 2) == fld.one()


def check_l4(fld, y):
    signed = [y[t] if t % 2 == 0 else fld.neg(y[t]) for t in range(N_ORDER)]
    big_s = 0
    for v in signed:
        big_s = fld.add(big_s, v)
    for s in range(N_ORDER // 2):
        lhs = 0
        for t in range(N_ORDER):
            lhs = fld.add(lhs, fld.mul(signed[t], y[(2 * s - t) % N_ORDER]))
        rhs = fld.mul(fld.add(y[s], y[s + N_ORDER // 2]), big_s)
        if lhs != rhs:
            return False
    return True


def check_l2(fld, y):
    minus_one = fld.neg(fld.one())
    return all(fld.mul(y[s], y[s + N_ORDER // 2]) == minus_one for s in range(N_ORDER // 2))


def f81_elements(fld):
    """The 81 elements of F_81 inside F_{3^12}: 0 and beta^k, beta = x^((3^12-1)/80)."""
    step = fld.order // 80
    return [0] + [fld.exp_t[(step * k) % fld.order] for k in range(80)]


def brute_force(fld):
    elems = f81_elements(fld)
    normfree, xia = [], []
    for y0 in elems:
        for y1 in elems:
            y = y_from_pair(fld, y0, y1)
            if check_l3_and_sum(fld, y) and check_l4(fld, y):
                normfree.append(y)
                if check_l2(fld, y):
                    xia.append(y)
    return normfree, xia


def plane_gauss_vector(fld):
    """y_s = n * eta_s reduced mod 3, cosets C_s = gamma^s H with gamma^sigma H = 3H."""
    gen = next(g for g in range(2, P_PLANE) if len({pow(g, k, P_PLANE) for k in range(P_PLANE - 1)}) == P_PLANE - 1)
    subgroup = {pow(gen, N_ORDER * k, P_PLANE) for k in range(N_ORDER + 1)}
    assert len(subgroup) == N_ORDER + 1

    def coset_index(x, gamma):
        for s in range(N_ORDER):
            if (x * pow(pow(gamma, s, P_PLANE), -1, P_PLANE)) % P_PLANE in subgroup:
                return s
        raise ValueError

    gamma = next(pow(gen, j, P_PLANE) for j in range(1, N_ORDER) if j % 2 == 1
                 and (3 * pow(pow(gen, j, P_PLANE), -SIGMA, P_PLANE)) % P_PLANE in subgroup)
    assert coset_index(3, gamma) == SIGMA
    zeta = fld.exp_t[fld.order // P_PLANE]
    cosets = [[x for x in range(1, P_PLANE) if coset_index(x, gamma) == s] for s in range(N_ORDER)]
    y = []
    for cs in cosets:
        eta = 0
        for x in cs:
            eta = fld.add(eta, fld.power(zeta, x))
        y.append(fld.mul(fld.exp_t[0] if N_ORDER % 3 == 1 else fld.neg(fld.one()), eta))  # n = 8 = -1 mod 3
    return y, sorted(subgroup), gamma


def main_example():
    mod = find_primitive_modulus()
    fld = Field(mod)
    normfree, xia = brute_force(fld)
    plane_y, subgroup, gamma = plane_gauss_vector(fld)
    print(f'modulus (low degree first): {mod}')
    print(f'norm-free system, n = 8, sigma = 2: {len(normfree)} solutions (Theorem A predicts 4*(3^2-1) = 32)')
    print(f"Xia's system, n = 8, sigma = 2: {len(xia)} solutions")
    print(f'H = {subgroup}; gamma = {gamma}')
    print(f'plane vector solves (L1): {check_l1(fld, plane_y)}, norm-free: {check_l3_and_sum(fld, plane_y) and check_l4(fld, plane_y)}, (L2): {check_l2(fld, plane_y)}')
    print(f'plane vector is among the brute-force Xia solutions: {plane_y in xia}')
    return len(normfree), len(xia), plane_y in xia


def main():
    if '--test' in sys.argv:
        fld = Field(find_primitive_modulus())
        assert fld.mul(fld.one(), fld.one()) == fld.one()
        assert fld.add(fld.one(), fld.neg(fld.one())) == 0
        assert len(set(f81_elements(fld))) == 81
        assert all(fld.power(e, 81) == e for e in f81_elements(fld))
        print('tests ok')
        return
    main_example()


if __name__ == '__main__':
    main()
