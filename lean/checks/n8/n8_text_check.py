#!/usr/bin/env python3
# n8_text_check.py - check every claim of v4.00 Section 3.2 (worked example n = 8) and the n = 8 fibre sentence of
# Section 5 numerically, on all 32 norm-free solutions and for every choice of xi0 of order 8
# Author: Dave Goel. Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
## version 0.20 (the two cases theta^4 = iota / -iota, no delta)
## version 0.10 (uses the field of n8_check.py)
#
# Usage: nice -n 19 python3 n8_text_check.py      (prints PASS/FAIL per claim, exit 1 on any FAIL)

import sys
from collections import Counter
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import n8_check as base  # noqa: E402

CHECKS = Counter()
FAILS = []


def claim(name, ok):
    CHECKS[name] += 1
    if not ok:
        FAILS.append(name)


def order(field, value):
    power, count = value, 1
    while power != field.one:
        power, count = field.mul(power, value), count + 1
    return count


def inv(field, value):
    return field.power(value, 79)


def check_one(field, y, xi0, plane):
    mul, neg, add, pw = field.mul, field.neg, field.add, field.power
    one, minus = field.one, field.const(-1)
    iota = pw(xi0, 2)
    hat = lambda xi: base.fourier(field, y, xi)
    theta, s_sign, eps = hat(xi0), hat(minus), hat(one)
    claim("iota^2 = -1 and xi0^6 = -iota", mul(iota, iota) == minus and pw(xi0, 6) == neg(iota))
    claim("theta^8 = -1 (theta of order 16, in F_81)", pw(theta, 8) == minus and order(field, theta) == 16)
    claim("S and eps are signs", s_sign in (one, minus) and eps in (one, minus))
    table = {pw(xi0, 3): neg(mul(iota, pw(theta, 3))), pw(xi0, 7): neg(inv(field, theta)), pw(xi0, 5): neg(mul(iota, inv(field, pw(theta, 3)))),
             iota: neg(mul(mul(s_sign, iota), inv(field, pw(theta, 2)))), neg(iota): mul(mul(s_sign, iota), pw(theta, 2))}
    claim("table: all five derived values of yhat", all(hat(xi) == value for xi, value in table.items()))
    claim("closing condition (xi0^3)^6 yhat(xi0^3)^3 = theta", mul(pw(pw(xi0, 3), 6), pw(hat(pw(xi0, 3)), 3)) == theta)
    lower = [one, minus, iota, neg(iota)]
    top = [xi0, pw(xi0, 3), pw(xi0, 5), pw(xi0, 7)]
    y_plus = neg(field.total(hat(xi) for xi in lower))
    y_minus = neg(field.total(hat(xi) for xi in top))
    half = field.const(2)  # 1/2 = 2 in F_3
    claim("y0+ = lower-layer sum = (y0 + conj y0)/2", y_plus == mul(half, add(y[0], pw(y[0], 9))))
    claim("y0- = top-layer sum = (y0 - conj y0)/2", y_minus == mul(half, add(y[0], neg(pw(y[0], 9)))))
    claim("N(y0) = (y0+)^2 - (y0-)^2", base.norm_q(field, y[0]) == add(mul(y_plus, y_plus), neg(mul(y_minus, y_minus))))
    theta4 = pw(theta, 4)
    delta = one if theta4 == iota else (minus if theta4 == neg(iota) else None)
    claim("theta^4 = delta iota, delta = +-1", delta is not None)
    if delta is None:
        return
    tau = pw(theta, 2)
    claim("tau = theta^2 has order 8, tau^2 = delta iota", order(field, tau) == 8 and mul(tau, tau) == mul(delta, iota))
    claim("theta^-1 = -theta^7 = -delta iota theta^3", inv(field, theta) == neg(pw(theta, 7)) == neg(mul(mul(delta, iota), pw(theta, 3))))
    claim("theta^-3 = -theta^5 = -delta iota theta", inv(field, pw(theta, 3)) == neg(pw(theta, 5)) == neg(mul(mul(delta, iota), theta)))
    claim("tau^-1 = -delta iota tau", inv(field, tau) == neg(mul(mul(delta, iota), tau)))
    one_minus_delta = add(one, neg(delta))
    claim("y0- = -(1-delta)(theta - iota theta^3)", y_minus == neg(mul(one_minus_delta, add(theta, neg(mul(iota, pw(theta, 3)))))))
    claim("y0+ = -(eps + S + S tau (iota - delta))", y_plus == neg(add(add(eps, s_sign), mul(mul(s_sign, tau), add(iota, neg(delta))))))
    xia_norm0 = base.norm_q(field, y[0]) == minus
    xia_norm1 = base.norm_q(field, y[1]) == minus
    rule = mul(mul(s_sign, eps), theta4) == neg(iota)
    claim("N(y0) = -1 <=> S yhat(1) theta^4 = -iota", xia_norm0 == rule)
    claim("N(y1) = -1 <=> the same condition", xia_norm1 == rule)
    claim("delta = 1: N(y0) = -1 <=> eps = -S; delta = -1: <=> eps = S",
          xia_norm0 == ((eps == neg(s_sign)) if delta == one else (eps == s_sign)))
    top_part = add(theta, neg(mul(iota, pw(theta, 3))))
    if delta == one:  # case theta^4 = iota
        claim("case theta^4 = iota: theta^-2 = -iota tau", inv(field, tau) == neg(mul(iota, tau)))
        claim("case theta^4 = iota: y0- = 0", y_minus == field.zero)
        claim("case theta^4 = iota: y0+ = -(eps + S + S tau (iota - 1))", y_plus == neg(add(add(eps, s_sign), mul(mul(s_sign, tau), add(iota, minus)))))
        claim("case theta^4 = iota: N(y0) = -1 <=> eps = -S", xia_norm0 == (eps == neg(s_sign)))
    else:  # case theta^4 = -iota
        claim("case theta^4 = -iota: theta^-1 = iota theta^3, theta^-3 = iota theta, theta^-2 = iota tau",
              inv(field, theta) == mul(iota, pw(theta, 3)) and inv(field, pw(theta, 3)) == mul(iota, theta) and inv(field, tau) == mul(iota, tau))
        claim("case theta^4 = -iota: y0- = -2(theta - iota theta^3) = theta - iota theta^3", y_minus == mul(field.const(-2), top_part) == top_part)
        claim("case theta^4 = -iota: y0+ = -(eps + S + S tau (iota + 1))", y_plus == neg(add(add(eps, s_sign), mul(mul(s_sign, tau), add(iota, one)))))
        claim("case theta^4 = -iota: N(y0) = -1 <=> eps = S", xia_norm0 == (eps == s_sign))
    if delta == minus:
        root = add(one, iota)
        claim("delta = -1: (1+iota)^2 = -iota = tau^2", mul(root, root) == neg(iota) == mul(tau, tau))
        eta = one if tau == root else (minus if tau == neg(root) else None)
        claim("delta = -1: tau = eta (1+iota)", eta is not None)
        if eta is not None:
            claim("delta = -1: (y0-)^2 = 1 - eta iota", mul(y_minus, y_minus) == add(one, neg(mul(eta, iota))))
    shifted = tuple(y[(t + 1) % base.N] for t in range(base.N))
    claim("translation by 1: (theta, S, yhat(1)) -> (xi0^-1 theta, -S, yhat(1))",
          (base.fourier(field, shifted, xi0), base.fourier(field, shifted, minus), base.fourier(field, shifted, one))
          == (mul(inv(field, xi0), theta), neg(s_sign), eps))
    claim("y_t = -sum_xi yhat(xi) xi^-t (n^-1 = -1)", all(y[t] == neg(field.total(mul(hat(xi), pw(inv(field, xi), t)) for xi in lower + top))
                                                         for t in range(base.N)))
    if y in plane:
        claim("plane vector: yhat(1) = 1", eps == one)


def main_text_check():
    field = base.Field(base.first_irreducible(4))
    big = base.BigField(base.first_irreducible(12))
    free, full = base.solve(field)
    import contextlib
    import io
    with contextlib.redirect_stdout(io.StringIO()):
        plane = base.report_plane(field, big, full)
    xi0s = [value for value in field.elements() if value != field.zero and order(field, value) == 8]
    print(f"F_81 = F_3[x]/({base.show(field.modulus)}); {len(xi0s)} choices of xi0 of order 8; {len(free)} norm-free, {len(full)} Xia, {len(plane)} plane vectors")
    claim("mu_8 lies in F_9 (xi^9 = xi)", all(field.power(xi0, 9) == xi0 for xi0 in xi0s))
    for xi0 in xi0s:
        triples = set()
        for y in free:
            check_one(field, y, xi0, plane)
            triples.add((base.fourier(field, y, xi0), base.fourier(field, y, field.const(-1)), base.fourier(field, y, field.one)))
        claim("(theta, S, eps) determines the solution: 32 distinct triples", len(triples) == 32)
        thetas = {triple[0] for triple in triples}
        claim("8 values of theta", len(thetas) == 8)
        fibres = Counter((field.power(theta, 2), sign, eps) for theta, sign, eps in triples)
        claim("fibre = {theta, -theta}: 16 fibres of size 2 (fixed theta^2, S, yhat(1))", len(fibres) == 16 and set(fibres.values()) == {2})
        xia_fibres = {(field.power(base.fourier(field, y, xi0), 2), base.fourier(field, y, field.const(-1)), base.fourier(field, y, field.one)) for y in full}
        claim("Xia's 16 fill exactly 8 fibres", len(xia_fibres) == 8)
    for name in CHECKS:
        print(("FAIL " if name in FAILS else "PASS ") + f"{name}  (x{CHECKS[name]})")
    print(f"\n{len(CHECKS)} claims, {sum(CHECKS.values())} instances; FAILED: {sorted(set(FAILS)) or 'none'}")
    sys.exit(1 if FAILS else 0)


if __name__ == "__main__":
    main_text_check()
