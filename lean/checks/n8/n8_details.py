#!/usr/bin/env python3
# n8_details.py - the worked example n = 8: the parameters (theta, S, yhat(1)) of every solution
# Author: Dave Goel. Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
# version 0.10 (uses n8_bruteforce.py v0.10 for the field and the brute force)
# What it does: for each of the 32 norm-free solutions (brute force), computes theta = yhat(xi0), S = yhat(-1), yhat(1),
# N(y0), N(y1) (norm F_81 -> F_9: x^(1+9)), the fibre key (yhat on mu_4), and tests the candidate rule
# "Xia <=> S * yhat(1) * theta^4 = c" for one constant c of order 4; also the plane's vectors (shifts, negatives).
# Usage: python3 n8_details.py   (no flags)
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import n8_bruteforce as bf  # noqa: E402


def xi0_of_order8(fld):
    return fld.exp_t[fld.order // 8]


def yhat(fld, y, xi):
    acc = 0
    for t in range(bf.N_ORDER):
        acc = fld.add(acc, fld.mul(y[t], fld.power(xi, t)))
    return acc


def norm81(fld, x):
    return fld.power(x, 10)


def name_mu8(fld, xi0, val):
    """Write val as xi0^k (k = 0..7) if it is an 8th root of unity, else '+-1' style or raw."""
    for k in range(8):
        if fld.power(xi0, k) == val:
            return f'xi0^{k}'
    return f'raw{val}'


def parameters(fld, y, xi0):
    minus1 = fld.neg(fld.one())
    return yhat(fld, y, xi0), yhat(fld, y, minus1), yhat(fld, y, fld.one())


def sign_name(fld, v):
    return '+1' if v == fld.one() else ('-1' if v == fld.neg(fld.one()) else f'?{v}')


def main_details():
    fld = bf.Field(bf.find_primitive_modulus())
    xi0 = xi0_of_order8(fld)
    normfree, xia = bf.brute_force(fld)
    minus1 = fld.neg(fld.one())
    rows = []
    for y in normfree:
        theta, s_val, y1hat = parameters(fld, y, xi0)
        key = fld.mul(fld.mul(s_val, y1hat), fld.power(theta, 4))
        rows.append((y in xia, norm81(fld, y[0]) == minus1, norm81(fld, y[1]) == minus1,
                     name_mu8(fld, xi0, key), sign_name(fld, s_val), sign_name(fld, y1hat),
                     name_mu8(fld, xi0, fld.power(theta, 2)), fld.power(theta, 16) == fld.one() and fld.power(theta, 8) != fld.one()))
    print(f'solutions {len(rows)}; theta of order 16 for all: {all(r[7] for r in rows)}')
    print(f'N(y0) = -1: {sum(r[1] for r in rows)};  N(y1) = -1: {sum(r[2] for r in rows)};  both (= Xia): {sum(r[0] for r in rows)}')
    keys_xia = sorted({r[3] for r in rows if r[0]})
    keys_not = sorted({r[3] for r in rows if not r[0]})
    print(f'S*yhat(1)*theta^4 on Xia solutions: {keys_xia};  on the others: {keys_not}')
    for r in sorted(rows, key=lambda rr: (rr[6], rr[4], rr[5])):
        print(f'  theta^2={r[6]:6s} S={r[4]} yhat(1)={r[5]}  N(y0)=-1:{r[1]!s:5s} N(y1)=-1:{r[2]!s:5s} Xia:{r[0]!s:5s} key={r[3]}')
    plane_y, _, _ = bf.plane_gauss_vector(fld)
    shifts = [plane_y[b:] + plane_y[:b] for b in range(8)]
    negs = [[fld.neg(v) for v in sh] for sh in shifts]
    family = {tuple(v) for v in shifts + negs}
    print(f'plane: {len({tuple(v) for v in shifts})} distinct shifts; shifts + negatives = {len(family)}; equal to Xia set: {family == {tuple(v) for v in xia}}')
    th, s_val, y1hat = parameters(fld, plane_y, xi0)
    print(f'plane vector: theta^2={name_mu8(fld, xi0, fld.power(th, 2))} S={sign_name(fld, s_val)} yhat(1)={sign_name(fld, y1hat)}')


if __name__ == '__main__':
    main_details()
