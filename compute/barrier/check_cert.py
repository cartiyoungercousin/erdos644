#!/usr/bin/env python3
"""Exact checker for the certificate used in notes/BARRIER.md.

Standard library only; rational arithmetic; no LP solver and no floating point
in any test. Run from this folder:   python3 -I check_cert.py

Positions 0..6 stand for seven chosen replies in the order they arrive. A set of
positions is a 7-bit mask. A "line set" is a Fano plane on the positions. For a
point x, the mask A records the positions whose reply misses x. x is
"exceptional" for a line set L if A contains no line of L.

For each of the 30 line sets the certificate gives prices pi_0..pi_6 >= 0.
The checker builds
    F_7(A) = 1 if A is exceptional, else 0
    F_t(A) = min( F_{t+1}(A+t) + pi_t,  w F_{t+1}(A+t) + (1-w) F_{t+1}(A) )
and tests
    (a) 0 <= F_{t+1}(A) - F_{t+1}(A+t) <= 1 for every t and every A over 0..t-1
    (b) n F_0 - T (pi_0 + ... + pi_6) >= MU
with n, T in units of k. It also tests the arithmetic of the union bound.
"""
import json
import os
from fractions import Fraction as Q
from itertools import permutations

n = Q(1825, 1000)           # ground set size / k
T = Q(752, 1000)            # request size / k
r = n - 1 - T               # omitted points per reply / k
w = r / (1 + r)             # fraction of the unrequested points that a reply omits
MU = Q(2379, 10**7)         # claimed lower bound on (exceptional points) / k
C_DEPTH = Q(8, 10**11)      # claimed exponent: N <= exp(C_DEPTH * k)

BASE = [(0, 1, 2), (0, 3, 4), (0, 5, 6), (1, 3, 5), (1, 4, 6), (2, 3, 6), (2, 4, 5)]


def require(ok, what):
    """Like assert, but not removed by python -O."""
    if not ok:
        raise SystemExit("FAILED: " + what)


def all_line_sets():
    return {frozenset(sum(1 << p[i] for i in line) for line in BASE)
            for p in permutations(range(7))}


def is_exceptional(mask, lines):
    return all(mask & line != line for line in lines)


def bound(lines, pi):
    """Check (a) and return n F_0 - T sum(pi)."""
    require(len(pi) == 7 and min(pi) >= 0, "seven prices, all >= 0")
    F = [Q(int(is_exceptional(A, lines))) for A in range(128)]        # F_7
    for t in range(6, -1, -1):                                # F holds F_{t+1}
        require(all(0 <= F[A] - F[A | 1 << t] <= 1 for A in range(2**t)), "condition (a)")
        F = [min(F[A | 1 << t] + pi[t], w * F[A | 1 << t] + (1 - w) * F[A])
             for A in range(2**t)]
    require(0 <= F[0] <= 1, "F_0 lies in [0, 1]")
    return n * F[0] - T * sum(pi)


def main():
    here = os.path.dirname(os.path.abspath(__file__))
    with open(os.path.join(here, "cert.json")) as f:
        cert = json.load(f)
    require(Q(cert["n_over_k"]) == n and Q(cert["T_over_k"]) == T, "certificate parameters")
    require(0 < w < 1 and n < Q(11, 6) and r == Q(73, 1000), "parameters")

    want = all_line_sets()
    require(len(want) == 30, "30 Fano planes")
    got, values = set(), []
    for entry in cert["labellings"]:
        lines = frozenset(entry["lines"])
        got.add(lines)
        values.append(bound(lines, [Q(x) for x in entry["pi"]]))
    require(got == want, "the certificate must cover all 30 line sets")
    require(min(values) >= MU, "condition (b)")

    eta = MU / 14
    require(MU - 7 * eta > 0 and 2 * eta**2 > 7 * C_DEPTH, "union bound arithmetic")

    print("line sets covered:", len(got))
    print("smallest bound on exceptional points / k:", float(min(values)), ">=", float(MU))
    print("2 eta^2 =", float(2 * eta**2), "> 7c =", float(7 * C_DEPTH))
    print("OK")


if __name__ == "__main__":
    main()
