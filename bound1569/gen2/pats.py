# Some of the requests and covering patterns used here are those of F. Moreno Ruiz's 157k/187 proof or variants
# of them; the others were found by this project's own search.
"""Cover patterns of libA.json with exact vertices, permutations as the engine uses them."""
import itertools, json
from fractions import Fraction as Fr
from math import gcd


def solve(M, b):
    n = len(M)
    A = [row[:] + [bb] for row, bb in zip(M, b)]
    for c in range(n):
        p = next((r for r in range(c, n) if A[r][c] != 0), None)
        if p is None:
            return None
        A[c], A[p] = A[p], A[c]
        for r in range(n):
            if r != c and A[r][c] != 0:
                f = A[r][c] / A[c][c]
                A[r] = [x - f * y for x, y in zip(A[r], A[c])]
    return [A[i][n] / A[i][i] for i in range(n)]


def hyperplanes(nb, opts):
    H = set()
    for b in range(nb):
        H.add(tuple(1 if i == b else 0 for i in range(nb)))
    for os_ in opts:
        for o1, o2 in itertools.combinations(os_, 2):
            v = tuple((1 if i in o1 else 0) - (1 if i in o2 else 0) for i in range(nb))
            if any(v):
                H.add(v if v > tuple(-a for a in v) else tuple(-a for a in v))
    return list(H)


def prim(l):
    """primitive integer vector proportional to the rational vector l"""
    d = 1
    for x in l:
        d = d * x.denominator // gcd(d, x.denominator)
    v = [int(x * d) for x in l]
    g = 0
    for x in v:
        g = gcd(g, x)
    return tuple(x // g for x in v) if g else tuple(v)


def exact_vertices(nb, opts):
    H = hyperplanes(nb, opts)
    out = set()
    if nb == 1:
        return [(1,)]
    for comb in itertools.combinations(H, nb - 1):
        M = [[Fr(1)] * nb] + [[Fr(a) for a in h] for h in comb]
        l = solve(M, [Fr(1)] + [Fr(0)] * (nb - 1))
        if l is None or any(v < 0 for v in l):
            continue
        out.add(prim(l))
    return sorted(out)


class Pattern:
    """sz anchors, nb = 7 - sz blocks; opts: type bitmask -> list of blocks bitmasks; verts: integer vectors"""

    def __init__(s, sz, m):
        s.sz = sz
        s.nb = 7 - sz
        s.opts = {int(k): [sum(1 << b for b in o) for o in v] for k, v in m.items()}
        raw = {int(k): [tuple(o) for o in v] for k, v in m.items()}
        full = (1 << sz) - 1
        for a, b in itertools.combinations_with_replacement(list(s.opts), 2):
            if a | b == full:
                assert all(x & y for x in s.opts[a] for y in s.opts[b]), (sz, m)
        verts = exact_vertices(s.nb, list(raw.values()))
        rows = []
        for v in verts:
            n = sum(v)
            r = [Fr(0)] * (1 << sz)
            for ty, os_ in raw.items():
                r[ty] = Fr(min(sum(v[b] for b in o) for o in os_), n)
            rows.append(r)
        keep = []
        for i, r in enumerate(rows):
            if not any(r):
                continue
            if any(j != i and all(a >= b for a, b in zip(rows[j], r)) and (rows[j] != r or j < i) for j in range(len(rows))):
                continue
            keep.append(i)
        s.verts = [verts[i] for i in keep]
        s.rows = [rows[i] for i in keep]          # normalised to sum 1


class Lib:
    def __init__(s, path):
        s.pats = []
        s.ent = {}          # sz -> list of (rows as list of lists (permuted, Fraction), assigned-type mask, pattern index, perm)
        seen = set()
        for sz, m in json.load(open(path)):
            P = Pattern(sz, m)
            pi = len(s.pats)
            s.pats.append(P)
            if not P.verts:
                continue
            for p in itertools.permutations(range(sz)):
                idx = [sum(1 << p[i] for i in range(sz) if ty >> i & 1) for ty in range(1 << sz)]
                rr = []
                for r in P.rows:
                    q = [Fr(0)] * (1 << sz)
                    for ty in range(1 << sz):
                        q[idx[ty]] = r[ty]
                    rr.append(q)
                am = 0
                for ty in P.opts:
                    am |= 1 << idx[ty]
                key = (sz, am, tuple(sorted(tuple(q) for q in rr)))
                if key in seen:
                    continue
                seen.add(key)
                s.ent.setdefault(sz, []).append((rr, am, pi, p))
