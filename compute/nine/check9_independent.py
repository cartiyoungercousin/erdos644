"""Independent exact checker, written from the statement (does not import or copy check9.py).
Everything is recomputed: classes are subsets of {A,B1,B2}; candidate class pairs come from the definition.
Coverage is proved by FACETS, not volumes: every facet is either shared by two simplices on opposite sides, or lies in
a wall of the slab region.  Then the closed union U has no boundary inside the open region except in a codim-2 set,
which cannot separate a connected open set, so U = region."""
import json, sys, os
from fractions import Fraction as F
from itertools import combinations
A, B1, B2 = "A", "B1", "B2"; ALL = frozenset((A, B1, B2))
CL = [frozenset(c) for r in (1, 2, 3) for c in combinations((A, B1, B2), r)]
CODE = {4: frozenset([A]), 5: frozenset([A, B2]), 6: frozenset([A, B1]), 3: frozenset([B1, B2]), 2: frozenset([B1]), 1: frozenset([B2])}
PAIRS = [(c, d) for c in CL for d in CL if c | d == ALL and ALL not in (c, d)]   # class ALL is empty: B2 avoids A∩B1

def sizes(p):
    b, y1, y3 = p     # |A∩B1|, |A∩B2|, |B1∩B2 - A|; every anchor has mass 1; triple intersection empty
    s = {frozenset([A, B1]): b, frozenset([A, B2]): y1, frozenset([B1, B2]): y3, ALL: F(0)}
    for X in (A, B1, B2): s[frozenset([X])] = 1 - sum(v for c, v in s.items() if X in c and len(c) > 1)
    return s

def walls(lo, hi, x1):  # each wall f(p) >= 0, as affine function; derived from the legal replies
    return [lambda p: p[0] - lo, lambda p: hi - p[0], lambda p: p[1], lambda p: p[2],
            lambda p: (1 - p[0]) - x1 - p[1],                       # A∩B2 inside A minus B1 minus requested x1
            lambda p: (1 - p[0]) - (F(3, 4) - p[0] - x1) - p[2],    # B1∩B2 inside B1 minus A minus requested x3
            lambda p: 1 - p[1] - p[2]]                              # B2 has mass 1

def bary(P, q):      # barycentric coordinates by Cramer
    def d(a, b, c): return a[0]*(b[1]*c[2]-b[2]*c[1]) - a[1]*(b[0]*c[2]-b[2]*c[0]) + a[2]*(b[0]*c[1]-b[1]*c[0])
    s = lambda u, v: [x - y for x, y in zip(u, v)]
    e = [s(P[i], P[0]) for i in (1, 2, 3)]; D = d(*e); r = s(q, P[0])
    l = [d(r, e[1], e[2]) / D, d(e[0], r, e[2]) / D, d(e[0], e[1], r) / D]
    return [1 - sum(l)] + l

def check(files):
    prev = F(0); out = []
    for fn in files:
        J = json.load(open(fn)); g = J["g"]; x1 = F(J["x1"], g); lo, hi = (F(t, g) for t in J["b"])
        assert J["m"] == 6 and J["D"] > 0 and lo == prev < hi; prev = hi
        for b in (lo, hi):    # requests legal (affine in b, so endpoints are enough)
            x3 = F(3, 4) - b - x1; assert 0 <= x1 <= 1 - b and 0 <= x3 <= 1 - b
        W = walls(lo, hi, x1); facets = {}
        for c in J["cert"]:
            V = [tuple(F(t, g) for t in v) for v in c["verts"]]
            assert len(V) == 4 and len(set(V)) == 4 and len(c["w"]) == 4
            assert all(f(v) >= 0 for f in W for v in V)
            sol = []
            for w in c["w"]:
                s = {}
                for cl, lab, a in w:
                    assert cl in CODE and a > 0; L = frozenset(i for i in range(6) if lab >> i & 1); assert L and lab < 64
                    s[CODE[cl], L] = s.get((CODE[cl], L), F(0)) + F(a, J["D"])
                sol.append(s)
            sz = [sizes(v) for v in V]; labels = {}
            for s in sol:
                for (k_, L) in s: labels.setdefault(k_, set()).add(L)
                for i in range(6): assert sum(a for (k_, L), a in s.items() if i in L) <= F(3, 4)
            for c1, c2 in PAIRS:   # classes that can meet on this simplex must both be fully placed, labels meeting
                if any(z[c1] for z in sz) and any(z[c2] for z in sz):
                    for s, z in zip(sol, sz):
                        for cc in (c1, c2): assert sum((a for (k_, L), a in s.items() if k_ == cc), F(0)) == z[cc]
                    assert all(L & M for L in labels.get(c1, ()) for M in labels.get(c2, ()))
            for i in range(4):
                key = frozenset(V[:i] + V[i+1:]); facets.setdefault(key, []).append(V[i])
            bary(V, V[0])          # raises ZeroDivisionError if degenerate
            out.append((lo, hi, x1, V, sol))
        inner = 0
        for f, opp in facets.items():
            if len(opp) == 1: assert any(all(w(p) == 0 for p in f) for w in W), ("open facet", f)
            else:
                assert len(opp) == 2; P = sorted(f); inner += 1
                assert bary([opp[0]] + P, opp[1])[0] < 0      # opposite sides
        print(os.path.basename(fn), "ok: simplices", len(J["cert"]), "inner facets", inner, "wall facets", len(facets) - inner)
    assert prev == F(1, 2); return out
if __name__ == "__main__":
    n = len(check(sys.argv[1:])); print("INDEPENDENT CHECK OK,", n, "simplices")
