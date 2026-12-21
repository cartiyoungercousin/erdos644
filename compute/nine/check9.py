"""Independent checker for cert9_slab*.json (standard library only, integers/Fractions, no solver).
Claim checked.  k=1, T=3/4.  A, B1 (avoids half of A), B2 as in cert9.py; b=|A∩B1|, y1=|A∩B2|, y3=|(B1∩B2)-A|.
For every real (b,y1,y3) in the region, the classes 100,101,110,011,010,001 can be split into parts indexed by nonempty
S of [6] with (i) every block {parts S containing i} of size <= 3/4; (ii) parts of two classes whose union is 111 have
intersecting indices.  Then six members avoiding the six blocks, with A,B1,B2, have no transversal of size <= 2."""
import json, sys
from fractions import Fraction as F
if not __debug__: sys.exit("refusing to run with -O: every check here is an assert")
names = {"A": 4, "B1": 2, "B2": 1}
def mass(b, y1, y3): return {0b100: 1 - b - y1, 0b101: y1, 0b110: b, 0b011: y3, 0b010: 1 - b - y3, 0b001: 1 - y1 - y3}
def det3(a, b, c): return (a[0]*(b[1]*c[2]-b[2]*c[1]) - a[1]*(b[0]*c[2]-b[2]*c[0]) + a[2]*(b[0]*c[1]-b[1]*c[0]))
def area(b, x1):                       # area of {0<=y1<=1-b-x1, 0<=y3<=1/4+x1, y1+y3<=1}
    p, q = 1 - b - x1, F(1, 4) + x1; e = max(F(0), p + q - 1); return p*q - e*e/2
def separated(P, R):                   # two simplices with disjoint interiors: a separating mesh direction exists
    dirs = [(1,0,0),(0,1,0),(0,0,1),(1,1,0),(1,0,-1),(0,1,1)]
    for d in dirs:
        a = [sum(x*y for x, y in zip(d, v)) for v in P]; b = [sum(x*y for x, y in zip(d, v)) for v in R]
        if max(a) <= min(b) or max(b) <= min(a): return True
    return False
total = 0; tight = 0; cover_to = F(0)
for fn in sys.argv[1:]:
    J = json.load(open(fn)); g, D, m = J["g"], J["D"], J["m"]; assert m == 6
    x1 = F(J["x1"], g); lo, hi = F(J["b"][0], g), F(J["b"][1], g); assert lo == cover_to; cover_to = hi
    x3 = F(3, 4) - x1
    assert x1 >= 0 and x1 <= 1 - hi and F(3, 4) - hi - x1 >= 0 and F(3, 4) - lo - x1 <= 1 - lo      # request B2 is legal
    vol = F(0); sims = []
    for c in J["cert"]:
        V = [tuple(F(t, g) for t in v) for v in c["verts"]]; supp = {}
        assert len(V) == len(set(V)) == len(c["w"]) == 4            # zip below would silently skip missing solutions
        for v in V:
            b, y1, y3 = v; assert lo <= b <= hi and 0 <= y1 <= 1-b-x1 and 0 <= y3 <= F(1,4)+x1 and y1+y3 <= 1
        for v, w in zip(V, c["w"]):
            ms = mass(*v); s = {}; load = [F(0)]*6
            for cl, S, a in w:
                assert 1 <= S < 64 and a > 0; a = F(a, D); s[cl] = s.get(cl, 0) + a; supp.setdefault(cl, set()).add(S)
                for i in range(6): load[i] += a if S >> i & 1 else 0
            assert max(load) <= F(3, 4); tight += max(load) == F(3, 4)
            for cl in ms:
                if s.get(cl, 0) != ms[cl]:                 # unplaced class: all partners must be empty on the simplex
                    assert all(mass(*u)[d] == 0 for u in V for d in ms if d | cl == 7)
        for cl in supp:
            for d in supp:
                if cl | d == 7: assert all(S & R for S in supp[cl] for R in supp[d])
        e = [tuple(p - q for p, q in zip(V[i], V[0])) for i in (1, 2, 3)]; vol += abs(det3(*e)) / 6; sims.append(V); total += 1
    for i in range(len(sims)):
        for j in range(i): assert separated(sims[i], sims[j])
    want = (hi - lo) / 6 * (area(lo, x1) + 4*area((lo+hi)/2, x1) + area(hi, x1))    # Simpson: exact, area is quadratic per slab
    assert vol == want, (vol, want); print(fn, "x1 =", x1, "simplices", len(sims), "volume", vol, "= region volume  OK")
assert cover_to == F(1, 2); print("ALL OK:", total, "simplices; tight vertices", tight)
