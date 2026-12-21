"""Certificate search: p members force tau <= 3k/4 + O(1).  Strategy (k=1, T=3/4):
 A;  B1 avoids A1, |A1|=1/2;  b=|A∩B1| <= 1/2;
 B2 avoids A∩B1, x1 of A-B1, and x3 = T-b-x1 of B1-A;   y1=|A∩B2|, y3=|(B1∩B2)-A|;   then m=p-3 static blocks.
Region: 0<=b<=1/2, 0<=y1<=1-b-x1, 0<=y3<=1-b-x3=1/4+x1, y1+y3<=1.   x1 is constant on slabs of b.
The region is triangulated (Kuhn, in coordinates (b,-y1,y3), mesh 1/g: all region walls are mesh planes).  On each
simplex ONE pattern support must serve all four vertices; for a fixed support the feasible masses form a convex set, so
the vertex solutions (exact integers over D) certify the whole simplex.
usage: cert9.py m g D x1num(/g) blo bhi out"""
import sys, itertools, json, time
from ortools.sat.python import cp_model
m, g, D, x1, blo, bhi = map(int, sys.argv[1:7]); out = sys.argv[7]
u = D // g; T = 3 * D // 4; P = range(1, 1 << m); full = (1 << m) - 1
def masses(v):
    b, y1, y3 = v
    return {4: g - b - y1, 5: y1, 6: b, 3: y3, 2: g - b - y3, 1: g - y1 - y3}       # units 1/g
E = [(4, 3), (5, 6), (5, 2), (5, 3), (6, 1), (6, 3)]                                 # classes with union 111
def inside(v):
    b, y1, y3 = v
    return 0 <= b <= g // 2 and 0 <= y1 <= g - b - x1 and 0 <= y3 <= g // 4 + x1 and y1 + y3 <= g
def solve(verts, tl=60):
    M = cp_model.CpModel(); z = {(c, S): M.NewBoolVar("") for c in range(1, 7) for S in P}; w = {}
    for c in range(1, 7):
        for S in P:
            for i in range(m):
                if not S >> i & 1: M.AddImplication(z[c, S], z[c, S | 1 << i])
    for c, d in E:
        for S in range(1, full): M.AddBoolOr([z[c, S].Not(), z[d, full ^ S].Not()])
    for t, v in enumerate(verts):
        ms = masses(v)
        for c in range(1, 7):
            for S in P: w[t, c, S] = M.NewIntVar(0, ms[c] * u, ""); M.Add(w[t, c, S] <= ms[c] * u * z[c, S])
            # class 100 only meets class 011: if 011 is empty at every vertex no constraint arises, handled by z
            M.Add(sum(w[t, c, S] for S in P) == ms[c] * u) if need(c, verts) else None
        for i in range(m): M.Add(sum(w[t, c, S] for c in range(1, 7) for S in P if S >> i & 1) <= T)
    sv = cp_model.CpSolver(); sv.parameters.max_time_in_seconds = tl; sv.parameters.num_workers = 1
    r = sv.Solve(M)
    if r not in (2, 4): return "INF" if r == 3 else "UND"
    return [[[c, S, sv.Value(w[t, c, S])] for c in range(1, 7) for S in P if sv.Value(w[t, c, S])] for t in range(len(verts))]
def need(c, verts):   # class must be placed iff some partner class is nonempty at some vertex
    return any(masses(v)[d] for v in verts for a, d in E + [(q, p) for p, q in E] if a == c)
cert = []; bad = []; t0 = time.time(); n = 0
for b in range(blo, bhi):
    for ny in range(-g, 0):
        for y3 in range(0, g):
            for perm in itertools.permutations(range(3)):
                v = [b, ny, y3]; vs = [tuple(v)]
                for i in perm: v[i] += 1; vs.append(tuple(v))
                vs = [(a, -c, d) for a, c, d in vs]
                if not all(inside(v) for v in vs): continue
                n += 1; r = solve(vs)
                if isinstance(r, str): bad.append((r, vs))
                else: cert.append({"verts": vs, "w": r})
json.dump({"m": m, "g": g, "D": D, "x1": x1, "b": [blo, bhi], "cert": cert}, open(out, "w"))
print("m=%d g=%d x1=%d/%d b in [%d,%d]/%d: simplices %d, failed %d %s %.0fs" % (m, g, x1, g, blo, bhi, g, n, len(bad), bad[:4], time.time() - t0), flush=True)
