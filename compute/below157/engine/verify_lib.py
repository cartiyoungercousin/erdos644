"""Exact check of a cover library (independent of eng.Lib's float code):
for each stored cover (anchors s, 7-s blocks, map type -> options):
 (1) coverage: every two types whose union is all anchors have options that pairwise share a block;
 (2) the capacity function: all vertices of the hyperplane arrangement in the simplex are computed EXACTLY; for each exact vertex
     lambda, the row r(ty) = min over options of lambda(option) must be dominated, up to TOL in every entry, by a row the engine uses
     (eng.Lib's float rows for the same cover). Then 'cover does not fit with capacity c' implies some engine alternative
     'sum r'(ty) size(ty) >= c - TOL*sum(sizes)'.
usage: verify_lib.py lib.json"""
import sys, itertools, json
from fractions import Fraction as Fr
import numpy as np
sys.path.insert(0,'.')
from eng import Lib, lam_vertices
TOL=1e-8
def solve(M,b):
    n=len(M); A=[row[:]+[bb] for row,bb in zip(M,b)]
    for c in range(n):
        p=next((r for r in range(c,n) if A[r][c]!=0),None)
        if p is None: return None
        A[c],A[p]=A[p],A[c]
        for r in range(n):
            if r!=c and A[r][c]!=0:
                f=A[r][c]/A[c][c]; A[r]=[x-f*y for x,y in zip(A[r],A[c])]
    return [A[i][n]/A[i][i] for i in range(n)]
def exact_vertices(nb,opts):
    H=set()
    for b in range(nb): H.add(tuple(1 if i==b else 0 for i in range(nb)))
    for os_ in opts:
        for o1,o2 in itertools.combinations(os_,2):
            v=tuple((1 if i in o1 else 0)-(1 if i in o2 else 0) for i in range(nb))
            if any(v): H.add(v if v>tuple(-a for a in v) else tuple(-a for a in v))
    H=list(H); out=set()
    if nb==1: return [(Fr(1),)]
    for comb in itertools.combinations(H,nb-1):
        M=[[Fr(1)]*nb]+[[Fr(a) for a in h] for h in comb]
        l=solve(M,[Fr(1)]+[Fr(0)]*(nb-1))
        if l is None or any(v<0 for v in l): continue
        out.add(tuple(l))
    return list(out)
def main(path):
    raw=json.load(open(path)); nbad=0; ncov=0; maxv=0
    for sz,m in raw:
        m={int(k):[tuple(o) for o in v] for k,v in m.items()}; nb=7-sz; full=(1<<sz)-1; ncov+=1
        # (1) coverage
        for a,b in itertools.combinations_with_replacement(list(m),2):
            if a|b==full:
                for x in m[a]:
                    for y in m[b]:
                        if not set(x)&set(y): print('COVERAGE FAIL',sz,a,b,x,y); nbad+=1
        # engine rows (float, same code path as eng.Lib.add, identity permutation)
        verts=lam_vertices(nb,[tuple(v) for v in m.values()])
        R=[]
        for l in verts:
            r=np.zeros(1<<sz)
            for ty,os_ in m.items(): r[ty]=min(sum(l[b] for b in o) for o in os_)
            R.append(r)
        R=np.array(R)
        # (2) exact vertices
        ev=exact_vertices(nb,list(m.values())); maxv=max(maxv,len(ev))
        for l in ev:
            r=np.zeros(1<<sz);
            for ty,os_ in m.items(): r[ty]=float(min(sum(l[b] for b in o) for o in os_))
            if not ((R>=r-TOL).all(1)).any(): print('VERTEX NOT DOMINATED',sz,m,l); nbad+=1; break
    print('covers',ncov,'failures',nbad,'max exact vertices',maxv)
if __name__=='__main__': main(sys.argv[1])
