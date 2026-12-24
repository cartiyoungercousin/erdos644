import itertools, numpy as np
from scipy.optimize import linprog
S=187.0
class E:
    __slots__=('c','k')
    def __init__(s,c=None,k=0.0): s.c=c or {}; s.k=float(k)
    @staticmethod
    def of(v): return v if isinstance(v,E) else E({},v)
    def __add__(s,o):
        o=E.of(o); c=dict(s.c)
        for n,v in o.c.items(): c[n]=c.get(n,0)+v
        return E(c,s.k+o.k)
    __radd__=__add__
    def __neg__(s): return E({n:-v for n,v in s.c.items()},-s.k)
    def __sub__(s,o): return s+(-E.of(o))
    def __rsub__(s,o): return E.of(o)-s
    def __mul__(s,a): return E({n:v*a for n,v in s.c.items()},s.k*a)
    __rmul__=__mul__
    def __truediv__(s,a): return s*(1.0/a)
def V(n): return E({n:1.0})
# constraints: (expr, strict) meaning expr<=0 / expr<0
def le(a,b): return (E.of(a)-b, False)
def lt(a,b): return (E.of(a)-b, True)
def ge(a,b): return (E.of(b)-a, False)
def gt(a,b): return (E.of(b)-a, True)
def eq(a,b): return [le(a,b),ge(a,b)]
def flat(cs):
    for c in cs:
        if isinstance(c,list): yield from flat(c)
        else: yield c
def _mat(cons,obj=None):
    cons=list(flat(cons))
    names=sorted({n for e,_ in cons for n in e.c}|(set(obj.c) if obj else set()))
    return cons,names
def strict_feasible(cons):
    """max mu s.t. all nonstrict hold and strict hold with slack mu. returns (mu or None, point)"""
    cons,names=_mat(cons)
    n=len(names); A=np.zeros((len(cons),n+1)); b=np.zeros(len(cons))
    for r,(e,s) in enumerate(cons):
        for nm,v in e.c.items(): A[r,names.index(nm)]=v
        A[r,n]=1.0 if s else 0.0; b[r]=-e.k
    obj=np.zeros(n+1); obj[n]=-1
    res=linprog(obj,A_ub=A,b_ub=b,bounds=[(None,None)]*n+[(None,1.0)],method='highs')
    if res.status==2: return None,None
    assert res.status==0,res.message
    return res.x[n], dict(zip(names,res.x[:n]))
def infeasible(cons,tol=1e-7):
    mu,pt=strict_feasible(cons)
    return (mu is None or mu<=tol), mu, pt
def maximize(obj,cons):
    cons,names=_mat(cons,obj)
    n=len(names); A=np.zeros((len(cons),n)); b=np.zeros(len(cons))
    for r,(e,s) in enumerate(cons):
        for nm,v in e.c.items(): A[r,names.index(nm)]=v
        b[r]=-e.k
    c=np.array([-obj.c.get(nm,0) for nm in names])
    res=linprog(c,A_ub=A,b_ub=b,bounds=[(None,None)]*n,method='highs')
    if res.status==2: return None,None
    if res.status==3: return float('inf'),None
    assert res.status==0,res.message
    return -res.fun+obj.k, dict(zip(names,res.x))
# ---- block assignments ----
_vc={}
def lam_vertices(nb,optsets):
    key=(nb,frozenset(optsets))
    if key in _vc: return _vc[key]
    H=[tuple(1.0 if i==b else 0.0 for i in range(nb)) for b in range(nb)]
    for os_ in optsets:
        for o1,o2 in itertools.combinations(os_,2):
            H.append(tuple((1.0 if i in o1 else 0)-(1.0 if i in o2 else 0) for i in range(nb)))
    H=list(set(H)); out=[]
    for comb in itertools.combinations(H,nb-1):
        M=np.array([[1.0]*nb]+[list(h) for h in comb])
        if abs(np.linalg.det(M))<1e-9: continue
        l=np.linalg.solve(M,np.array([1.0]+[0]*(nb-1)))
        if (l>-1e-9).all(): out.append(tuple(np.round(l,10)))
    out=list(set(out)); _vc[key]=out; return out
def parse(spec):
    # "13/23" -> [{0,2},{1,2}]
    return tuple(frozenset(int(ch)-1 for ch in opt) for opt in spec.split('/'))
def coverage(atoms,anchors):
    bad=[]
    atoms=[a for a in atoms if not (isinstance(a[2],E) and not any(a[2].c.values()) and abs(a[2].k)<1e-12)]
    for (n1,i1,s1,o1),(n2,i2,s2,o2) in itertools.combinations_with_replacement(atoms,2):
        if set(i1)|set(i2)>=set(anchors):
            for a in parse(o1):
                for b in parse(o2):
                    if not a&b: bad.append((n1,n2,o1,o2))
    return bad
def completeness(atoms,anchors,sizes=None):
    for a in anchors:
        tot=E({},0)
        for (n,i,s,o) in atoms:
            if a in i: tot=tot+s
        d=tot-S
        if any(abs(v)>1e-9 for v in d.c.values()) or abs(d.k)>1e-9: return (a,d.c,d.k)
    return None
def capacity(atoms,nb,cons,t):
    """max over cons of (min fractional max-load - t); <=0 means always fits"""
    opts=[parse(o) for (_,_,_,o) in atoms]
    cons=list(cons)+[ge(s,0) for (_,_,s,_) in atoms]
    worst=None; wp=None
    for l in lam_vertices(nb,opts):
        obj=E({},0)
        for (n,i,s,o),os_ in zip(atoms,opts):
            m=min(sum(l[b] for b in op) for op in os_)
            if m>1e-12: obj=obj+E.of(s)*m
        v,p=maximize(obj-t,cons)
        if v is None: return None,None
        if worst is None or v>worst: worst,wp=v,(l,p)
    return worst,wp
