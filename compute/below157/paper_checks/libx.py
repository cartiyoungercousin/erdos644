"""Exact drop-in for lib.py (the LP helpers of an earlier review). All data are Fractions. Each LP is solved by HiGHS in floating point and
the answer is then CERTIFIED in exact arithmetic from the float dual vector (every variable is the normalized size of a point set,
so it lies in the box [0,187]; the strict-slack variable mu lies in (-inf,1]). If the float dual does not give an exact certificate
(tight cases), the LP is re-solved exactly by sympy's rational simplex. Statistics in STATS."""
import itertools, numpy as np
from fractions import Fraction as Fr
from scipy.optimize import linprog
S=Fr(187)
BOX=Fr(187)
STATS={'lp':0,'dual_cert':0,'exact_lp':0,'fail':0,'exact_time':0.0}
import time as _time, sys as _sys
_T0=_time.time()
def _tick():
    if STATS['lp']%200==0: print('  progress',STATS,'%.0fs'%(_time.time()-_T0),file=_sys.stderr,flush=True)
def _q(v):
    if isinstance(v,Fr): return v
    if isinstance(v,int): return Fr(v)
    return Fr(float(v))
class E:
    __slots__=('c','k')
    def __init__(s,c=None,k=0): s.c=c or {}; s.k=_q(k)
    @staticmethod
    def of(v): return v if isinstance(v,E) else E({},v)
    def __add__(s,o):
        o=E.of(o); c=dict(s.c)
        for n,v in o.c.items(): c[n]=c.get(n,Fr(0))+v
        return E(c,s.k+o.k)
    __radd__=__add__
    def __neg__(s): return E({n:-v for n,v in s.c.items()},-s.k)
    def __sub__(s,o): return s+(-E.of(o))
    def __rsub__(s,o): return E.of(o)-s
    def __mul__(s,a):
        a=_q(a); return E({n:v*a for n,v in s.c.items()},s.k*a)
    __rmul__=__mul__
    def __truediv__(s,a): return s*(Fr(1)/_q(a))
def V(n): return E({n:Fr(1)})
def le(a,b): return (E.of(a)-b, False)
def lt(a,b): return (E.of(a)-b, True)
def ge(a,b): return (E.of(b)-a, False)
def gt(a,b): return (E.of(b)-a, True)
def eq(a,b): return [le(a,b),ge(a,b)]
def flat(cs):
    for c in cs:
        if isinstance(c,list): yield from flat(c)
        else: yield c
def _names(cons,obj=None):
    return sorted({n for e,_ in cons for n in e.c}|(set(obj.c) if obj else set()))
# ---------------- exact LP by sympy (fallback) ----------------
class _TO(Exception): pass
def _sympy_max(cobj,rows,names,mu=False):
    import signal
    _t=_time.time()
    def h(*a): raise _TO()
    old=signal.signal(signal.SIGALRM,h); signal.alarm(20)
    try: return _sympy_max0(cobj,rows,names,mu)
    except _TO:
        STATS['timeout']=STATS.get('timeout',0)+1; return 'TO'
    finally:
        signal.alarm(0); signal.signal(signal.SIGALRM,old); STATS['exact_time']+=_time.time()-_t
def _sympy_max0(cobj,rows,names,mu=False):
    """maximize cobj.v (+mu) s.t. rows (e,strict): e.v + [strict]mu <= 0 ; v in [0,187], mu<=1. returns exact value or None (infeasible)"""
    from sympy.solvers.simplex import linprog as slp
    from sympy import Rational, Matrix
    from sympy.solvers.simplex import InfeasibleLPError
    n=len(names)+(1 if mu else 0)
    A=[];b=[]
    for e,st in rows:
        r=[Rational(e.c.get(nm,0).numerator,e.c.get(nm,0).denominator) if nm in e.c else 0 for nm in names]
        if mu: r.append(1 if st else 0)
        A.append(r); b.append(Rational(-e.k.numerator,e.k.denominator))
    c=[-Rational(cobj.get(nm,Fr(0)).numerator,cobj.get(nm,Fr(0)).denominator) for nm in names]+([-1] if mu else [])
    bounds=[(0,187)]*len(names)+([(None,1)] if mu else [])
    try: val,_=slp(Matrix(c),Matrix(A),Matrix(b),bounds=bounds)
    except InfeasibleLPError: return None
    return Fr(int((-val).p),int((-val).q))
# ---------------- float solve + exact certificate ----------------
def _float(cons,names,obj,mu):
    n=len(names)+(1 if mu else 0); A=np.zeros((len(cons),n)); b=np.zeros(len(cons))
    for r,(e,st) in enumerate(cons):
        for nm,v in e.c.items(): A[r,names.index(nm)]=float(v)
        if mu and st: A[r,-1]=1.0
        b[r]=-float(e.k)
    c=np.zeros(n)
    for nm,v in obj.items(): c[names.index(nm)]=-float(v)
    if mu: c[-1]=-1.0
    bnd=[(0,187)]*len(names)+([(None,1)] if mu else [])
    res=linprog(c,A_ub=A,b_ub=b,bounds=bnd,method='highs')
    return res
def _bound(cons,names,obj,y,mu):
    best=None
    for D in (None,10**4,10**6,10**8):
        U=_bound1(cons,names,obj,y,mu,D)
        if U is not None and (best is None or U<best): best=U
    return best
def _bound1(cons,names,obj,y,mu,D):
    """exact upper bound of obj.v(+mu) given y>=0 (one per row): obj <= max_box (obj - sum y_i a_i).v + sum y_i (-k_i) ..."""
    # rows: a_i.v + k_i + [s]mu <= 0  ->  sum y_i(a_i.v + [s]mu) <= -sum y_i k_i
    r={nm:obj.get(nm,Fr(0)) for nm in names}; K=Fr(0); ymu=Fr(0)
    for (e,st),yi in zip(cons,y):
        if yi<=1e-12: continue
        q=Fr(float(yi)) if D is None else Fr(float(yi)).limit_denominator(D)
        if q<=0: continue
        for nm,v in e.c.items(): r[nm]-=q*v
        K-=q*e.k
        if mu and st: ymu+=q
    m=Fr(0)
    for nm,v in r.items(): m+=max(v*0,v*BOX)
    if mu:
        cm=1-ymu      # coefficient left on mu, mu<=1 (and mu unbounded below: need cm>=0)
        if cm<0: return None
        m+=cm
    return m+K
def _infeasible_cert(cons,names,mu):
    """exact proof that rows (with mu ignored / strict rows with slack mu>0 impossible) have no point in the box"""
    pass
def strict_feasible(cons):
    raise NotImplementedError
def infeasible(cons,tol=None):
    """exactly: no point in the box satisfies all nonstrict rows and all strict rows strictly. returns (bool, mu_float, None)"""
    cons=list(flat(cons)); names=_names(cons); STATS['lp']+=1; _tick()
    has_strict=any(st for _,st in cons)
    res=_float(cons,names,{},True)
    if res.status==2:      # float says nonstrict part infeasible: certify with a Farkas vector from an auxiliary LP
        ok=_farkas(cons,names)
        if ok: STATS['dual_cert']+=1; return True,None,{}
        v=_sympy_max({},cons,names,mu=True); STATS['exact_lp']+=1
        if v=='TO': return False,None,{}
        return (v is None or v<=0), None, {}
    if res.status!=0: STATS["fail"]+=1; return False,None,{}
    mu=-res.fun
    if mu>1e-7: return False,mu,dict(zip(names,res.x))
    y=-np.array(res.ineqlin.marginals)
    U=_bound(cons,names,{},y,True)
    if U is not None and U<=0 and has_strict: STATS['dual_cert']+=1; return True,mu,{}
    v=_sympy_max({},cons,names,mu=True); STATS['exact_lp']+=1
    if v=='TO': return False,mu,{}
    if v is None: return True,mu,{}
    return (v<=0), mu, {}
def _farkas(cons,names):
    """aux: min sigma s.t. a_i.v + k_i - sigma <= 0 over box; sigma*>0 and duals certify infeasibility"""
    n=len(names); A=np.zeros((len(cons),n+1)); b=np.zeros(len(cons))
    for r,(e,st) in enumerate(cons):
        for nm,v in e.c.items(): A[r,names.index(nm)]=float(v)
        A[r,n]=-1.0; b[r]=-float(e.k)
    c=np.zeros(n+1); c[n]=1.0
    res=linprog(c,A_ub=A,b_ub=b,bounds=[(0,187)]*n+[(0,None)],method='highs')
    if res.status!=0: return False
    y=-np.array(res.ineqlin.marginals)
    U=_bound([(e,False) for e,_ in cons],names,{},y,False)    # bound on 0 <= ... must be negative
    return U is not None and U<0
def maximize(obj,cons):
    """exact maximum of obj over the box polytope (strict rows treated as nonstrict). returns (value Fraction, None)"""
    cons=[(e,False) for e,_ in flat(cons)]; names=_names(cons,obj); STATS['lp']+=1; _tick()
    res=_float(cons,names,obj.c,False)
    if res.status==2:
        if _farkas(cons,names): STATS['dual_cert']+=1; return None,None
        v=_sympy_max(obj.c,cons,names); STATS['exact_lp']+=1
        if v=='TO': return float('inf'),None
        return (None,None) if v is None else (v+obj.k,None)
    if res.status!=0: STATS['fail']+=1; return float('inf'),None
    fv=-res.fun
    y=-np.array(res.ineqlin.marginals)
    U=_bound(cons,names,obj.c,y,False)
    # certified upper bound U; exact value needed only if U is not within 1e-9 of the float optimum
    # certified upper bound U (>= true max). Exact re-solve only when U is far from the float value or U sits on the wrong side of 0
    if U is not None and abs(float(U)-fv)<1e-9 and not (U+obj.k>0 and fv+float(obj.k)<=1e-9):
        STATS['dual_cert']+=1; return (U+obj.k, dict(zip(names,res.x)))
    v=_sympy_max(obj.c,cons,names); STATS['exact_lp']+=1
    if v=='TO': return ((U+obj.k) if U is not None else float('inf')),None
    return (None,None) if v is None else (v+obj.k,None)
# ---------------- exact block assignments ----------------
def _solve(M,b):
    n=len(M); A=[row[:]+[bb] for row,bb in zip(M,b)]
    for c in range(n):
        p=next((r for r in range(c,n) if A[r][c]!=0),None)
        if p is None: return None
        A[c],A[p]=A[p],A[c]
        for r in range(n):
            if r!=c and A[r][c]!=0:
                f=A[r][c]/A[c][c]; A[r]=[x-f*y for x,y in zip(A[r],A[c])]
    return [A[i][n]/A[i][i] for i in range(n)]
_vc={}
def lam_vertices(nb,optsets):
    key=(nb,frozenset(optsets))
    if key in _vc: return _vc[key]
    H=set(tuple(1 if i==b else 0 for i in range(nb)) for b in range(nb))
    for os_ in optsets:
        for o1,o2 in itertools.combinations(os_,2):
            v=tuple((1 if i in o1 else 0)-(1 if i in o2 else 0) for i in range(nb))
            if any(v): H.add(v)
    H=list(H); out=set()
    for comb in itertools.combinations(H,nb-1):
        l=_solve([[Fr(1)]*nb]+[[Fr(a) for a in h] for h in comb],[Fr(1)]+[Fr(0)]*(nb-1))
        if l is None or any(v<0 for v in l): continue
        out.add(tuple(l))
    out=list(out); _vc[key]=out; return out
def parse(spec):
    return tuple(frozenset(int(ch)-1 for ch in opt) for opt in spec.split('/'))
def coverage(atoms,anchors):
    bad=[]
    atoms=[a for a in atoms if not (isinstance(a[2],E) and not any(a[2].c.values()) and a[2].k==0)]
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
        if any(v!=0 for v in d.c.values()) or d.k!=0: return (a,d.c,d.k)
    return None
def capacity(atoms,nb,cons,t):
    """exact: max over cons of (min fractional max-load - t); <=0 means always fits"""
    opts=[parse(o) for (_,_,_,o) in atoms]
    cons=list(cons)+[ge(s,0) for (_,_,s,_) in atoms]
    worst=None; wp=None
    for l in lam_vertices(nb,opts):
        obj=E({},0)
        for (n,i,s,o),os_ in zip(atoms,opts):
            m=min(sum(l[b] for b in op) for op in os_)
            if m>0: obj=obj+E.of(s)*m
        v,p=maximize(obj-t,cons)
        if v is None: return None,None
        if worst is None or v>worst: worst,wp=v,(l,p)
    return worst,wp
