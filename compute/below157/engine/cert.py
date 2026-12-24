"""Certifying engine. Every closure of a node (LP optimum t* < t0, or LP infeasible) is re-proved by a dual vector y >= 0
evaluated in EXACT rational arithmetic (Fractions of the floats). Each LP row i carries a slack s_i >= 0 (row a_i.v + k_i >= -s_i
is what is claimed valid): s_i = 1e-9 for every row (absorbs float representation of coefficients such as 4/3), plus, for the
row 'reply trace in a group <= size of group - amount avoided', the exact amount by which that difference can be negative on
the node (certified when the request is made). Columns lie in a box: t in [0,165] (in [t0,165] inside minexpr2), every other
column in [0,187] (all are sizes of point sets). A closure is certified if the exact bound on t is < t0 + CT, or the exact
bound proves infeasibility. Requests: their cost T - cost is certified >= -QS (QS recorded: the request may use QS*N more points).
"""
from fractions import Fraction as Fr
import numpy as np, highspy, time
from eng2 import LP2, LPFail, mask_of, Survivor, Split
from eng import X, T, S, Sum, Clique, It
from eng5 import Solver5
BASE=Fr(1,10**9); CT=Fr(1,10**4); BOX=Fr(187)

class CertLP(LP2):
    def __init__(s,t0,thi=165.0):
        s.R=[]; s.ncert=0; s.nfail=0; s.fails=[]; s.cur=BASE; s.worst=None; s.maxslack=Fr(0); s.qover=Fr(0)
        super().__init__(t0,thi)
        s.t0F=Fr(t0)
    def ge0(s,e):
        s.R.append((tuple(e.c.items()),e.k,s.cur)); super().ge0(e)
    def trunc(s,nr,nc):
        if len(s.R)>nr: del s.R[nr:]
        super().trunc(nr,nc)
    def _combo(s,y,sign):
        r={}; K=Fr(0); Ys=Fr(0)
        for i,yi in enumerate(y):
            v=sign*yi
            if v<=1e-9: continue      # same threshold as the row mask used for backjumping
            q=Fr(float(v)); cs,k,sl=s.R[i]
            for c,a in cs: r[c]=r.get(c,Fr(0))+q*Fr(a)
            K+=q*Fr(k); Ys+=q*sl
        return r,K,Ys
    @staticmethod
    def _maxbox(r,tlo,thi):
        m=Fr(0)
        for c,v in r.items():
            if v==0: continue
            lo,hi=(tlo,thi) if c==0 else (Fr(0),BOX)
            m+=max(v*lo,v*hi)
        return m
    def _cert(s,y,infeasible,tlo):
        best=None
        for sign in (1,-1):
            r,K,Ys=s._combo(y,sign)
            if infeasible:
                b=s._maxbox(r,tlo,Fr(165))+K+Ys
                if b<0: return True,b
            else:
                r[0]=r.get(0,Fr(0))+1
                b=s._maxbox(r,tlo,Fr(165))+K+Ys
                if b<s.t0F+CT: return True,b
            best=b if best is None else min(best,b)
        return False,best
    def _aux_cert(s,tlo):
        """fallback for an infeasible node: min sigma s.t. a_i.v + k_i + sigma >= 0, box bounds; its duals give a Farkas vector"""
        h=highspy.Highs(); h.setOptionValue('output_flag',False); h.setOptionValue('threads',1)
        nc=s.nc
        for j in range(nc):
            lo,hi=((float(tlo),165.0) if j==0 else (0.0,187.0)); h.addCol(0.0,lo,hi,0,np.array([],dtype=np.int32),np.array([],dtype=float))
        h.addCol(1.0,0.0,highspy.kHighsInf,0,np.array([],dtype=np.int32),np.array([],dtype=float))
        for cs,k,sl in s.R:
            idx=np.array([c for c,_ in cs]+[nc],dtype=np.int32); val=np.array([a for _,a in cs]+[1.0])
            h.addRow(-k,highspy.kHighsInf,len(idx),idx,val)
        h.run()
        if h.getModelStatus()!=highspy.HighsModelStatus.kOptimal: return False
        y=np.array(h.getSolution().row_dual)
        return s._cert(y,True,tlo)[0]
    def closed(s):
        try: ob=s.solve()
        except LPFail: return None
        if ob is None:
            _,has,ray=s.h.getDualRay()
            s.ncert+=1
            if not has:
                if not s._aux_cert(Fr(0)): s.nfail+=1; s.fails.append(('noray',))
                return (1<<s.nr)-1
            ok,b=s._cert(np.array(ray),True,Fr(0))
            if not ok and not s._aux_cert(Fr(0)): s.nfail+=1; s.fails.append(('inf',float(b)))
            return mask_of(np.abs(np.array(ray))>1e-9)
        if ob<s.t0-1e-7:
            y=np.array(s.h.getSolution().row_dual)
            ok,b=s._cert(y,False,Fr(0))
            s.ncert+=1
            if not ok: s.nfail+=1; s.fails.append(('opt',ob,float(b)))
            elif s.worst is None or b>s.worst: s.worst=b
            return s.used()
        return None
    def minexpr2(s,e):
        """as LP2.minexpr2; also returns an exact lower bound of e (or certifies infeasibility). t in [t0,165]."""
        h=s.h; h.changeColBounds(0,s.t0,165.0); h.changeColCost(0,0.0)
        for c,v in e.c.items(): h.changeColCost(c,-v)
        s.lastlb=None
        try:
            r=s.solve()
            if r is None:
                _,has,ray=h.getDualRay(); s.lastinf=False
                if has: s.lastinf=s._cert(np.array(ray),True,s.t0F)[0]
                if not s.lastinf: s.lastinf=s._aux_cert(s.t0F)
                res=(None, mask_of(np.abs(np.array(ray))>1e-9) if has else (1<<s.nr)-1)
            else:
                res=(-r+e.k,s.used()); y=np.array(s.h.getSolution().row_dual)
                best=None
                for sign in (1,-1):
                    rr,K,Ys=s._combo(y,sign)
                    d={c:Fr(v) for c,v in e.c.items()}
                    for c,v in rr.items(): d[c]=d.get(c,Fr(0))-v
                    lb=-s._maxbox({c:-v for c,v in d.items()},s.t0F,Fr(165))+Fr(e.k)-K-Ys
                    best=lb if best is None else max(best,lb)
                s.lastlb=best
        except LPFail: res=(-1e9,(1<<s.nr)-1)
        for c in e.c: h.changeColCost(c,0.0)
        h.changeColCost(0,1.0); h.changeColBounds(0,0.0,165.0)
        return res

def add_member_c(lp,cl,name,items,slacks):
    """eng.add_member with per-row slack for the rows 'group trace <= size - amount' (slacks[g] for item g)"""
    new={}; tot=X(); done=set()
    for gi,(ats,am) in enumerate(items):
        ats=[a for a in ats if a in cl.atoms]
        sz=Sum(cl.atoms[a] for a in ats); left=sz-am
        for a in ats: assert a not in done; done.add(a)
        if left.zero():
            for a in ats: new[a]=cl.atoms[a]
            continue
        grp=X()
        for a in ats:
            n=lp.col(); lp.ge0(cl.atoms[a]-n); new[a]=cl.atoms[a]-n; new[a|{name}]=n; grp=grp+n; tot=tot+n
        lp.cur=BASE+slacks.get(gi,Fr(0)); lp.ge0(left-grp); lp.cur=BASE
    for a,e in cl.atoms.items():
        if a in done: continue
        n=lp.col(); lp.ge0(e-n); new[a]=e-n; new[a|{name}]=n; tot=tot+n
    o=S-tot; lp.ge0(o); new[frozenset([name])]=o
    return Clique(cl.mem+(name,),new)

class Solver7(Solver5):
    def mklp(s,t0): return CertLP(t0)
    def intro(s,st,p,depth):
        lp=s.lp; fn=s.intros[st.nint]; s.pmask=0
        try: r=fn(s,st,p)
        except Split as sp:
            return s.two(st,depth,[[sp.e],[-sp.e]],'split',None)
        pmask=s.pmask
        if r is None:
            n=st.copy(); n.__dict__.update({k:v for k,v in st.__dict__.items() if k not in n.__dict__}); n.gen=st.gen; n.nint+=1
            return s.rec(n,depth)
        name,ctx,items=r[:3]
        cl=ctx; cost=X(); checks=[]
        for gi,(ats,am) in enumerate(items):
            sz=Sum(cl.atoms[a] for a in ats if a in cl.atoms)
            checks.append(('am',gi,am))
            if not (sz-am).zero(): checks.append(('left',gi,sz-am))
            cost=cost+am
        checks.append(('cost',None,T-cost))
        slacks={}
        for kind,gi,e in checks:
            if not e.c:
                assert e.k>-1e-9,('bad const',name)
                if kind=='left' and e.k<0: slacks[gi]=Fr(-e.k)
                if kind=='cost' and e.k<0: lp.qover=max(lp.qover,Fr(-e.k))
                continue
            m,u=lp.minexpr2(e)
            if m is None:
                lp.ncert+=1
                if not lp.lastinf: lp.nfail+=1; lp.fails.append(('inf-intro',name))
                s.leaves+=1; return u|pmask,('leaf',)
            assert m>-1e-6,('invalid query',name,m,e.c,e.k)
            pmask|=u
            lb=lp.lastlb
            if lb is not None and lb<0:
                if kind=='left': slacks[gi]=-lb; lp.maxslack=max(lp.maxslack,-lb)
                elif kind=='cost': lp.qover=max(lp.qover,-lb)
        nr,nc=lp.nr,lp.nc
        n=st.copy(); n.__dict__.update({k:v for k,v in st.__dict__.items() if k not in n.__dict__})
        c2=add_member_c(lp,cl,name,items,slacks)
        if ctx in n.cl: n.cl[n.cl.index(ctx)]=c2 if not (len(r)>3 and r[3]) else ctx
        if c2 not in n.cl: n.cl.append(c2)
        n.nint+=1; n.names.add(name)
        for a in items.ltx if isinstance(items,It) else (): n.ltx.add(a)
        for a in items.lty if isinstance(items,It) else (): n.lty.add(a); n.ltx.add(a)
        s.mk_tests(n); u,tr=s.rec(n,depth); lp.trunc(nr,nc)
        if u>>nr: u=(u&((1<<nr)-1))|pmask
        else: return u,tr
        return u,('q',name)
