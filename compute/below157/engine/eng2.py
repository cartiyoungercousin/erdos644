"""Conflict-directed backjumping version of the search in eng.py. Every closed node returns
(bitmask of the LP rows its infeasibility certificate uses, proof tree)."""
import numpy as np, highspy, time
from eng import *

def mask_of(b):
    return int.from_bytes(np.packbits(b,bitorder='little').tobytes(),'little') if len(b) else 0

class LP2(LP):
    def __init__(s,t0,thi=165.0):
        super().__init__(0.0,thi); s.t0=t0
    def used(s):
        sol=s.h.getSolution()
        return mask_of(np.abs(np.array(sol.row_dual))>1e-9)
    def closed(s):
        """None if max t >= t0 (node open), else mask of rows used"""
        try: ob=s.solve()
        except LPFail: return None   # undetermined: the node stays open
        if ob is None:
            _,has,ray=s.h.getDualRay()
            if has: return mask_of(np.abs(np.array(ray))>1e-9)
            return (1<<s.nr)-1
        if ob<s.t0-1e-7: return s.used()
        return None
    def minexpr2(s,e):
        h=s.h; h.changeColBounds(0,s.t0,165.0); h.changeColCost(0,0.0)
        for c,v in e.c.items(): h.changeColCost(c,-v)
        try:
            r=s.solve()
            if r is None:
                _,has,ray=h.getDualRay()
                res=(None, mask_of(np.abs(np.array(ray))>1e-9) if has else (1<<s.nr)-1)
            else: res=(-r+e.k,s.used())
        except LPFail: res=(-1e9,(1<<s.nr)-1)   # undetermined: forces a sign split
        for c in e.c: h.changeColCost(c,0.0)
        h.changeColCost(0,1.0); h.changeColBounds(0,0.0,165.0)
        return res

class Solver2(Solver):
    def __init__(s,t0,lib,setup,intros,maxsec=560,verbose=False,K=10,find=False,tl=5):
        s.lp=s.mklp(t0); s.t0=t0; s.lib=lib; s.intros=intros; s.nodes=0; s.leaves=0; s.v=verbose; s.tl=tl; s.start=time.time(); s.maxsec=maxsec; s.find=find
        s.depthmax=0; s.hist={}; s.pmask=0; s.K=K; s.act={}
        st=State(); setup(s,st); s.root=st; s.surv=None; s.usecount={}
        s.mk_tests(st)
    def mklp(s,t0): return LP2(t0)
    def soft(s,e): s.lp.ge0(e)
    def run(s):
        try: u,tree=s.rec(s.root,0); s.tree=tree; return True
        except Survivor: return False
    def pos(s,e):
        m,u=s.lp.minexpr2(e)
        if m is None or m>=-1e-7: s.pmask|=u; return True
        m,u=s.lp.minexpr2(-e)
        if m is None or m>=-1e-7: s.pmask|=u; return False
        raise Split(e)
    def two(s,st,depth,exprs_list,kind,tag):
        """disjunction: exprs_list[i] = list of expressions >= 0"""
        lp=s.lp; used=0; trees=[]
        for al in exprs_list:
            nr=lp.nr
            for e in al: (lp.ge0 if kind=='split' else s.soft)(e)
            u,tr=s.rec(st,depth+1); lp.trunc(nr,lp.nc)
            if not u>>nr: return u,tr
            used|=u&((1<<nr)-1); trees.append((al,tr))
        return used,(kind,tag,trees)
    def rec(s,st,depth):
        lp=s.lp; s.nodes+=1; s.depthmax=max(depth,s.depthmax)
        u=lp.closed()
        if u is not None: s.leaves+=1; return u,('leaf',)
        if time.time()-s.start>s.maxsec: s.surv=('time',st,lp.pt()); raise Survivor
        if s.v and s.nodes%500==0: print('  nodes',s.nodes,'leaves',s.leaves,'depth',depth,'%.0fs'%(time.time()-s.start),flush=True)
        p=lp.pt(); viol=s.violated(st,p)
        if viol: return s.branch(st,viol,depth)
        if st.nint<len(s.intros): return s.intro(st,p,depth)
        s.surv=('point',st,p); raise Survivor
    def branch(s,st,viol,depth):
        lp=s.lp; viol.sort(key=lambda a:-a[0]); best=None
        cand=[]
        for vv,d in viol[:60]:
            tag,al=s.alts(st,d); cand.append((len(al)-min(vv,20)/5-min(s.act.get(tag,0),3),tag,al))
        cand.sort(key=lambda a:a[0])
        nr=lp.nr; base=(1<<nr)-1
        for _,tag,al in cand[:s.K]:
            ch=[]; dead=0; obs=0
            for a in al:
                for e in a: s.soft(e)
                u=lp.closed()
                if u is None: ch.append(a); obs+=lp.h.getInfo().objective_function_value-s.t0
                lp.trunc(nr,lp.nc)
                if u is not None:
                    if not u>>nr: s.leaves+=1; return u,('leaf',)
                    dead|=u&base
                if best is not None and len(ch)>best[0][0]: break
            else:
                sc=(len(ch),obs)
                if best is None or sc<best[0]: best=(sc,tag,ch,al,dead)
                if len(ch)<=1: break
        sc,tag,ch,al,dead=best; used=dead; trees=[]
        s.leaves+=len(al)-len(ch)
        for a in ch:
            for e in a: s.soft(e)
            u,tr=s.rec(st,depth+1); lp.trunc(nr,lp.nc)
            if not u>>nr:
                for k in s.act: s.act[k]*=0.99
                return u,tr
            used|=u&base; trees.append((a,tr))
        s.act[tag]=s.act.get(tag,0)+1
        return used,('br',tag,al,trees)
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
        cl=ctx; cost=X(); cs=[]
        for ats,am in items:
            sz=Sum(cl.atoms[a] for a in ats if a in cl.atoms)
            cs.append(am)
            if not (sz-am).zero(): cs.append(sz-am)
            cost=cost+am
        cs.append(T-cost)
        for e in cs:
            if not e.c: assert e.k>-1e-9,('bad const',name); continue
            m,u=lp.minexpr2(e)
            if m is None: s.leaves+=1; return u|pmask,('leaf',)
            assert m>-1e-6,('invalid query',name,m,e.c,e.k)
            pmask|=u
        nr,nc=lp.nr,lp.nc
        n=st.copy(); n.__dict__.update({k:v for k,v in st.__dict__.items() if k not in n.__dict__})
        c2=add_member(lp,cl,name,items)
        if ctx in n.cl: n.cl[n.cl.index(ctx)]=c2 if not (len(r)>3 and r[3]) else ctx
        if c2 not in n.cl: n.cl.append(c2)
        n.nint+=1; n.names.add(name)
        for a in items.ltx if isinstance(items,It) else (): n.ltx.add(a)
        for a in items.lty if isinstance(items,It) else (): n.lty.add(a); n.ltx.add(a)
        s.mk_tests(n); u,tr=s.rec(n,depth); lp.trunc(nr,nc)
        if u>>nr: u=(u&((1<<nr)-1))|pmask
        else: return u,tr
        return u,('q',name,cl.mem,[(list(ats),am) for ats,am in items],bool(len(r)>3 and r[3]),ctx.mem,tr)

# ---------------------------------------------------------------- vectorised tests
class LazyEx:
    def __init__(s,cl,sub): s.cl=cl; s.sub=sub; s._d=None
    def d(s):
        if s._d is None:
            s._d={sum(1<<i for i,m in enumerate(s.sub) if m in k):e for k,e in s.cl.proj(s.sub).items()}
        return s._d
    def __contains__(s,k): return k in s.d()
    def __getitem__(s,k): return s.d()[k]
    def __iter__(s): return iter(s.d())
    def get(s,k,v=None): return s.d().get(k,v)

class Solver3(Solver2):
    def __init__(s,*a,**k):
        s.allow={}; s.amat={}; super().__init__(*a,**k)
    def libmat(s,sz):
        if sz not in s.amat:
            A=s.lib.M[sz]; s.amat[sz]=A.reshape(-1,A.shape[2])
        return s.amat[sz]
    def allowed(s,sz,ndm):
        k=(sz,ndm)
        if k not in s.allow: s.allow[k]=np.fromiter(((ndm&~a)==0 for a in s.lib.A[sz]),bool,len(s.lib.A[sz]))
        return s.allow[k]
    def mk_tests(s,st):
        nc=s.lp.nc; st.tests=[]; seen=set(); groups={}
        for ci,c in enumerate(st.cl):
            atoms=list(c.atoms.items()); na=len(atoms); mem=c.mem
            Am=np.zeros((na,nc+1))
            for r,(a,e) in enumerate(atoms):
                for col,v in e.c.items(): Am[r,col]=v
                Am[r,nc]=e.k
            inc=np.array([[m in a for m in mem] for a,_ in atoms],np.int64)    # na x nmem
            order=sorted(range(len(mem)),key=lambda i:mem[i])
            for sz in range(2,min(len(mem),7)+1):
                if sz>2 and sz!=3 and sz not in s.lib.M: continue
                for idx in itertools.combinations(order,sz):
                    sub=tuple(mem[i] for i in idx)
                    if sub in seen: continue
                    ty=inc[:,list(idx)]@(1<<np.arange(sz)); full=(1<<sz)-1
                    if (ty==full).any(): continue
                    seen.add(sub)
                    if sz==2: st.tests.append((2,sub,ci,None,None)); continue
                    present=np.zeros(1<<sz,bool); present[ty]=True; present[0]=False
                    q=np.nonzero(present)[0]
                    nd=[int(a) for a in q if ((q|a)==full).any()]
                    ex=LazyEx(c,sub)
                    st.tests.append((sz,sub,ci,(None,None,nd,sum(1<<a for a in nd),{}),ex))
                    if sz in s.lib.M:
                        M=np.zeros((1<<sz,nc+1)); np.add.at(M,ty,Am); M[0]=0
                        groups.setdefault(sz,[]).append((len(st.tests)-1,M,sum(1<<a for a in nd)))
        st.batch={}
        for sz,g in groups.items():
            al=np.stack([s.allowed(sz,n) for _,_,n in g],axis=1)      # ncov x ntest
            keep=al.any(1)
            A=s.libmat(sz); mv=s.lib.M[sz].shape[1]
            A=A.reshape(-1,mv,A.shape[1])[keep].reshape(-1,A.shape[1])
            st.batch[sz]=([t for t,_,_ in g],np.stack([M for _,M,_ in g]),al[keep],np.nonzero(keep)[0],A,mv)
        st.gen=s.gen_dis(st)
        E=[]; astart=[]; dstart=[]; na=0
        for tag,al in st.gen:
            dstart.append(na)
            for a in al:
                astart.append(len(E)); na+=1; E+=a
        G=np.zeros((len(E),nc+1))
        for r,e in enumerate(E):
            for col,v in e.c.items(): G[r,col]=v
            G[r,nc]=e.k
        st.gmat=(G,np.array(astart),np.array(dstart))
    def violated(s,st,p,tol=1e-6):
        t=p[0]; out=[]
        G,astart,dstart=st.gmat
        p1=np.append(p[:G.shape[1]-1],1.0)
        val=G@p1
        best=np.maximum.reduceat(np.minimum.reduceat(val,astart),dstart)
        for i in np.nonzero(best<-tol)[0]: out.append((-best[i],('g',int(i))))
        for sz,(tids,Ms,al,cov,A,mv) in st.batch.items():
            V=Ms@np.append(p[:Ms.shape[2]-1],1.0)                 # ntest x 2^sz
            L_=(A@V.T).reshape(len(cov),mv,len(tids)).max(1)      # ncov x ntest
            L_=np.where(al,L_,np.inf)
            bad=L_<t+ETA-tol
            for j in np.nonzero(bad.any(0))[0]:
                k=np.nonzero(bad[:,j])[0]
                k=k[np.argsort(L_[k,j])][:4]
                for i in k: out.append((t+ETA-L_[i,j],('c',tids[j],int(cov[i]))))
        return out

# ---------------------------------------------------------------- t fixed: maximise the slack of the disjunctive rows
class LP3(LP2):
    def __init__(s,t0):
        h=highspy.Highs(); h.setOptionValue('output_flag',False); h.setOptionValue('threads',1); h.setOptionValue('presolve','off')
        s.h=h; s.nc=0; s.nr=0; s.solves=0; s.t0=t0
        s.col(t0,t0); s.col(-400.0,1.0)
        h.changeObjectiveSense(highspy.ObjSense.kMaximize); h.changeColCost(1,1.0)
    def soft(s,e):
        s.ge0(e-X({1:1.0}))
    def closed(s):
        ob=s.solve()
        if ob is None:
            _,has,ray=s.h.getDualRay()
            if has: return mask_of(np.abs(np.array(ray))>1e-9)
            return (1<<s.nr)-1
        if ob<-1e-7: return s.used()
        return None
    def minexpr2(s,e):
        h=s.h; h.changeColBounds(1,-1e-7,1.0); h.changeColCost(1,0.0)
        for c,v in e.c.items(): h.changeColCost(c,-v)
        r=s.solve()
        if r is None:
            _,has,ray=h.getDualRay()
            u=mask_of(np.abs(np.array(ray))>1e-9) if has else (1<<s.nr)-1
            res=(None,u)
        else: res=(-r+e.k,s.used())
        for c in e.c: h.changeColCost(c,0.0)
        h.changeColCost(1,1.0); h.changeColBounds(1,-400.0,1.0)
        return res

class Solver4(Solver3):
    def __init__(s,t0,lib,setup,intros,**k):
        super().__init__(t0,lib,setup,intros,**k)
    def mklp(s,t0): return LP3(t0)
    def soft(s,e): s.lp.soft(e)
