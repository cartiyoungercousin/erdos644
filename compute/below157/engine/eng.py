import itertools, time, numpy as np, highspy, json, os, sys
S=187.0
ETA=float(os.environ.get('ETA','0.001'))   # adversary needs every cover load >= t+ETA (ties close)
class X:                       # linear expression {col:coef}+k ; col 0 is t
    __slots__=('c','k')
    def __init__(s,c=None,k=0.0): s.c=c or {}; s.k=k
    @staticmethod
    def of(v): return v if isinstance(v,X) else X({},v)
    def __add__(s,o):
        o=X.of(o); c=dict(s.c)
        for n,v in o.c.items():
            w=c.get(n,0)+v
            if w==0: c.pop(n,None)
            else: c[n]=w
        return X(c,s.k+o.k)
    __radd__=__add__
    def __neg__(s): return X({n:-v for n,v in s.c.items()},-s.k)
    def __sub__(s,o): return s+(-X.of(o))
    def __rsub__(s,o): return X.of(o)-s
    def __mul__(s,a): return X({n:v*a for n,v in s.c.items()},s.k*a) if a else X()
    __rmul__=__mul__
    def __truediv__(s,a): return s*(1/a)
    def ev(s,p): return s.k+sum(v*p[n] for n,v in s.c.items())
    def zero(s): return not s.c and abs(s.k)<1e-12
T=X({0:1.0})
f=S-T; H0=2*S-T; Q=2*T-S; P=3*T-2*S; L=P-f; XM=(4*T-2*S)/3
def Sum(it):
    r=X()
    for e in it: r=r+e
    return r
# --------------------------------------------------------------- cover library
def lam_vertices(nb,optsets):
    H=set()
    for b in range(nb): H.add(tuple(1 if i==b else 0 for i in range(nb)))
    for os_ in optsets:
        for o1,o2 in itertools.combinations(os_,2):
            v=tuple((1 if i in o1 else 0)-(1 if i in o2 else 0) for i in range(nb))
            if v>tuple(-a for a in v): H.add(v)
            else: H.add(tuple(-a for a in v))
    H=list(H); out=set()
    if nb==1: return [(1.0,)]
    A=[];
    for comb in itertools.combinations(H,nb-1): A.append([[1]*nb]+[list(h) for h in comb])
    A=np.array(A,float); d=np.abs(np.linalg.det(A)); A=A[d>1e-9]
    b=np.zeros((len(A),nb,1)); b[:,0]=1
    l=np.linalg.solve(A,b)[:,:,0]
    l=l[(l>-1e-9).all(1)]
    return [tuple(r) for r in np.unique(np.round(l,9)+0.0,axis=0)]
class Lib:
    def __init__(s,path='lib.json'):
        s.path=path; s.cov={}; s.seen=set(); s.raw=[]
        if os.path.exists(path):
            for sz,m in json.load(open(path)): s.add(sz,{int(k):[tuple(o) for o in v] for k,v in m.items()},save=False)
    def save(s): json.dump([(a,b) for a,b in s.raw],open(s.path,'w'))
    def add(s,sz,m,save=True):
        """m: type bitmask -> list of block tuples"""
        nb=7-sz; full=(1<<sz)-1
        for a,b in itertools.combinations(m,2):
            if a|b==full: assert all(set(x)&set(y) for x in m[a] for y in m[b]),(sz,m)
        verts=lam_vertices(nb,[tuple(v) for v in m.values()])
        R=[]
        for l in verts:
            r=np.zeros(1<<sz)
            for ty,os_ in m.items(): r[ty]=min(sum(l[b] for b in o) for o in os_)
            R.append(r)
        keep=[]
        for i,r in enumerate(R):
            if any((j!=i and (R[j]>=r-1e-12).all() and ((R[j]>r+1e-12).any() or j<i)) for j in range(len(R))): continue
            keep.append(r)
        R=np.array(keep) if keep else np.zeros((1,1<<sz)); new=0; asg=set(m)
        for p in itertools.permutations(range(sz)):
            idx=np.zeros(1<<sz,int)
            for ty in range(1<<sz):
                idx[ty]=sum(1<<p[i] for i in range(sz) if ty>>i&1)
            RR=np.zeros_like(R); RR[:,idx]=R
            RR=RR[np.lexsort(RR.T)]
            am=sum(1<<int(idx[ty]) for ty in asg); key=(sz,am,RR.round(7).tobytes())
            if key in s.seen: continue
            s.seen.add(key); s.cov.setdefault(sz,[]).append((RR,am)); new+=1
        if new: s.raw.append((sz,{str(k):[list(o) for o in v] for k,v in m.items()})); s.pack(sz)
        if save: s.save()
        return new
    def pack(s,sz):
        cs=[c for c,_ in s.cov[sz]]; s.__dict__.setdefault('A',{})[sz]=np.array([a for _,a in s.cov[sz]],dtype=object); mv=max(len(c) for c in cs)
        A=np.zeros((len(cs),mv,1<<sz))
        for i,c in enumerate(cs): A[i,:len(c)]=c
        s.__dict__.setdefault('M',{})[sz]=A
def need(types,full): return [a for a in types if any(a|b==full for b in types)]
def find_cover(sz,v,types,tl=20,ub=2000):
    """best fractional cover for projected sizes v[type]; returns (load,map)"""
    from scipy.optimize import milp, LinearConstraint, Bounds
    from scipy.sparse import coo_matrix
    nb=7-sz; full=(1<<sz)-1
    size={ty:max(v[ty],0.02) for ty in types}
    if nb==1:
        m={ty:[(0,)] for ty in types}; return sum(v[ty] for ty in types),m
    masks=[m for r in range(1,nb+1) for m in itertools.combinations(range(nb),r)]
    A_,M=len(types),len(masks); n=2*A_*M+1
    zi=lambda a,m:a*M+m; am=lambda a,m:A_*M+a*M+m
    I=[];J=[];V=[];lo=[];hi=[]
    def add(d,l,h):
        for k,x in d: I.append(len(lo));J.append(k);V.append(x)
        lo.append(l);hi.append(h)
    for a,ty in enumerate(types):
        add([(am(a,m),1) for m in range(M)],size[ty],size[ty])
        for m in range(M): add([(am(a,m),1),(zi(a,m),-size[ty])],-np.inf,0)
    for a,b in itertools.combinations(range(A_),2):
        if types[a]|types[b]==full:
            for m1 in range(M):
                dis=[m2 for m2 in range(M) if not set(masks[m1])&set(masks[m2])]
                for m2 in dis: add([(zi(a,m1),1),(zi(b,m2),1)],-np.inf,1)
    for bl in range(nb):
        add([(am(a,m),1) for a in range(A_) for m in range(M) if bl in masks[m]]+[(n-1,-1)],-np.inf,0)
    obj=np.zeros(n);obj[-1]=1
    res=milp(obj,constraints=LinearConstraint(coo_matrix((V,(I,J)),shape=(len(lo),n)).tocsr(),lo,hi),
             integrality=np.r_[np.ones(A_*M),np.zeros(A_*M+1)],bounds=Bounds(0,np.r_[np.ones(A_*M),np.full(A_*M,2000),[ub]]),
             options={'time_limit':tl})
    if res.x is None: return None,None
    mp={}
    for a,ty in enumerate(types):
        mp[ty]=[masks[m] for m in range(M) if res.x[am(a,m)]>1e-6]
    # enlarge options
    for ty in types:
        opp=[o for u in types if u|ty==full and u!=ty for o in mp[u]]
        ok=[m for m in masks if all(set(m)&set(o) for o in opp)]
        ok=[m for m in ok if not any(set(k)<set(m) for k in ok)]
        mp[ty]=ok
    return res.fun,mp
# ---------------------------------------------------------------- LP wrapper
class LPFail(Exception): pass
class LP:
    def __init__(s,tlo,thi=165.0):
        h=highspy.Highs(); h.setOptionValue('output_flag',False); h.setOptionValue('threads',1); h.setOptionValue('presolve','off')
        s.h=h; s.nc=0; s.nr=0; s.solves=0
        s.col(tlo,thi)
        h.changeObjectiveSense(highspy.ObjSense.kMaximize); h.changeColCost(0,1.0)
    def col(s,lo=0.0,hi=highspy.kHighsInf):
        s.h.addCol(0.0,lo,hi,0,np.array([],dtype=np.int32),np.array([],dtype=float)); s.nc+=1; return X({s.nc-1:1.0})
    def ge0(s,e):
        s.h.addRow(-e.k,highspy.kHighsInf,len(e.c),np.fromiter(e.c.keys(),np.int32,len(e.c)),np.fromiter(e.c.values(),float,len(e.c))); s.nr+=1
    def trunc(s,nr,nc):
        if s.nr>nr: s.h.deleteRows(s.nr-nr,np.arange(nr,s.nr,dtype=np.int32)); s.nr=nr
        if s.nc>nc: s.h.deleteCols(s.nc-nc,np.arange(nc,s.nc,dtype=np.int32)); s.nc=nc
    def solve(s):
        s.solves+=1; s.h.run(); st=s.h.getModelStatus()
        if st==highspy.HighsModelStatus.kInfeasible: return None
        if st!=highspy.HighsModelStatus.kOptimal:
            s.h.clearSolver(); s.h.run(); st=s.h.getModelStatus()
            if st==highspy.HighsModelStatus.kInfeasible: return None
            if st!=highspy.HighsModelStatus.kOptimal:
                for opt,val in (('presolve','on'),('solver','ipm')):
                    s.h.clearSolver(); s.h.setOptionValue(opt,val); s.h.run(); st=s.h.getModelStatus()
                    if st in (highspy.HighsModelStatus.kOptimal,highspy.HighsModelStatus.kInfeasible): break
                s.h.setOptionValue('solver','choose'); s.h.setOptionValue('presolve','off'); s.fail=getattr(s,'fail',0)+1
                if st==highspy.HighsModelStatus.kInfeasible: return None
            if st!=highspy.HighsModelStatus.kOptimal:
                for opts in ((('simplex_strategy',4),),(('simplex_scale_strategy',0),),(('primal_feasibility_tolerance',1e-9),('dual_feasibility_tolerance',1e-9))):
                    s.h.clearSolver()
                    for o,v in opts: s.h.setOptionValue(o,v)
                    s.h.run(); st=s.h.getModelStatus()
                    for o,v in (('simplex_strategy',1),('simplex_scale_strategy',1),('primal_feasibility_tolerance',1e-7),('dual_feasibility_tolerance',1e-7)): s.h.setOptionValue(o,v)
                    if st==highspy.HighsModelStatus.kInfeasible: return None
                    if st==highspy.HighsModelStatus.kOptimal: break
            if st!=highspy.HighsModelStatus.kOptimal: s.giveup=getattr(s,'giveup',0)+1; raise LPFail(str(st))
        return s.h.getInfo().objective_function_value
    def pt(s): return np.array(s.h.getSolution().col_value)
    def minexpr(s,e):
        s.h.changeColCost(0,0.0)
        for c,v in e.c.items(): s.h.changeColCost(c,-v)
        r=s.solve(); p=None if r is None else s.pt()
        for c in e.c: s.h.changeColCost(c,0.0)
        s.h.changeColCost(0,1.0)
        return (None,None) if r is None else (-r+e.k,p)
# ---------------------------------------------------------------- state
class Clique:
    def __init__(s,mem,atoms): s.mem=tuple(mem); s.atoms=atoms     # frozenset->X
    def proj(s,sub):
        out={}
        sub=frozenset(sub)
        for a,e in s.atoms.items():
            k=a&sub
            if k: out[k]=out.get(k,X())+e
        return out
    def inter(s,sub):
        sub=frozenset(sub); return Sum(e for a,e in s.atoms.items() if sub<=a)
class State:
    def __init__(s): s.cl=[]; s.dis=[]; s.nint=0; s.cache=None; s.tests=[]; s.names=set(); s.ltx=set(); s.lty=set()
    def copy(s):
        n=State(); n.cl=list(s.cl); n.dis=list(s.dis); n.nint=s.nint; n.tests=list(s.tests); n.names=set(s.names); n.ltx=set(s.ltx); n.lty=set(s.lty); return n
def add_member(lp,cl,name,items):
    """reply `name` avoiding amounts items=[(list of atoms, X amount)] in clique cl. returns new Clique; adds cols, rows"""
    q={}
    new={}; tot=X(); 
    done=set()
    for ats,am in items:
        ats=[a for a in ats if a in cl.atoms]
        sz=Sum(cl.atoms[a] for a in ats); left=sz-am
        for a in ats: assert a not in done; done.add(a)
        if left.zero():
            for a in ats: new[a]=cl.atoms[a]
            continue
        grp=X()
        for a in ats:
            n=lp.col(); lp.ge0(cl.atoms[a]-n); new[a]=cl.atoms[a]-n; new[a|{name}]=n; grp=grp+n; tot=tot+n
        lp.ge0(left-grp)
    for a,e in cl.atoms.items():
        if a in done: continue
        n=lp.col(); lp.ge0(e-n); new[a]=e-n; new[a|{name}]=n; tot=tot+n
    o=S-tot; lp.ge0(o); new[frozenset([name])]=o
    return Clique(cl.mem+(name,),new)
class It(list):
    ltx=();lty=()
class Survivor(Exception): pass
class Dead(Exception): pass
class Split(Exception):
    def __init__(s,e): s.e=e
class Solver:
    def __init__(s,t0,lib,setup,intros,verbose=True,minimal=True,tl=20,maxsec=560,find=True):
        s.lp=LP(t0); s.t0=t0; s.lib=lib; s.intros=intros; s.nodes=0; s.leaves=0; s.v=verbose; s.tl=tl; s.start=time.time(); s.maxsec=maxsec; s.find=find
        s.depthmax=0; s.hist={}
        st=State(); setup(s,st); s.root=st; s.surv=None; s.usecount={}
        s.mk_tests(st)
    def mk_tests(s,st):
        """all testable anchor sets with structurally empty intersection"""
        st.tests=[]; seen=set()
        for ci,c in enumerate(st.cl):
            for sz in range(2,8):
                for sub in itertools.combinations(sorted(c.mem),sz):
                    if sub in seen: continue
                    fs=frozenset(sub)
                    if any(fs<=a for a in c.atoms): continue
                    seen.add(sub)
                    if sz==2: st.tests.append((2,sub,ci,None,None)); continue
                    # skip if contains smaller good set? keep all
                    M=np.zeros((1<<sz,s.lp.nc)); K=np.zeros(1<<sz); ex={}
                    for k,e in c.proj(sub).items():
                        ty=sum(1<<i for i,m in enumerate(sub) if m in k)
                        ex[ty]=e; K[ty]=e.k
                        for cc,v in e.c.items(): M[ty,cc]=v
                    nd=need(list(ex),(1<<sz)-1); st.tests.append((sz,sub,ci,(M,K,nd,sum(1<<q for q in nd),{}),ex))
        st.gen=s.gen_dis(st)
        # evaluate matrix for general disjunctions
    def gen_dis(s,st):
        """minimality for good triples, gap for pairs; each = (tag, [alts]) alt=list of exprs>=0"""
        D=list(st.dis); x,y=st.x,st.y; seen=set()
        for c in st.cl:
            for a,b in itertools.combinations(sorted(c.mem),2):
                if (a,b) in seen or (a,b) in (('B','C'),('B','E')): continue
                seen.add((a,b)); e=c.inter((a,b))
                D.append((('gap',a,b),[[2*f-e]]+([[e-y]] if (a,b) not in st.lty else [])))
        for (sz,sub,ci,mk,ex) in st.tests:
            if sz==3 and sub!=('B','C','E'):
                d=[ex.get(3,X()),ex.get(5,X()),ex.get(6,X())]; prs=[(sub[0],sub[1]),(sub[0],sub[2]),(sub[1],sub[2])]
                al=[[e-XM] for e,q in zip(d,prs) if e.c and q not in st.ltx]
                if ('B','C') in prs:
                    o=[d[i] for i in range(3) if prs[i]!=('B','C')]
                    op=[prs[i] for i in range(3) if prs[i]!=('B','C')]; al+=[[e-x] for e,q in zip(o,op) if q not in st.ltx]+[[o[0]-y,o[1]-y]]*(not any(q in st.lty for q in op))
                else: al+=[[u-y,v-y] for (u,q1),(v,q2) in itertools.combinations(list(zip(d,prs)),2) if u.c and v.c and q1 not in st.lty and q2 not in st.lty]
                D.append((('min',)+sub,al))
        return D
    def violated(s,st,p,tol=1e-6):
        out=[]; t=p[0]
        for i,(tag,al) in enumerate(st.gen):
            best=max(min(e.ev(p) for e in a) for a in al)
            if best<-tol: out.append((-best,('g',i)))
        for ti,(sz,sub,ci,mk,ex) in enumerate(st.tests):
            if mk is None or sz not in getattr(s.lib,'M',{}): continue
            v=mk[0]@p[:mk[0].shape[1]]+mk[1]
            L_=(s.lib.M[sz]@v).max(1); k=np.nonzero(L_<t+ETA-tol)[0]; k=k[[(mk[3]&~a)==0 for a in s.lib.A[sz][k]]] if len(k) else k
            if len(k):
                k=k[np.argsort(L_[k])][:6]
                for j in k: out.append((t+ETA-L_[j],('c',ti,int(j))))
        return out
    def alts(s,st,d):
        if d[0]=='g': return st.gen[d[1]]
        _,ti,j=d; sz,sub,ci,mk,ex=st.tests[ti]
        al=[]
        for r in s.lib.M[sz][j]:
            if not r.any(): continue
            al.append([Sum(ex[ty]*float(r[ty]) for ty in ex if r[ty]>1e-12)-T-ETA])
        return (('cov',sub,j),al)
    def search_cover(s,st,p):
        got=0; t=p[0]
        for (sz,sub,ci,mk,ex) in sorted(st.tests,key=lambda q:-q[0]):
            if mk is None: continue
            if not mk[2] or sz==7:
                if mk[2]: continue
                raise Dead
            v=mk[0]@p[:mk[0].shape[1]]+mk[1]
            key=(sz,tuple(mk[2]),tuple(np.round(v,3)))
            if key in s.hist: load,m=s.hist[key]
            else:
                load,m=find_cover(sz,v,mk[2],s.tl,t+ETA/2); s.hist[key]=(load,m)
            s.ms=getattr(s,'ms',0)+1
            if load is not None and load<t+ETA-2e-6:
                n=s.lib.add(sz,m); got+=n
                if n:
                    if s.v: print('   new cover',s.nodes,sub,'load %.3f t %.3f'%(load,t),flush=True)
                    return got
        return got
    def run(s):
        try: r=s.rec(s.root,0)
        except Survivor: r=False
        return r
    def rec(s,st,depth):
        lp=s.lp; ob=lp.solve(); s.nodes+=1; s.depthmax=max(depth,s.depthmax)
        if s.nodes%500==0 and s.v: print('  nodes',s.nodes,'leaves',s.leaves,'depth',depth,'solves',lp.solves,'%.0fs'%(time.time()-s.start),flush=True)
        if ob is None: s.leaves+=1; return True
        if time.time()-s.start>s.maxsec: s.surv=('time',st,lp.pt()); raise Survivor
        p=lp.pt(); viol=s.violated(st,p)
        if not viol and s.find:
            try: got=s.search_cover(st,p)
            except Dead: s.leaves+=1; return True
            if got: viol=s.violated(st,p)
        if viol: return s.branch(st,viol,depth)
        if st.nint<len(s.intros):
            return s.intro(st,p,depth)
        s.surv=('point',st,p); raise Survivor
    def pos(s,e):
        """is e>=0 on the node? True/False, or split"""
        m,_=s.lp.minexpr(e)
        if m is None or m>=-1e-7: return True
        m,_=s.lp.minexpr(-e)
        if m is None or m>=-1e-7: return False
        raise Split(e)
    def branch(s,st,viol,depth,K=10):
        lp=s.lp; viol.sort(key=lambda a:-a[0]); best=None
        # diversify: few options first
        cand=[]
        for vv,d in viol[:60]:
            tag,al=s.alts(st,d); cand.append((len(al)-min(vv,20)/5,tag,al))
        cand.sort(key=lambda a:a[0])
        for _,tag,al in cand[:K]:
            ch=[]; nr=lp.nr
            for a in al:
                for e in a: lp.ge0(e)
                ob=lp.solve(); lp.trunc(nr,lp.nc)
                if ob is not None: ch.append((ob,a))
                if best is not None and len(ch)>best[0][0]: break
            else:
                sc=(len(ch),sum(o-s.t0 for o,_ in ch))
                if best is None or sc<best[0]: best=(sc,tag,ch,al)
                if len(ch)<=1: break
        sc,tag,ch,al=best; s.usecount[tag]=s.usecount.get(tag,0)+1
        s.leaves+=len(al)-len(ch)
        ch.sort(key=lambda a:-a[0])
        for ob,a in ch:
            nr=lp.nr
            for e in a: lp.ge0(e)
            s.rec(st,depth+1); lp.trunc(nr,lp.nc)
        return True
    def intro(s,st,p,depth):
        lp=s.lp; fn=s.intros[st.nint]
        try: r=fn(s,st,p)      # None (skip) or (name, clique, items[, keep])
        except Split as sp:
            for a in (sp.e,-sp.e):
                nr=lp.nr; lp.ge0(a); s.rec(st,depth+1); lp.trunc(nr,lp.nc)
            return True
        if r is None:
            n=st.copy(); n.x,n.y,n.z=st.x,st.y,st.z; n.gen=st.gen; n.nint+=1; n.__dict__.update({k:v for k,v in st.__dict__.items() if k not in n.__dict__}); return s.rec(n,depth)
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
            m,_=lp.minexpr(e)
            if m is None: s.leaves+=1; return True
            assert m>-1e-6,('invalid query',name,m,e.c,e.k)
        nr,nc=lp.nr,lp.nc
        n=st.copy(); n.__dict__.update({k:v for k,v in st.__dict__.items() if k not in n.__dict__})
        c2=add_member(lp,cl,name,items)
        if ctx in n.cl: n.cl[n.cl.index(ctx)]=c2 if not (len(r)>3 and r[3]) else ctx
        if c2 not in n.cl: n.cl.append(c2)
        n.nint+=1; n.names.add(name)
        for a in items.ltx if isinstance(items,It) else (): n.ltx.add(a)
        for a in items.lty if isinstance(items,It) else (): n.lty.add(a); n.ltx.add(a)
        s.mk_tests(n); s.rec(n,depth); lp.trunc(nr,nc); return True
def fs(*a): return [frozenset(q) for q in a]
def show(st,p,out=print):
    out('t=%.4f x=%.3f y=%.3f z=%.3f'%(p[0],st.x.ev(p),st.y.ev(p),st.z.ev(p)))
    for c in st.cl:
        out(' '.join(c.mem),'|',' '.join('%s:%.2f'%(''.join(sorted(a)),e.ev(p)) for a,e in sorted(c.atoms.items(),key=lambda q:(-len(q[0]),sorted(q[0]))) if e.ev(p)>1e-6))
def gen_query(name,members,order,keep=True):
    """order: list of (inc,exc) patterns over `members`; avoid whole atoms greedily in this order until cost T"""
    def fn(s,st,p):
        cs=[c for c in st.cl if set(members)<=set(c.mem)]
        if not cs: return None
        c=max(cs,key=lambda c:len(c.mem))
        it=[]; used=set(); cost=X()
        for inc,exc in order:
            g=[a for a in c.atoms if set(inc)<=a and not a&set(exc) and a not in used and a&set(members)]
            if not g: continue
            used|=set(g); amt=Sum(c.atoms[a] for a in g)
            if s.pos(T-cost-amt): it.append((g,amt)); cost=cost+amt
            else: it.append((g,T-cost)); cost=T; break
        if not it: return None
        return name,c,it,keep
    return fn
