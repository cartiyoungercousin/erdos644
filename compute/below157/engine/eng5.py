"""Solver5: Solver3 plus in-place cover discovery. When a node has no violated test after all requests,
search covers by MILP for every good anchor subset at the LP point, add them to the library and continue at that node.
Library growth only adds closing rules, so nodes already closed stay closed."""
import os, time, itertools, json
from eng2 import *
import multiprocessing as mp

def _task(a):
    sub,sz,v,types,ub=a
    try: load,m=find_cover(sz,v,types,8,ub)
    except Exception: return sub,None,None
    return sub,load,m

class Solver5(Solver3):
    def __init__(s,*a,pool=None,margin=0.05,maxadd=6,log=None,**k):
        s.libver=0; s.pool=pool; s.margin=margin; s.maxadd=maxadd; s.nscan=0; s.scantime=0.0; s.log=log or print
        super().__init__(*a,**k)
    def mk_tests(s,st):
        super().mk_tests(st); st.libver=s.libver
    def violated(s,st,p,tol=1e-6):
        if getattr(st,'libver',-1)!=s.libver: s.mk_tests(st)
        return super().violated(st,p,tol)
    def scan(s,st,p):
        t=p[0]; seen=set(); tasks=[]
        for c in st.cl:
            mem=sorted(c.mem)
            for sz in range(3,min(6,len(mem))+1):
                for sub in itertools.combinations(mem,sz):
                    if sub in seen: continue
                    seen.add(sub); fs=frozenset(sub)
                    if any(fs<=a for a in c.atoms): continue
                    v={}
                    for a,e in c.atoms.items():
                        kk=a&fs
                        if kk:
                            ty=sum(1<<i for i,m in enumerate(sub) if m in kk); v[ty]=v.get(ty,0)+e.ev(p)
                    types=need(list(v),(1<<sz)-1)
                    if not types: continue
                    tasks.append((sub,sz,v,types,t))
        T=time.time(); out=[]
        it=s.pool.imap_unordered(_task,tasks) if s.pool else map(_task,tasks)
        for sub,load,m in it:
            if load is not None and load<t+ETA-s.margin: out.append((load,sub,m))
        out.sort(key=lambda r:r[0]); s.nscan+=1; s.scantime+=time.time()-T
        return out
    def rec(s,st,depth):
        lp=s.lp; s.nodes+=1; s.depthmax=max(depth,s.depthmax)
        u=lp.closed()
        if u is not None: s.leaves+=1; return u,('leaf',)
        if time.time()-s.start>s.maxsec: s.surv=('time',st,lp.pt()); raise Survivor
        p=lp.pt(); viol=s.violated(st,p)
        if viol: return s.branch(st,viol,depth)
        if st.nint<len(s.intros): return s.intro(st,p,depth)
        found=s.scan(st,p)
        added=0
        for l,sb,m in found[:s.maxadd]:
            try: added+=s.lib.add(len(sb),m,save=False)
            except AssertionError as e: s.log('  bad cover %s %s'%(sb,e))
        s.log('  scan %d at node %d t=%.4f x=%.3f y=%.3f z=%.3f: %d covers below t, best %s, added %d, lib %s, %.0fs'%(
            s.nscan,s.nodes,p[0],st.x.ev(p),st.y.ev(p),st.z.ev(p),len(found),
            [('%.2f'%l,''.join(sb)) for l,sb,_ in found[:3]],added,{k:len(v) for k,v in s.lib.cov.items()},time.time()-s.start))
        if added:
            s.lib.save(); s.libver+=1; s.amat={}; s.allow={}
            viol=s.violated(st,p)
            if viol: return s.branch(st,viol,depth)
        s.surv=('point',st,p); raise Survivor
