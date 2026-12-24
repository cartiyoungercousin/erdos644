"""CEGAR on covers: run the engine on a box; at each survivor point search (MILP) for covers of any anchor subset
with load below the survivor's t; add them to the library; repeat.
usage: cegar.py t0 names lib_in lib_out maxiter enginesec box(6) [workers]"""
import sys,os,time,itertools,json
os.environ.setdefault('OMP_NUM_THREADS','1')
from strat import *; from eng2 import *; import strat2
import multiprocessing as mp
t0=float(sys.argv[1]); names=sys.argv[2].split(','); lib_in=sys.argv[3]; lib_out=sys.argv[4]
maxit=int(sys.argv[5]); esec=float(sys.argv[6]); box=[float(a) for a in sys.argv[7:13]]
NW=int(sys.argv[13]) if len(sys.argv)>13 else 2
ALL=dict(G=G,F=F,I=I,Wif=Wif,Wgi=Wgi,Wig=Wig,H1=H1,H2=H2,H3=H3); ALL.update(strat2.EXTRA)
def setup2(s,st):
    setup(s,st); lp=s.lp
    for e,lo,hi in ((st.x,box[0],box[1]),(st.y,box[2],box[3]),(st.z,box[4],box[5])):
        lp.ge0(e-lo); lp.ge0(hi-e)
def task(a):
    sub,sz,v,types,ub=a
    try: load,m=find_cover(sz,v,types,8,ub)
    except Exception as e: return sub,None,None
    return sub,load,m
def scan(st,p,t,pool):
    seen=set(); tasks=[]
    for c in st.cl:
        mem=sorted(c.mem)
        for sz in range(3,min(6,len(mem))+1):
            for sub in itertools.combinations(mem,sz):
                if sub in seen: continue
                seen.add(sub); fs=frozenset(sub)
                if any(fs<=a for a in c.atoms): continue      # structurally non-empty common part
                v={}
                for a,e in c.atoms.items():
                    k=a&fs
                    if k:
                        ty=sum(1<<i for i,m in enumerate(sub) if m in k); v[ty]=v.get(ty,0)+e.ev(p)
                types=need(list(v),(1<<sz)-1)
                if not types: continue
                tasks.append((sub,sz,v,types,t))
    out=[]
    for sub,load,m in pool.imap_unordered(task,tasks):
        if load is not None and load<t-1e-3: out.append((load,sub,m))
    out.sort(key=lambda r:r[0]); return out,len(tasks)
if __name__=='__main__':
    lib=Lib(lib_in); lib.path=lib_out; lib.save()
    pool=mp.Pool(NW); T0=time.time()
    for it in range(maxit):
        s=Solver3(t0,lib,setup2,[ALL[n] for n in names],maxsec=esec,verbose=False)
        r=s.run()
        print('iter',it,'closed' if r else 'survivor','nodes',s.nodes,'leaves',s.leaves,'depth',s.depthmax,'time %.1f'%(time.time()-s.start),'lib',{k:len(v) for k,v in lib.cov.items()},'total %.0f'%(time.time()-T0),flush=True)
        if r: break
        kind,st,p=s.surv
        show(st,p)
        if kind!='point': print('timeout'); break
        t=p[0]; found,nt=scan(st,p,t,pool)
        print('  scanned',nt,'subsets; covers below t:',[('%.2f'%l,''.join(sb)) for l,sb,_ in found[:12]],flush=True)
        if not found: print('TRUE SURVIVOR (no cover of any 3..6 subset below t)'); break
        added=0
        for l,sb,m in found[:8]:
            try: added+=lib.add(len(sb),m,save=False)
            except AssertionError as e: print('  bad cover',sb,e)
        lib.save(); print('  added',added,flush=True)
        if not added: print('no new cover types'); break
    pool.terminate()
