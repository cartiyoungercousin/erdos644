import sys,os,time
os.environ.setdefault('OMP_NUM_THREADS','1')
from strat import *; from eng5 import *; import strat2
import multiprocessing as mp
# usage: run6.py t0 names lib_in lib_out maxsec workers 'constraint;constraint;...'   each constraint: python expr in x,y,z,T (>=0)
t0=float(sys.argv[1]); names=sys.argv[2].split(','); lib_in=sys.argv[3]; lib_out=sys.argv[4]; ms=float(sys.argv[5]); NW=int(sys.argv[6])
cons=[c for c in sys.argv[7].split(';') if c.strip()] if len(sys.argv)>7 else []
ALL=dict(G=G,F=F,I=I,Wif=Wif,Wgi=Wgi,Wig=Wig,H1=H1,H2=H2,H3=H3); ALL.update(strat2.EXTRA)
def setup2(s,st):
    setup(s,st); lp=s.lp
    for c in cons: lp.ge0(eval(c,{'x':st.x,'y':st.y,'z':st.z,'T':T,'S':S}))
if __name__=='__main__':
    lib=Lib(lib_in); lib.path=lib_out; lib.save()
    pool=mp.Pool(NW) if NW>1 else None
    s=Solver5(t0,lib,setup2,[ALL[n] for n in names],maxsec=ms,verbose=False,pool=pool,log=lambda m:print(m,flush=True),K=int(os.environ.get('KB','10')))
    r=s.run()
    print('closed' if r else 'survivor','nodes',s.nodes,'leaves',s.leaves,'depth',s.depthmax,'scans',s.nscan,'scantime %.0f'%s.scantime,'time %.1f'%(time.time()-s.start),'lib',{k:len(v) for k,v in lib.cov.items()},flush=True)
    if not r: print(s.surv[0]); show(s.surv[1],s.surv[2])
    lib.save()
    if pool: pool.terminate()
