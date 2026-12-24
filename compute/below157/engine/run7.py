import sys,os,time
os.environ.setdefault('OMP_NUM_THREADS','1')
from strat import *; from cert import *; import strat2
from eng import Lib, show
import multiprocessing as mp
# usage: run7.py t0 names lib_in lib_out maxsec workers 'constraint;...'
t0=float(sys.argv[1]); names=sys.argv[2].split(','); lib_in=sys.argv[3]; lib_out=sys.argv[4]; ms=float(sys.argv[5]); NW=int(sys.argv[6])
cons=[c for c in sys.argv[7].split(';') if c.strip()] if len(sys.argv)>7 else []
ALL=dict(G=G,F=F,I=I,Wif=Wif,Wgi=Wgi,Wig=Wig,H1=H1,H2=H2,H3=H3); ALL.update(strat2.EXTRA)
def setup2(s,st):
    setup(s,st); lp=s.lp
    for c in cons: lp.ge0(eval(c,{'x':st.x,'y':st.y,'z':st.z,'T':T,'S':S}))
if __name__=='__main__':
    lib=Lib(lib_in); lib.path=lib_out; lib.save()
    pool=mp.Pool(NW) if NW>1 else None
    s=Solver7(t0,lib,setup2,[ALL[n] for n in names],maxsec=ms,verbose=False,pool=pool,log=lambda m:print(m,flush=True),K=int(os.environ.get('KB','10')))
    r=s.run(); lp=s.lp
    print('closed' if r else 'survivor','nodes',s.nodes,'leaves',s.leaves,'depth',s.depthmax,'scans',s.nscan,'time %.1f'%(time.time()-s.start),'lib',{k:len(v) for k,v in lib.cov.items()},flush=True)
    print('CERT: closures certified exactly',lp.ncert-lp.nfail,'of',lp.ncert,'failures',lp.nfail,lp.fails[:10],'worst t-bound',float(lp.worst) if lp.worst is not None else None,
          'max trace slack',float(lp.maxslack),'max request overshoot',float(lp.qover),flush=True)
    if not r: print(s.surv[0]); show(s.surv[1],s.surv[2])
    lib.save()
    if pool: pool.terminate()
