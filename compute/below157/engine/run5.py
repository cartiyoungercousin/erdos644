import sys,os,time
os.environ.setdefault('OMP_NUM_THREADS','1')
from strat import *; from eng5 import *; import strat2
import multiprocessing as mp
# usage: run5.py t0 names lib_in lib_out maxsec box(6) workers
t0=float(sys.argv[1]); names=sys.argv[2].split(','); lib_in=sys.argv[3]; lib_out=sys.argv[4]; ms=float(sys.argv[5])
box=[float(a) for a in sys.argv[6:12]]; NW=int(sys.argv[12])
ALL=dict(G=G,F=F,I=I,Wif=Wif,Wgi=Wgi,Wig=Wig,H1=H1,H2=H2,H3=H3); ALL.update(strat2.EXTRA)
def setup2(s,st):
    setup(s,st); lp=s.lp
    for e,lo,hi in ((st.x,box[0],box[1]),(st.y,box[2],box[3]),(st.z,box[4],box[5])):
        lp.ge0(e-lo); lp.ge0(hi-e)
if __name__=='__main__':
    lib=Lib(lib_in); lib.path=lib_out; lib.save()
    pool=mp.Pool(NW) if NW>1 else None
    s=Solver5(t0,lib,setup2,[ALL[n] for n in names],maxsec=ms,verbose=False,pool=pool,log=lambda m:print(m,flush=True))
    r=s.run()
    print('closed' if r else 'survivor','nodes',s.nodes,'leaves',s.leaves,'depth',s.depthmax,'scans',s.nscan,'scantime %.0f'%s.scantime,'time %.1f'%(time.time()-s.start),'lib',{k:len(v) for k,v in lib.cov.items()},flush=True)
    if not r: print(s.surv[0]); show(s.surv[1],s.surv[2])
    lib.save()
    if pool: pool.terminate()
