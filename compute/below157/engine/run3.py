import sys,os,time,pickle; from strat import *; from eng2 import *; import strat2
# usage: run3.py t0 names maxsec out xlo xhi ylo yhi zlo zhi
t0=float(sys.argv[1]); names=sys.argv[2].split(','); ms=float(sys.argv[3]); out=sys.argv[4]
box=[float(a) for a in sys.argv[5:11]]
lib=Lib(os.environ.get("LIB","lib_paper.json")); ALL=dict(G=G,F=F,I=I,Wif=Wif,Wgi=Wgi,Wig=Wig,H1=H1,H2=H2,H3=H3); ALL.update(strat2.EXTRA)
def setup2(s,st):
    setup(s,st); lp=s.lp
    for e,lo,hi in ((st.x,box[0],box[1]),(st.y,box[2],box[3]),(st.z,box[4],box[5])):
        lp.ge0(e-lo); lp.ge0(hi-e)
s=Solver3(t0,lib,setup2,[ALL[n] for n in names],maxsec=ms,verbose=False)
r=s.run(); print('closed' if r else 'survivor','nodes',s.nodes,'leaves',s.leaves,'solves',s.lp.solves,'depth',s.depthmax,'time %.1f'%(time.time()-s.start))
if not r: print(s.surv[0]); show(s.surv[1],s.surv[2])
