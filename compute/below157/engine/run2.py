import sys,os,time,pickle; from strat import *; from eng2 import *; import strat2
t0=float(sys.argv[1]); names=sys.argv[2].split(','); ms=float(sys.argv[3])
lib=Lib(os.environ.get("LIB","lib_paper.json")); ALL=dict(G=G,F=F,I=I,Wif=Wif,Wgi=Wgi,Wig=Wig,H1=H1,H2=H2,H3=H3); ALL.update(strat2.EXTRA)
s=(Solver4 if os.environ.get("SOFT") else Solver3)(t0,lib,setup,[ALL[n] for n in names],maxsec=ms,verbose=len(sys.argv)>5)
r=s.run(); print('closed' if r else 'survivor','nodes',s.nodes,'leaves',s.leaves,'solves',s.lp.solves,'depth',s.depthmax,'lpfail',getattr(s.lp,'fail',0),'time %.1f'%(time.time()-s.start))
if not r: print(s.surv[0]); show(s.surv[1],s.surv[2])
elif len(sys.argv)>4 and sys.argv[4]!='-': pickle.dump(dict(t0=t0,names=names,eta=ETA,tree=s.tree),open(sys.argv[4],'wb'))
