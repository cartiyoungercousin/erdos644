import sys,time
import faulthandler, signal; faulthandler.register(signal.SIGUSR1)
from fractions import Fraction as Fr
from endx import *
import checks2x, libx
# exact version of patched2.py. usage: patchedx.py t(decimal string) 'expr' ...   (each expr <= 0 added to chosen, plus X7)
t=Fr(sys.argv[1]); extra_s=sys.argv[2:]
f=S-t; P=3*t-2*S; Lc=P-f; T5=t-5*f
def extra(t_,x,y,z):
    L=[lt(x,Lc+T5)] if '--noX7' not in extra_s else []
    for e in extra_s:
        if e.startswith('--'): continue
        L.append(le(eval(e,{'x':x,'y':y,'z':z,'t':t,'S':S}),0))
    return L
checks2x.HOOK['extra']=extra
checks.G.clear(); T=time.time()
res,rec,imp,never,blocks,stats,live=endgame(t)
sec9(t,imp,never,rec)
fails=[]
for n,ok,d in res:
    if not ok and n not in [q[0] for q in fails]: fails.append((n,str(d)[:200]))
print('t=',t,extra_s,'checks',len(res),'failed',len(fails),'%.0fs'%(time.time()-T),libx.STATS,flush=True)
for q in fails[:40]: print('   FAIL',q[0],'|',q[1])
