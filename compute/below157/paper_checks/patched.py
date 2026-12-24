import sys,time
from endp import *
import checks2p
# usage: patched.py t [box2 as 6 numbers: xlo xhi ylo yhi zlo zhi]  -- adds X7 to chosen; with box2, runs the 6 outside cases
t=float(sys.argv[1]); box=[float(a) for a in sys.argv[2:8]] if len(sys.argv)>7 else None
f=S-t; P=3*t-2*S; Lc=P-f; T5=t-5*f
cases=[None] if box is None else list(range(6))
allok=True
for cs in cases:
    def extra(t_,x,y,z,cs=cs):
        L=[le(x,Lc+T5)]
        if cs is None: return L
        var=[x,x,y,y,z,z][cs]; b=box[cs]
        return L+[le(var,b) if cs%2==0 else ge(var,b)]
    checks2p.HOOK['extra']=extra
    checks.G.clear(); T=time.time()
    res,rec,imp,never,blocks,stats,live=endgame(t)
    sec9(t,imp,never,rec)
    fails=[]
    for n,ok,d in res:
        if not ok and n not in [q[0] for q in fails]: fails.append((n,d[:150]))
    allok&= not fails
    print('t=',t,'case',cs,'checks',len(res),'failed',len(fails),{k:(round(v,3) if isinstance(v,float) else v) for k,v in stats.items()},'%.0fs'%(time.time()-T),flush=True)
    for q in fails[:20]: print('   FAIL',q[0],'|',q[1])
print('ALL PASS' if allok else 'SOME FAIL')
