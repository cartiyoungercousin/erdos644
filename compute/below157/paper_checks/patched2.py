import sys,time
from endp import *
import checks2p
# usage: patched2.py t 'expr1<=0' ...  : adds X7 and each listed constraint (expr <= 0 as python in x,y,z,t) to chosen
t=float(sys.argv[1]); extra_s=sys.argv[2:]
f=S-t; P=3*t-2*S; Lc=P-f; T5=t-5*f
def extra(t_,x,y,z):
    L=[le(x,Lc+T5)]
    for e in extra_s: L.append(le(eval(e,{'x':x,'y':y,'z':z,'t':t,'S':S}),0))
    return L
checks2p.HOOK['extra']=extra
checks.G.clear(); T=time.time()
res,rec,imp,never,blocks,stats,live=endgame(t)
sec9(t,imp,never,rec)
fails=[]
for n,ok,d in res:
    if not ok and n not in [q[0] for q in fails]: fails.append((n,d[:150]))
fails=[q for q in fails if not q[0].startswith('Cor7 strict') and '63.5<m*<68' not in q[0]]
print('t=',t,extra_s,'checks',len(res),'failed(other than Cor7 strict, m*<68)',len(fails),{k:(round(v,3) if isinstance(v,float) else v) for k,v in stats.items()},'%.0fs'%(time.time()-T),flush=True)
for q in fails[:20]: print('   FAIL',q[0],'|',q[1])
print('ALL PASS' if not fails else 'SOME FAIL')
