import sys
from end import *
for t in [float(a) for a in sys.argv[1:]]:
    checks.G.clear()
    res,rec,imp,never,blocks,stats,live=endgame(t)
    sec9(t,imp,never,rec)
    fails=[]
    for n,ok,d in res:
        if not ok and n not in [f[0] for f in fails]: fails.append((n,d[:110]))
    print('t=',t,'failed names:',len(fails), {k:(round(v,3) if isinstance(v,float) else v) for k,v in stats.items()})
    for f in fails[:25]: print('   ',f[0],'|',f[1])
