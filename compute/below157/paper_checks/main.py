import sys,time
from end import *
t=float(sys.argv[1]); T=time.time()
res,rec,imp,never,blocks,stats,live=endgame(t)
sec9(t,imp,never,rec)
print('t=',t,'checks',len(res),'failed',sum(not ok for _,ok,_ in res),stats,'sec',round(time.time()-T,1))
for n,ok,d in res:
    if not ok or n.startswith(('Cor10','X+Y','Lemma11','S5','S9 x0=x (2')): print('OK ' if ok else 'FAIL',n,d)
