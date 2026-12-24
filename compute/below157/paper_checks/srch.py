import itertools, numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
atoms=[('XG','BEG',46),('XF','BEF',22),('X0','BE',6),('Y','BC',69),('ZG','CEG',2),('ZF','CEF',4),('Z0','CE',40),
 ('DF','BF',24),('D0','B',20),('UGF','CGF',70),('UG','CG',2),('VGF','EGF',67)]
for a in 'BCEGF':
    tot=sum(s for n,i,s in atoms if a in i); assert tot<=187,(a,tot)
    if tot<187: atoms.append(('out'+a,a,187-tot))
def solve(anch):
    nb=7-len(anch)
    ats={}
    for n,i,s in atoms:
        k=frozenset(i)&frozenset(anch)
        if k: ats[k]=ats.get(k,0)+s
    if frozenset(anch) in ats: return None
    keys=list(ats); masks=[m for r in range(1,nb+1) for m in itertools.combinations(range(nb),r)]
    A_,M=len(keys),len(masks); n=2*A_*M+1
    z=lambda a,m:a*M+m; am=lambda a,m:A_*M+a*M+m
    rows=[];lo=[];hi=[]
    def add(d,l,h):
        r=np.zeros(n)
        for k,v in d.items(): r[k]+=v
        rows.append(r);lo.append(l);hi.append(h)
    need=[k for k in keys if any(k|k2>=frozenset(anch) for k2 in keys)]
    for a,k in enumerate(keys):
        if k not in need: continue
        add({am(a,m):1 for m in range(M)},ats[k],ats[k])
        for m in range(M): add({am(a,m):1,z(a,m):-ats[k]},-np.inf,0)
    for a,b in itertools.combinations(range(A_),2):
        if keys[a]|keys[b]>=frozenset(anch):
            for m1 in range(M):
                for m2 in range(M):
                    if not set(masks[m1])&set(masks[m2]): add({z(a,m1):1,z(b,m2):1},-np.inf,1)
    for bl in range(nb):
        d={am(a,m):1 for a in range(A_) for m in range(M) if bl in masks[m]}; d[n-1]=-1; add(d,-np.inf,0)
    obj=np.zeros(n);obj[-1]=1
    integ=np.r_[np.ones(A_*M),np.zeros(A_*M+1)]
    res=milp(obj,constraints=LinearConstraint(np.array(rows),lo,hi),integrality=integ,
             bounds=Bounds(0,np.r_[np.ones(A_*M),np.full(A_*M+1,2000)]),options={'time_limit':40})
    lb=getattr(res,'mip_dual_bound',None)
    return (None if res.x is None else round(res.fun,3), lb, res.status)
for s in (3,4,5):
    for anch in itertools.combinations('BCEGF',s):
        r=solve(''.join(anch))
        if r: print(''.join(anch),'blocks',7-s,'best load',r[0],'lower bound',None if r[1] is None else round(r[1],2),'status',r[2])
