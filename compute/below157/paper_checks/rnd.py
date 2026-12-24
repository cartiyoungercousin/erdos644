import math, random, time
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from checks2 import *
import checks
run2(157.0)
calls=checks.G['calls']
rng=random.Random(1)
def sample(atoms,hyps,k):
    scale=k/187
    cons=hyps+[ge(s,0) for (_,_,s,_) in atoms]
    names=sorted({n for e,_ in cons for n in e.c}|{n for a in atoms for n in a[2].c})
    n=len(names); na=len(atoms)
    A=[];lo=[];hi=[]
    for e,strict in cons:
        row=np.zeros(n+na)
        for nm,v in e.c.items(): row[names.index(nm)]=v
        A.append(row); lo.append(-np.inf); hi.append(-e.k*scale-(1e-4 if strict else 0)+1e-9)
    for q,(_,_,s,_) in enumerate(atoms):   # atom size integer
        row=np.zeros(n+na)
        for nm,v in s.c.items(): row[names.index(nm)]=v
        row[n+q]=-1; A.append(row); lo.append(-s.k*scale-1e-7); hi.append(-s.k*scale+1e-7)
    obj=np.array([rng.choice([-3,-1,0,1,3])+rng.random()*.1 for _ in range(n)]+[0]*na)
    integ=np.ones(n+na)
    res=milp(obj,constraints=LinearConstraint(np.array(A),lo,hi),integrality=integ,
             bounds=Bounds([-10*k-5]*(n+na),[10*k+5]*(n+na)),options={'time_limit':1.0})
    if res.x is None: return None
    return [int(round(v)) for v in res.x[n:]]
def fits(atoms,nb,sizes):
    opts=[parse(o) for (_,_,_,o) in atoms]
    cols=[(q,o) for q,os_ in enumerate(opts) for o in os_]
    n=len(cols)+1
    A=[];lo=[];hi=[]
    for q in range(len(atoms)):
        row=np.zeros(n)
        for c,(q2,o) in enumerate(cols):
            if q2==q: row[c]=1
        A.append(row); lo.append(sizes[q]); hi.append(sizes[q])
    for b in range(nb):
        row=np.zeros(n)
        for c,(q2,o) in enumerate(cols):
            if b in o: row[c]=1
        row[-1]=-1; A.append(row); lo.append(-np.inf); hi.append(0)
    obj=np.zeros(n); obj[-1]=1
    res=milp(obj,constraints=LinearConstraint(np.array(A),lo,hi),integrality=np.ones(n),bounds=Bounds(0,np.inf),options={'time_limit':5.0})
    assert res.x is not None
    return int(round(res.x[-1]))
tot=0; bad=[]; worst={}; T=time.time(); seen=set(); 
ks=[1,2,3,5,7,11,13,19,31,47,61,83,101,150,187,188,200,374,561,1001,1871]
for name,atoms,nb,hyps in calls:
    nm=name
    atoms=[a for a in atoms]
    got=0
    for trial in range(60):
        if time.time()-T>420: break
        k=rng.choice(ks) if trial%2 else rng.randint(1,800)
        # empty-option atoms need no block
        sz=sample(atoms,hyps,k)
        if sz is None: continue
        got+=1; tot+=1
        keep=[a for a in atoms if a[3]!='']; ksz=[s for a,s in zip(atoms,sz) if a[3]!='']
        load=fits(keep,nb,ksz)
        cap=math.ceil(157*k/187-1e-9)+1
        if load>cap: bad.append((name,k,load,cap,dict((a[0],s) for a,s in zip(atoms,sz))))
        worst[nm]=max(worst.get(nm,-10**9),load-cap)
    if got==0: seen.add(name)
print('block calls',len(calls),'integer samples',tot,'violations',len(bad),'sec',round(time.time()-T))
for b in bad[:8]: print(b)
print('no sample for',sorted(seen))
import collections
print('distribution of max(load-cap) per call',collections.Counter(worst.values()))
