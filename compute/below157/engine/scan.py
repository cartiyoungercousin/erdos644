import sys, itertools, numpy as np
sys.path.insert(0,'.')
from eng import find_cover, need
def parse(line):
    mem=line.split('|')[0].split(); at={}
    for tok in line.split('|')[1].split():
        k,v=tok.split(':'); at[frozenset(k)]=float(v)
    return mem,at
def scan(mem,at,t,tl=20,smin=3,smax=6,only=None,verbose=True):
    res=[]
    for s in range(smin,smax+1):
        for sub in itertools.combinations(sorted(mem),s):
            if only and not set(only)<=set(sub): continue
            fs=frozenset(sub)
            if any(fs<=a for a in at if at[a]>1e-9): continue
            v={}
            for a,x in at.items():
                k=a&fs
                if k and x>1e-9:
                    ty=sum(1<<i for i,m in enumerate(sub) if m in k); v[ty]=v.get(ty,0)+x
            types=need(list(v),(1<<s)-1)
            if s==7: continue
            if not types: res.append((0,sub,None)); continue
            load,m=find_cover(s,v,types,tl,ub=400)
            res.append((load if load is not None else 1e9,sub,m))
            if verbose and load is not None and load<t: print('  COVER',sub,'%.4f'%load,flush=True)
    res.sort(key=lambda r:r[0])
    return res
if __name__=='__main__':
    t=float(sys.argv[1]); fn=sys.argv[2]
    lines=[l for l in open(fn) if '|' in l]
    for l in lines:
        mem,at=parse(l)
        r=scan(mem,at,t,smax=min(6,len(mem)))
        print(' '.join(mem),'best',[('%.3f'%a,''.join(b)) for a,b,_ in r[:6]],flush=True)
