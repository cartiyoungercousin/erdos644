import random
from checks2 import *
import checks
checks.G.clear(); run2(157.0)
calls=checks.G['calls']; rng=random.Random(0)
tot=caught=0
for name,atoms,nb,hyps in calls:
    for t_ in range(6):
        idx=[k for k,a in enumerate(atoms) if a[3]]
        k=rng.choice(idx); n,inc,s,o=atoms[k]
        new=''.join(sorted(rng.sample([str(b+1) for b in range(nb)],rng.randint(1,max(1,nb-1)))))
        if new==o: continue
        m=list(atoms); m[k]=(n,inc,s,new)
        anchors=set(''.join(a[1] for a in atoms))
        # anchors of this case = letters used by the required pairs
        anch={'L2 ':'ABC','row':'ABCD','cla':'ABCD','L3 ':'ABCD','L4A':'ABCD','L4B':'ABCD','L5 ':'ABCD','L8 ':'ABCD'}.get(name[:3])
        if name.startswith('L6 cover1'): anch='BCEGF'
        elif name.startswith('L6'): anch='BCEF'
        elif name.startswith('charge'): anch='BCEGW'
        elif name.startswith('pivot'): anch='BEAW'
        tot+=1
        bad=coverage(m,anch)
        w,_=capacity(m,nb,hyps,157.0)
        if bad or (w is not None and w>1e-7): caught+=1
print('random single-mask mutations',tot,'rejected',caught)
