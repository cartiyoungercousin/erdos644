import itertools, math
def construct(k,p,h,a,M):
    q=[k-(sum(p)-p[i]) for i in range(3)]      # private A_i
    K=sum(p)+sum(q); s=sum(h)+sum(a)
    lam=K-2*M
    b=[p[i]-2*h[i]-sum(a[j] for j in range(3) if j!=i) for i in range(3)]
    # r[i][j] : parameter r_ij from private i to colour j
    for split in itertools.product(*[range(q[i]+1) for i in range(3)]):
        r=[[0]*3 for _ in range(3)]
        for i in range(3):
            j,l=[c for c in range(3) if c!=i]; r[i][j]=split[i]; r[i][l]=q[i]-split[i]
        B=[b[i]+sum(r[j][i] for j in range(3) if j!=i) for i in range(3)]
        if min(B)>=lam: break
    else: return 'no demand solution'
    pts=[]  # (incidence, inH, colour)
    inc=[{(i+1)%3,(i+2)%3} for i in range(3)]
    for i in range(3):
        pts+=[[inc[i],True,i] for _ in range(h[i])]+[[inc[i],False,i] for _ in range(p[i]-h[i])]
    for i in range(3):
        j,l=[c for c in range(3) if c!=i]; rij=r[i][j]; ril=r[i][l]
        if rij>=a[i]:
            outj=rij-a[i]; inj=0
        else: outj=0; inj=a[i]-rij
        inl=a[i]-inj; outl=(q[i]-a[i])-outj
        if min(outj,inj,inl,outl)<0: return 'bad private realisation'
        pts+=[[{i},False,j]]*outj+[[{i},True,j]]*inj+[[{i},True,l]]*inl+[[{i},False,l]]*outl
    pts=[list(x) for x in pts]
    bal=[sum((-1 if x[1] else 1) for x in pts if x[2]==c) for c in range(3)]
    if bal!=B: return 'balance mismatch %s %s'%(bal,B)
    mark=[x[1] for x in pts]
    for c in range(3):
        need=(B[c]-lam)//2
        av=[n for n,x in enumerate(pts) if x[2]==c and not x[1]]
        if need>len(av): return 'not enough points to mark'
        for n in av[:need]: mark[n]=True
    blocks=[set() if not mark[n] else None for n in range(len(pts))]
    bl=[({x[2]} if not mark[n] else {0,1,2}-{x[2]}) for n,x in enumerate(pts)]
    for c in range(3):
        if sum(c in s_ for s_ in bl)>M: return 'overload %d>%d'%(sum(c in s_ for s_ in bl),M)
    for n1 in range(len(pts)):
        for n2 in range(n1+1,len(pts)):
            i1,h1=pts[n1][0],pts[n1][1]; i2,h2=pts[n2][0],pts[n2][1]
            if i1|i2=={0,1,2} and (h1 or h2) and not bl[n1]&bl[n2]: return 'uncovered'
    return None
tested=0; fails=[]
for k in range(1,10):
    for p in itertools.product(range(k+1),repeat=3):
        q=[k-(sum(p)-p[i]) for i in range(3)]
        if min(q)<0: continue
        K=sum(p)+sum(q)
        for h in itertools.product(*[range(p[i]+1) for i in range(3)]):
            for a in itertools.product(*[range(q[i]+1) for i in range(3)]):
                s=sum(h)+sum(a)
                if s+sum(0 for _ in h)>k+0 and False: pass
                if s>k: continue   # H has k points
                for M in range(1,(K+1)//2+1):
                    QM=2*M-k
                    if s>3*M-K: continue
                    if any(2*h[i]+sum(a)-a[i]>QM for i in range(3)): continue
                    w=[sum(h)-h[i]+a[i] for i in range(3)]
                    if any(s+w[i]-h[i]+q[i]>2*QM for i in range(3)): continue
                    tested+=1
                    e=construct(k,p,h,a,M)
                    if e: fails.append((k,p,h,a,M,e))
                    break   # smallest admissible M
print('Lemma 12 instances',tested,'failures',len(fails),fails[:3])
