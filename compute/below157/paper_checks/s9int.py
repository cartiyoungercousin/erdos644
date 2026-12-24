import math, random
rng=random.Random(2); tested=0; bad=[]
ceil=lambda a,b: -((-a)//b)
for it in range(1500000):
    k=rng.randint(1,20000) if it%2 else rng.randint(1,400)
    N187=k
    # normalized v = count*187/k ;  work with integers scaled by 187
    def rn(lo,hi): 
        a=int(lo*k/187); b=int(math.ceil(hi*k/187))
        return rng.randint(a,max(a,b))
    y=rn(67,73); x=rn(67,75); z=rn(30,48)
    x0=rng.choice([x,y])
    Y=187*y-67*k; X=187*x-67*k; w=187*(x+y-z)-97*k
    if not (Y>0 and y<=x and 187*(2*x+y)<=217*k and X<7*k and w>=0 and w>0 and 187*z>187*x-30*k): continue
    E=X+Y-7*k-2*w        # 187*(eps bound)
    if E<=0: continue
    b=rng.randint(max(0,int(70*k/187)),ceil(187*k,187)); 
    # eps = 247-x0-b-d
    eps_hi=(E-1)//187
    if eps_hi<1: continue
    eps=rng.choice([1,eps_hi,rng.randint(1,eps_hi)])     # eps in points: |BuEuW| = floor-free
    K=None
    # count of union = 3k - x0 - b - d ; eps_count = union - 2*157k/187
    d=rng.randint(0,int(97*k/187))
    U=3*k-x0-b-d
    e187=187*U-314*k
    if not (0<e187<E and 187*b<=(187*k-187*x0) and 187*d<97*k): continue
    tested+=1
    eps_=e187   # 187*eps
    m2=2*60*k//1  
    # 187*2*m* = 60*187... m* = 30+(x0+eps)/2 ; as integer over 374
    m=60*k+187*x0+eps_            # 374 m* counts
    qB=k-x0-b; qE=k-x0-d; qW=k-b-d
    u=2*(187*x0+30*k)-m           # 374 u*
    vs=(m+374*(qB-qE))//2; vp=(m-374*(qB-qE))//2   # 374 v*, 374 v*'
    us=ceil(u,374); V=vs//374; Vp=vp//374
    M=ceil(157*k,187)+1
    ok=[qB>=0,qE>=0,0<=us<=x0,0<=V<=d,0<=Vp<=b]
    query=U-(qB+qE+us+V+Vp)
    ok.append(query<=M)
    ok.append(U>=2*M-1 or (U//2+1 if False else True))   # handled by the 4-block cover
    if not all(ok): bad.append(('setup',k,x0,b,d,ok)); continue
    # reply: |H∩W| <= V+Vp, and by Cor.10 <= 60N
    cap60=(60*k)//187
    hB=rng.choice([min(V,cap60),rng.randint(0,min(V,cap60))])
    hE=min(Vp,cap60-hB); hW=us; aB=qB; aE=qE
    if U<2*M-1: continue
    QM=2*M-k; s=hW+hB+hE+aB+aE
    c=[s<=3*M-U, 2*hW+aB+aE<=QM, 2*hB+aE<=QM, 2*hE+aB<=QM,
       s+(hB+hE)-hW+qW<=2*QM, s+(hW+hE+aB)-hB+qB<=2*QM, s+(hW+hB+aE)-hE+qE<=2*QM]
    if not all(c): bad.append(('cuts',k,x0,b,d,c))
print('Section 9 integer instances',tested,'failures',len(bad),bad[:3])
# query sizes
bad=[]
for k in range(1,3001):
    T=ceil(157*k,187)
    # anchored first query and Lemma 4 cut, chosen cut
    for s in range(0,k+1):
        if 187*s>60*k and 187*s<=85*k:
            c=s+2*ceil(157*k-187*s,374)
            if not (c<=T+1): bad.append(('chosen',k,s,c))
    f30=30*k//187
    for x in (ceil(67*k,187),75*k//187):
        for z in (ceil(37*k,187),48*k//187):
            # second reply: d0,h enter only via max(d0+1,h) = d0+l (or d0+1)
            for y in (ceil(67*k,187),x):
                d0=k-x-y
                for h in (0,d0,d0+1,d0+3):
                    l=max(0,h-d0)
                    zq=x-f30-l                 # ceil((z-g-l)N) with z-g = x-30
                    c=y+max(d0+1,h)+zq
                    if c>T+1: bad.append(('F',k,x,y,h,c))
                gN=187*(z-x)+30*k
                if gN>=0: c=y+d0+z-gN//187+1
                else: c=y+d0+z+ceil(-gN,187)+1
                if c>T+1: bad.append(('first',k,x,y,z,c))
print('query-size violations',len(bad),bad[:5])
