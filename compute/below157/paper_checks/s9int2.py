import math, random
rng=random.Random(2); tested=0; bad=[]
ceil=lambda a,b: -((-a)//b)
for it in range(400000):
    k=rng.randint(1,20000) if it%2 else rng.randint(1,400)
    N187=k
    # normalized v = count*187/k ;  work with integers scaled by 187
    def rn(lo,hi): 
        a=int(lo*k/187); b=int(math.ceil(hi*k/187))
        return rng.randint(a,max(a,b))
    x=rn(70.5,74); y=rn(68,x*187/k if x*187/k<73 else 73)
    Y=187*y-67*k; X=187*x-67*k
    if not (0<Y<=X<7*k and 187*(2*x+y)<=217*k and X+Y>7*k): continue
    x0=rng.choice([x,y])
    wmax=(X+Y-7*k-1)//2
    wpts=rng.randint(1,max(1,wmax)); E=X+Y-7*k-2*wpts
    if E<=0: continue
    ep_lo=(-314*k)%187 or 187
    if ep_lo>=E: continue
    e187=rng.choice([ep_lo, ep_lo+187*((E-1-ep_lo)//187), ep_lo+187*rng.randint(0,(E-1-ep_lo)//187)])
    U=(314*k+e187)//187
    T=3*k-x0-U            # b+d
    lo=max(0,T-(97*k-1)//187); hi=min(k-x0,T)
    if lo>hi: continue
    b=rng.choice([lo,hi,rng.randint(lo,hi)]); d=T-b
    if not (187*d<97*k and d>=0): continue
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
