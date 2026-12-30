# Requests R (second reply), N (Lemma C4 query), D (forcing query C9) and O (third trace cut) are those of
# L. Lopez Sanz (direction) and OpenAI Codex, repository erdos-644-adaptive, sixth note; encoded here for our search.
# Only the choice of the questions is used: the Lean checker proves each cost and rebuilds each reply's traces.
from strat import *
import strat2
UU=XM   # (2/3)Q
C3=lambda st,extra='G': None
def cl5(st):
    for c in st.cl:
        if 'R' in c.mem and 'C' in c.mem: return c
def sub(c,mem):
    return Clique(mem,c.proj(mem))
def put(it,g,a):
    if g and not a.zero(): it.append((g,a))
def Wst(s,st,p):
    "Lopez Sanz second reply: BE, C-private, y-2f of BC, z+f-x of CE with G-trace first"
    c=st.cl[0]
    if 'G' not in c.mem or st.g.zero(): return None
    zA=grp(c,'CEG'); Z0=grp(c,'CE','G'); kap=f+st.z-st.x
    mu=st.y-2*f
    if not s.pos(mu): mu=X()
    it=[(grp(c,'BE'),st.x),(grp(c,'C','BE'),S-st.y-st.z),(grp(c,'BC'),mu),(zA,sz(c,zA)),(Z0,kap-sz(c,zA))]
    return 'R',c,it,True
def spike(s,st,p):
    c0=cl5(st)
    if c0 is None: return None
    c=sub(c0,('B','C','E','R')); x,y,z=st.x,st.y,st.z
    tX=x-y+z-f; tY=2*y-Q
    if not s.pos(tX): return None
    a=grp(c,'BC','R'); b=grp(c,'BCR'); q=y-tY
    it=[(grp(c,'CE'),z),(grp(c,'BE'),x-tX)]
    if s.pos(q-sz(c,a)): it+=[(a,sz(c,a)),(b,q-sz(c,a))]
    else: it+=[(a,q)]
    return 'D',c,it,True
def yard(s,st,p):
    c0=cl5(st)
    if c0 is None: return None
    c=sub(c0,('B','C','E','R')); x=st.x
    cr=grp(c,'CR'); n=sz(c,cr)
    if s.pos(x+n-T):
        if not s.pos(T-n): return None
        return 'N',c,[(cr,n),(grp(c,'BE'),T-n)],True
    Y=c.inter('BCR'); V=sz(c,grp(c,'ER','BC')); xi=f+st.z+V-x-Y
    it=[(cr,n),(grp(c,'BE'),x)]; rem=T-x-n
    b1=grp(c,'B','CER'); b2=[a for a in grp(c,'B','E') if a not in b1 and a not in cr]
    e=[a for a in grp(c,'E','B') if a not in cr]
    if not s.pos(xi): xi=X()
    elif not s.pos(rem-xi): xi=rem
    if xi.c or xi.k:
        if s.pos(sz(c,b1)-xi): it.append((b1,xi))
        else:
            r=xi-sz(c,b1); it.append((b1,sz(c,b1)))
            if not s.pos(sz(c,b2)-r): r=sz(c,b2)
            it.append((b2,r))
    q=rem-xi
    if not s.pos(sz(c,e)-q): q=sz(c,e)
    it.append((e,q))
    return 'N',c,it,True
def trace(name,mode):
    def fn(s,st,p):
        c0=cl5(st)
        if c0 is None: return None
        c=sub(c0,('B','C','E','R')); I=c.inter
        l,b,d=st.x,I('BR'),I('ER'); eps=3*S-2*T-l-b-d   # union 3S-sum = 2T+eps
        if not s.pos(eps): return None
        Y,Z=I('BCR'),I('CER'); Cs=UU-f-S*Fr(1,9350); j1=st.z-Z; j2=st.y-Y
        c2=2*Cs-b-eps
        if not s.pos(c2): return None
        if not s.pos(j2-c2): c2=j2
        t=Cs-c2
        if not s.pos(t): return None
        if not s.pos(b-t): t=b
        A=T-j1-c2-t
        v0=(d+eps-j1)/2
        if not s.pos(v0-Z): v0=Z
        w0=(l+eps-j1-c2)/2
        if not s.pos(w0): w0=X()
        r=A-v0-w0
        if not s.pos(r): return None
        if mode=='bal': v=v0+r/2
        elif mode=='v': v=v0+r
        else: v=v0
        if not s.pos(d-v): v=d
        w=A-v
        if not s.pos(l-w): w=l
        it=[]
        g1=grp(c,'BCR'); g2=grp(c,'BR','C')
        if s.pos(t-Y): it+=[(g1,Y),(g2,t-Y)]
        else: it+=[(g1,t)]
        it+=[(grp(c,'CER'),Z),(grp(c,'ER','C'),v-Z),(grp(c,'BE'),w),(grp(c,'CE','R'),j1),(grp(c,'BC','R'),c2)]
        return name,c,it,True
    return fn
NEW=dict(R=Wst,D=spike,N=yard,O=trace('O','bal'),O1=trace('L','v'),O2=trace('Y','w'))
def safe(fn):
    "clamp every amount to [0,size]; shrink the last items if the cost exceeds T"
    def g(s,st,p):
        r=fn(s,st,p)
        if r is None: return None
        name,c,it=r[:3]; out=[]; cost=X()
        for ats,am in it:
            ats=[a for a in ats if a in c.atoms]
            if not ats: continue
            z=sz(c,ats)
            if not (z-am).zero():
                if not s.pos(am): continue
                if not s.pos(z-am): am=z
            if am.zero(): continue
            if not s.pos(T-cost-am):
                rem=T-cost
                if s.pos(rem) and not rem.zero(): out.append((ats,rem)); cost=T
                break
            out.append((ats,am)); cost=cost+am
        o=It(out)
        if isinstance(it,It): o.ltx=it.ltx; o.lty=it.lty
        return (name,c,o)+tuple(r[3:])
    return g
NEW={k:safe(v) for k,v in NEW.items()}

