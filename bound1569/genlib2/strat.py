# Some of the requests and covering patterns used here are those of F. Moreno Ruiz's 157k/187 proof or variants
# of them; the others were found by this project's own search.
from eng import *
B_,C_,E_=[frozenset(q) for q in 'BCE']
BE,BC,CE=[frozenset(q) for q in ('BE','BC','CE')]
def setup(s,st):
    lp=s.lp; x,y,z=lp.col(),lp.col(),lp.col(); st.x,st.y,st.z=x,y,z
    for e in (y-Q/2,x-y,H0-2*x-y,x+y-P-z,2*S-x*0-S-x-y if False else S-x-y): lp.ge0(e)
    st.cl=[Clique('BCE',{BE:x,BC:y,CE:z,B_:S-x-y,C_:S-y-z,E_:S-x-z})]
def grp(cl,inc,exc=''):
    return [a for a in cl.atoms if set(inc)<=a and not (a&set(exc))]
def sz(cl,g): return Sum(cl.atoms[a] for a in g)
def G(s,st,p):
    c=st.cl[0]; g=f+st.z-st.x; it=It([(grp(c,'BC'),st.y),(grp(c,'B','CE'),S-st.x-st.y)]); it.ltx=[('B','G')]
    if s.pos(g): it.append((grp(c,'CE'),st.z-g)); st.g=g
    else: it+=[(grp(c,'CE'),st.z),(grp(c,'C','BE'),-g)]; st.g=X()
    return 'G',c,it
def F(s,st,p):
    c=st.cl[0]; h=c.inter('BEG'); d0=S-st.x-st.y; zg=c.inter('CEG')
    if s.pos(h-d0): ell=h-d0; ex=X()
    else: ell=X(); ex=d0-h
    if st.g.zero(): return None
    it=It([(grp(c,'BC'),st.y),(grp(c,'BEG'),h),(grp(c,'BE','G'),ex),(grp(c,'CEG'),zg),(grp(c,'CE','G'),st.z-st.g-ell-zg)]); it.ltx=[('B','F')]; return 'F',c,it
def I(s,st,p):
    c=st.cl[0]; g2=f+st.z-st.y; zgf=grp(c,'CEG')+grp(c,'CEF','G'); a=sz(c,zgf)
    it=It([(grp(c,'BE'),st.x),(grp(c,'B','CE'),S-st.x-st.y),(zgf,a),(grp(c,'CE','GF'),st.z-g2-a)]); it.lty=[('B','I')]; return 'I',c,it
def ext(c,A): return [a for a in c.atoms if A in a and not a&set('BCE')]
def Wq(name,O,A,lamf=None):
    """O=G: anchors B,E side (misses BE,C-private); O=I: swapped. A = pivot member (misses the same double)."""
    def fn(s,st,p):
        c=st.cl[0]
        if A not in c.mem or O not in c.mem: return None
        Dx,U_=('BE','C') if O=='G' else ('BC','E')
        X_=grp(c,Dx); U=grp(c,U_,'BE' if O=='G' else 'BC')
        zA=grp(c,'CE'+O)+grp(c,'CE'+A,O); Z0=[a for a in grp(c,'CE') if a not in zA]
        ex=ext(c,A); room=T-sz(c,X_)-sz(c,U)-sz(c,zA)
        g=f+st.z-(st.x if O=='G' else st.y)
        x,y=(st.x,st.y) if O=='G' else (st.y,st.x)
        it=[(X_,sz(c,X_)),(U,sz(c,U)),(zA,sz(c,zA))]
        if not s.pos(room): return None
        lam=lamf(s,st,c,O) if lamf else T-5*f-g
        if not s.pos(lam): lam=X()
        if not s.pos(room-lam): lam=room
        e=sz(c,ex)
        if not s.pos(e-lam): lam=e
        it.append((ex,lam)); r2=room-lam
        if s.pos(sz(c,Z0)-r2): it.append((Z0,r2))
        else: it.append((Z0,sz(c,Z0)))
        return name,c,it,True
    return fn
def Hq(name,Wn,O):
    def fn(s,st,p):
        if Wn not in st.names: return None
        c0=[c for c in st.cl if Wn in c.mem][0]; E1='E' if O=='G' else 'C'
        c=Clique(('B',E1,Wn),c0.proj(('B',E1,Wn)))
        x0=c.inter(('B',E1)); d=c.inter((E1,Wn)); b=c.inter(('B',Wn)); K=Sum(c.atoms.values()); ep=K-2*T
        if not s.pos(ep): return None
        qB=c.atoms[frozenset('B')]; qE=c.atoms[frozenset(E1)]
        m1=2*f+2*ep; m2=f+(x0+ep)/2
        m=m1 if s.pos(m1-m2) else m2
        us=K-T-m-qB-qE; vs=(m+qB-qE)/2; vp=(m-qB+qE)/2
        for e in (us,x0-us,vs,vp,d-vs,b-vp,qB,qE):
            if not s.pos(e): return None
        W1=frozenset([Wn])
        it=[([W1],c.atoms[W1]),([frozenset(('B',E1))],x0-us),([frozenset((E1,Wn))],d-vs),([frozenset(('B',Wn))],b-vp)]
        return name,c,it,True
    return fn
Wgi=Wq('W','G','I'); Wig=Wq('V','I','G'); Wif=Wq('K','I','F')
H1=Hq('H','W','G'); H2=Hq('J','V','I'); H3=Hq('M','K','I')
