# Some of the requests and covering patterns used here are those of F. Moreno Ruiz's 157k/187 proof or variants
# of them; the others were found by this project's own search.
from strat import *
def Aq(name,O):
    """orientation query (paper, Lemma 'orient'): if l+z+|BG|<=5f, avoid BC,CE,BG (O=G) or BE,CE,BI (O=I),
    completed to size t inside B minus the third anchor"""
    def fn(s,st,p):
        c=st.cl[0]
        if O not in c.mem: return None
        Dl,E2=('BC','C') if O=='G' else ('BE','E')
        l=st.y if O=='G' else st.x
        h=c.inter(('B',O))
        if not s.pos(5*f-l-st.z-h): return None
        g1=grp(c,Dl); g2=grp(c,'CE'); g3=[a for a in grp(c,'B'+O) if a not in g1 and a not in g2]
        rest=[a for a in grp(c,'B',E2) if O not in a]
        need_=T-sz(c,g1)-sz(c,g2)-sz(c,g3)
        if not s.pos(need_): return None
        if not s.pos(sz(c,rest)-need_): need_=sz(c,rest)
        it=[(g1,sz(c,g1)),(g2,sz(c,g2)),(g3,sz(c,g3)),(rest,need_)]
        return name,c,it
    return fn
def lamG(s,st,c,O):
    g=f+st.z-st.x; lam=T-5*f-g
    k0=st.x-2*st.y+L
    if s.pos(k0): lam=lam-k0
    return lam
EXTRA=dict(Ag=Aq('A','G'),Ai=Aq('Z','I'),Wgik=Wq('W','G','I',lamG))
