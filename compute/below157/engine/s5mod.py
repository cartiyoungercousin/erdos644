import sys,os,time,random,pickle; from strat import *; from eng2 import *; import strat2
# usage: cand3.py t0 box(6) ntrials seed
names='G,F,I,Wif,Wgik,Wig,H1,H2,Ag,Ai'.split(',')
ALL=dict(G=G,F=F,I=I,Wif=Wif,Wgi=Wgi,Wig=Wig,H1=H1,H2=H2,H3=H3); ALL.update(strat2.EXTRA)
box=[73.4,74.6,68.6,69.6,45,47]
t0=156.9
def setup2(s,st):
    setup(s,st); lp=s.lp
    for e,lo,hi in ((st.x,box[0],box[1]),(st.y,box[2],box[3]),(st.z,box[4],box[5])):
        lp.ge0(e-lo); lp.ge0(hi-e)
class S5(Solver3):
    find3=False
    def search_cover3(s,st,p):
        t=p[0]; got=0
        for (sz,sub,ci,mk,ex) in sorted(st.tests,key=lambda q:-q[0]):
            if mk is None: continue
            nd=mk[2]
            if not nd or sz==7:
                if nd: continue
                raise Dead
            d=ex.d(); v={ty:d[ty].ev(p) for ty in d}
            key=(sz,tuple(nd),tuple(round(v.get(ty,0),3) for ty in sorted(nd)))
            if key in s.hist: load,m=s.hist[key]
            else:
                load,m=find_cover(sz,v,nd,s.tl,t+ETA/2); s.hist[key]=(load,m)
            if load is not None and load<t+ETA-2e-6:
                n=s.lib.add(sz,m); got+=n
                if n: return got
        return got
    def rec(s,st,depth):
        lp=s.lp; s.nodes+=1; s.depthmax=max(depth,s.depthmax)
        u=lp.closed()
        if u is not None: s.leaves+=1; return u,('leaf',)
        if time.time()-s.start>s.maxsec: s.surv=('time',st,lp.pt()); raise Survivor
        p=lp.pt(); viol=s.violated(st,p)
        if not viol and s.find3:
            try: got=s.search_cover3(st,p)
            except Dead: s.leaves+=1; return (1<<lp.nr)-1,('leaf',)
            if got:
                s.amat={}; s.allow={}; s.mk_tests(st); viol=s.violated(st,p)
        if viol: return s.branch(st,viol,depth)
        if st.nint<len(s.intros): return s.intro(st,p,depth)
        s.surv=('point',st,p); raise Survivor
