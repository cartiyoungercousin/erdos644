import sys,os,time,random,pickle; from strat import *; from eng2 import *; import strat2
# usage: cand3.py t0 box(6) ntrials seed
PIN=float(os.environ.get('PIN','1e-5')); t0=float(sys.argv[1]); box=[float(a) for a in sys.argv[2:8]]; ntr=int(sys.argv[8]); seed=int(sys.argv[9]); tmax=float(sys.argv[10]) if len(sys.argv)>10 else 15
names='G,F,I,Wif,Wgik,Wig,H1,H2,Ag,Ai'.split(',')
lib=Lib(os.environ.get("LIB","lib.json")); ALL=dict(G=G,F=F,I=I,Wif=Wif,Wgi=Wgi,Wig=Wig,H1=H1,H2=H2,H3=H3); ALL.update(strat2.EXTRA)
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
if __name__=='__main__':
    s=S5(t0,lib,setup2,[ALL[n] for n in names],maxsec=300,verbose=False)
    r=s.run()
    if r: print('closed in box'); sys.exit()
    kind,st,p=s.surv; print(kind,'t=%.4f'%p[0],flush=True); show(st,p)
    if kind!='point': sys.exit()
    lp=s.lp; nr,nc=lp.nr,lp.nc
    pickle.dump((st.x.ev(p),st.y.ev(p),st.z.ev(p)),open('surv_xyz.pkl','wb'))
    for c in range(lp.nc): lp.h.changeColBounds(c,p[c]-PIN,p[c]+PIN)
    main=max(st.cl,key=lambda c:len(c.mem)); mem=main.mem; print(mem)
    atoms=[a for a in main.atoms if main.atoms[a].ev(p)>1e-6]
    rng=random.Random(seed); kills=[]
    s.find3=True
    print('root closed?',lp.closed() is not None,flush=True)
    for trial in range(ntr):
        rng.shuffle(atoms); order=[(tuple(a),tuple(set(mem)-a)) for a in atoms]
        s.intros=[gen_query('Q',mem,order)]; st.nint=0; s.leaves=0; s.nodes=0; s.start=time.time(); s.maxsec=tmax; s.surv=None
        try: ok=bool(s.rec(st,0))
        except Survivor: ok=False
        except Exception as e: ok=None; print('exc',repr(e)[:100])
        lp.trunc(nr,nc)
        if ok:
            cost=0; av=[]
            for a in atoms:
                v=main.atoms[a].ev(p)
                if cost+v<=p[0]: av.append(''.join(sorted(a))); cost+=v
                else: av.append(''.join(sorted(a))+'(part)'); break
            print('KILL',trial,av,flush=True); kills.append([ (tuple(a),tuple(set(mem)-a)) for a in atoms])
        elif s.surv and s.surv[0]=='time': print('timeout',trial,flush=True)
    print('kills',len(kills),'of',ntr)
    pickle.dump(kills,open('kills_%d.pkl'%seed,'wb'))
