import sys, itertools
sys.path.insert(0,'.')
from lib import *

G={}
def run(t, verbose=False):
    f=S-t; H0=2*S-t; Q=2*t-S; P=3*t-2*S; Lc=P-f; xmax=(4*t-2*S)/3
    res=[]   # (name, ok, detail)
    def rec(name,ok,det=''):
        res.append((name,bool(ok),det))
    def imp(name,hyps,concl,strict=False):
        """hyps => each concl (a,b): a<=b (strict: a<b)"""
        for a,b in concl:
            neg=gt(a,b) if not strict else ge(a,b)
            ok,mu,pt=infeasible(list(flat(hyps))+[neg])
            vac,_,_=infeasible(hyps)
            rec(name,ok and not vac, ('VACUOUS ' if vac else '')+('' if ok else 'counterpoint %s'%{k:round(v,3) for k,v in pt.items()}))
    def never(name,hyps):
        ok,mu,pt=infeasible(hyps); rec(name,ok,'' if ok else 'feasible %s'%{k:round(v,3) for k,v in pt.items()})
    def blocks(name,atoms,anchors,nb,hyps,complete=True):
        G.setdefault('calls',[]).append((name,atoms,nb,list(flat(hyps))))
        bad=coverage(atoms,anchors); 
        if bad: rec(name+' coverage',False,str(bad[:4])); 
        else: rec(name+' coverage',True)
        if complete:
            c=completeness(atoms,anchors if complete is True else complete); rec(name+' partition',c is None,str(c))
        w,p=capacity(atoms,nb,list(flat(hyps)),t)
        if w is None: rec(name+' capacity',False,'VACUOUS')
        else: rec(name+' capacity',w<=1e-7,'max(load-t)=%.4f'%w + ('' if w<=1e-7 else ' at %s'%{k:round(v,3) for k,v in p[1].items()}))
    # ---------------- Lemma 2 -----------------
    d=[V('d1'),V('d2'),V('d3')]; sig=d[0]+d[1]+d[2]
    R=[S-d[1]-d[2], S-d[0]-d[2], S-d[0]-d[1]]
    inc_d=['BC','AC','AB']; inc_r=['A','B','C']
    base=[ge(x,0) for x in d]+[ge(x,0) for x in R]
    at=[('D%d'%k,inc_d[k],d[k],['12/34','13/24','14/23'][k]) for k in range(3)]
    at+=[('R%d'%k,inc_r[k],R[k],['13/24','14/23','12/34'][k]) for k in range(3)]
    blocks('L2 sigma<561-2t',at,'ABC',4,base+[ge(sig,3*S-2*t)])
    for pat in itertools.product([0,1],repeat=3):
        h=base+[le(x,Q) for x in d]; tot=E({},0)
        for k in range(3):
            if pat[k]: h.append(ge(2*d[k],Q)); tot=tot+2*d[k]-Q
            else: h.append(le(2*d[k],Q))
        h.append(ge(sig-t,tot))
        at=[('D%d'%k,inc_d[k],d[k],'234/1%d'%(k+2)) for k in range(3)]+[('R%d'%k,inc_r[k],R[k],str(k+2)) for k in range(3)]
        if not infeasible(h)[0]: blocks('L2 (1) pattern%s'%(pat,),at,'ABC',4,h)
    # ---------------- four-anchor configuration ----------
    def four(p,q,r,h,a,b,d_,m):
        sz={'H':h,'Y':p-h,'X1':q,'Z1':r,'A1':a,'A0':S-q-r-a,'B1':b,'B0':S-p-r-b,'C1':d_,'C0':S-p-q-d_,'O':S-h-a-b-d_}
        inc={'H':'ACD','Y':'AC','X1':'AB','Z1':'BC','A1':'BD','A0':'B','B1':'CD','B0':'C','C1':'AD','C0':'A','O':'D'}
        return [(n,inc[n],sz[n],m.get(n,'')) for n in sz]
    rows={'I':dict(H='123',X1='1',Z1='2',A1='3',A0='1/2/3',B1='1',C1='2',Y='3'),
          'II':dict(H='12',X1='13',Z1='1',A1='2',A0='1/2',B1='1/3',C1='1',Y='2'),
          'III':dict(H='12',X1='13/23',Z1='1',A1='2',A0='1/2',B1='3',C1='1',Y='2')}
    p,q,r,h,a,b,dd=[V(n) for n in 'pqrhabd']
    def tests(row,p,q,r,h,a,b,d_):
        if row=='I': return [le(h+q+b,t),le(h+r+d_,t),le(p+a,t),le(S+p+2*h+b+d_,3*t)]
        if row=='II': return [le(q+r+h+d_,t),le(p+a,t),le(q,t),le(S+p+h+d_,2*t),le(2*q+r+h+d_+b,2*t),le(S+q+p+h+d_+b,3*t)]
        if row=='III': return [le(r+h+d_,t),le(p+a,t),le(q+b,t),le(S+p+h+d_,2*t)]
    G['four']=four; G['rows']=rows
    nonneg=[ge(v,0) for v in (p,q,r,h,a,b,dd)]
    for row in rows:
        blocks('row '+row+' (generic tests)',four(p,q,r,h,a,b,dd,rows[row]),'ABCD',3,
               nonneg+[le(h,p)]+tests(row,p,q,r,h,a,b,dd))
    sep=dict(Y='1',A1='1',X1='2',B1='2',Z1='3',C1='3')
    big=dict(Y='12/13',A1='1/23',X1='2',B1='2',Z1='3',C1='3')
    z0=E({},0)
    U,W=q+b, r+dd
    blocks('claim (3)',four(p,q,r,z0,a,b,dd,big),'ABCD',3,
           nonneg+[ge(p+a,t),lt(p,t),le(p+a+U,2*t),le(p+a+W,2*t),le(2*(p+a)+U+W+p,4*t)])
    # ---------------- Lemma 3 -----------------
    sig=p+q+r
    l3=[ge(r,0),ge(q,r),ge(p,q),le(p,xmax),le(q,Q/2),le(p+q,S),le(p+r,S),le(q+r,S)]
    for pat in itertools.product([0,1],repeat=3):
        h_=list(l3); tot=E({},0)
        for k,v in enumerate((p,q,r)):
            if pat[k]: h_.append(ge(2*v,Q)); tot=tot+2*v-Q
            else: h_.append(le(2*v,Q))
        never('L3 sigma<=max(t,2p+f) %s'%(pat,),h_+[lt(sig-t,tot),gt(sig,t),gt(sig,2*p+f)])
    sb=[le(sig,t),le(p,f)]
    d1=[ge(a,0),ge(b,0),ge(dd,0),le(a+b+dd,S),le(a,S-q-r),le(b,S-p-r),le(dd,S-p-q)]
    imp('L3 p<=f query fits',l3+[le(p,f),le(sig,2*p+f)],[(sig,t)])
    loads=[(p,a,'Y','A1'),(q,b,'X1','B1'),(r,dd,'Z1','C1')]
    # p<=f: any two loads < 2t, and (3) for a big one
    for i_,j_ in itertools.combinations(range(3),2):
        imp('L3 p<=f pair loads',l3+d1+[le(p,f),le(sig,t)],[(loads[i_][0]+loads[i_][1]+loads[j_][0]+loads[j_][1],2*t)],strict=True)
    for k in range(3):
        side,oth=loads[k][0],loads[k][1]
        others=[loads[m][0]+loads[m][1] for m in range(3) if m!=k]
        imp('L3 p<=f (3) second',l3+d1+[le(p,f),le(sig,t),ge(side+oth,t)],
            [(2*(side+oth)+others[0]+others[1]+side,4*t),(side+oth+others[0],2*t),(side+oth+others[1],2*t)])
    imp('L3 p>f query feasible: q+r<t',l3+[ge(p,f),le(sig,max(t,0)+10*S)],[(q+r,t)],strict=True)
    pf=l3+[ge(p,f),le(sig-t,0*p+10*S)]
    # query traces
    q1=l3+[ge(p,f),ge(sig,t),ge(h,0),le(h,p-(t-q-r)),ge(b,0),le(b,S-p-r),ge(dd,0),le(dd,S-p-q),le(sig,2*p+f)]
    q2=l3+[ge(p,f),le(sig,t),eq(h,0),ge(b,0),le(b,(S-p-r)-(t-sig)),ge(dd,0),le(dd,S-p-q)]
    for nm,qq in (('sig>=t',q1),('sig<=t',q2)):
        if not infeasible(qq)[0]:
            imp('L3 query bounds '+nm,qq,[(h+q+b,t),(h+r+dd,t)])
    imp('L3 sig<=max(t,..) used: h<=(sig-t)+',q1,[(h,sig-t)])
    D1=[ge(v,0) for v in (h,a,b,dd)]+[le(h,p),le(a,S-q-r),le(b,S-p-r),le(dd,S-p-q),le(h+a+b+dd,S),
        le(h+q+b,t),le(h+r+dd,t)]
    for nm,hs in (('sig>=t',[ge(sig,t),le(h,sig-t),le(sig,2*p+f)]),('sig<=t',[le(sig,t),eq(h,0)])):
        cfg=l3+[ge(p,f)]+hs+D1
        if infeasible(cfg)[0]: continue
        blocks('L3 p+a<=t h=0 separate '+nm,four(p,q,r,z0,a,b,dd,sep),'ABCD',3,cfg+[le(p+a,t),eq(h,0)])
        blocks('L3 p+a<=t row I '+nm,four(p,q,r,h,a,b,dd,rows['I']),'ABCD',3,cfg+[le(p+a,t)])
        ell=p+a-t
        main=dict(H='123',X1='1',Z1='2',B1='1',C1='2',Y='13/23',A1='12/3',A0='1/2/3')
        blocks('L3 main '+nm,four(p,q,r,h,a,b,dd,main),'ABCD',3,cfg+[ge(ell,0),le(h+q+b+ell,t),le(h+r+dd+ell,t)])
        alt=dict(H='123',X1='1',Z1='2',B1='1',C1='2',Y='23',A1='2/3',A0='1/2/3')
        if not infeasible(cfg+[ge(ell,0),ge(h+q+b+ell,t)])[0]:
            blocks('L3 alt '+nm,four(p,q,r,h,a,b,dd,alt),'ABCD',3,cfg+[ge(ell,0),ge(h+q+b+ell,t)])
        alt2=dict(H='123',Z1='1',X1='2',C1='1',B1='2',Y='13',A1='1/3',A0='1/2/3')
        if not infeasible(cfg+[ge(ell,0),ge(h+r+dd+ell,t)])[0]:
            blocks('L3 alt mirrored '+nm,four(p,q,r,h,a,b,dd,alt2),'ABCD',3,cfg+[ge(ell,0),ge(h+r+dd+ell,t)])
    # ---------------- Lemma 4 existence ----------
    x,y,z=V('x'),V('y'),V('z')
    ex=[ge(z,0),ge(y,z),ge(x,y),le(2*x+y,H0),ge(x,xmax)]
    imp('L4 y<143/3, x-y>f',ex+[gt(x,xmax)],[(y,H0-2*xmax),(f,x-y)],strict=True)
    M=H0-2*x
    A=ex+[ge(x,P+y)]
    if not infeasible(A)[0]:
        imp('L4A x+y+z<t',A,[(x+y+z,t)],strict=True)
        imp('L4A S-x<x, x<t',A,[(S-x,x),(x,t)],strict=True)
        dA=A+[ge(a,0),le(a,x+f),le(a,S-y-z),ge(b,0),le(b,M),le(b,S-x-z),ge(dd,0),le(dd,M),le(dd,S-x-y)]
        imp('L4A other products fit',dA,[(y+b,t),(z+dd,t)])
        imp('L4A query a<=x+f',A,[(S-y-z-(t-x-y-z),x+f)])
        blocks('L4A x+a<=t',four(x,y,z,z0,a,b,dd,sep),'ABCD',3,dA+[le(x+a,t)])
        blocks('L4A x+a>t (3)',four(x,y,z,z0,a,b,dd,big),'ABCD',3,dA+[ge(x+a,t)])
    B=ex+[le(x,P+y)]
    imp('L4B query: y+z+C0<t<=with A0',B,[(y+z+S-x-y,t),(t,374/187*S-x-y)])
    dB=B+[ge(h,0),le(h,x),ge(a,x),le(a,H0-x-y),ge(b,0),le(b,S-x-z),le(h+a+b,S),eq(dd,0)]
    bm=dict(H='123',X1='1',B1='1',Y='23',A1='2/3',A0='1/2/3',Z1='1/2/3')
    imp('L4B a<=H0-x-y',B,[(S-y-z-(t-(y+z+S-x-y)),H0-x-y)])
    for nm,extra in (('x<=P',[le(x,P)]),('x>=P',[ge(x,P),le(h+b,H0-2*x)])):
        if not infeasible(dB+extra)[0]:
            blocks('L4B '+nm,four(x,y,z,h,a,b,z0,bm),'ABCD',3,dB+extra)
    imp('L4B x>=P => S-x<x',B+[ge(x,P)],[(S-x,x)],strict=True)
    # ---------------- chosen triple --------------
    s_=V('s');u_,v_=V('u'),V('v')
    imp('chosen: cut traces < xmax',[ge(s_,(H0-P)/2),le(s_,xmax)],[((H0-s_)/2,xmax),(t,2*S-s_)],strict=True)
    never('chosen: both>s impossible',[gt(s_,(H0-P)/2),gt(u_,s_),gt(v_,s_),le(u_+v_,H0-s_),gt(u_+v_-P,s_)])
    imp('chosen: 2(H0-P)/2 >= Q/2',[],[((H0-P)/2,Q/2)])
    imp('three large impossible H0<3Q-t',[],[(H0,3*Q-t)],strict=True)
    imp('x<76.75',[ge(y,Q/2),ge(x,y),le(2*x+y,H0)],[(x,(H0-Q/2)/2)])
    # ---------------- first reply, Lemma 5 -------
    c=V('c')
    T=[gt(y,Q/2),le(y,x),le(2*x+y,H0),lt(z,x+y-P),ge(z,0)]
    g=f+z-x
    imp('(5) identity H0-P=4f',[],[(H0-P,4*f),(4*f,H0-P)])
    imp('first query: -g<=u, g<=z',T,[(-1*g,S-y-z),(g,z)])
    imp('(5) c<=H0-x-y',T,[(g+(S-y-z),H0-x-y)])
    Gz=T+[le(g,0),ge(h,0),le(h,x),ge(c,x),le(c,H0-x-y),le(h,4*f-x),ge(a,0),le(a,S-x-z),le(h+c+a,S)]
    if not infeasible(Gz)[0]:
        four_=lambda row: four(x,y,z,h,c,a,z0,rows[row])
        blocks('L5 row II',four_('II'),'ABCD',3,Gz+[le(y+z+h,t)])
        if not infeasible(Gz+[ge(y+z+h,t)])[0]: blocks('L5 row III',four_('III'),'ABCD',3,Gz+[ge(y+z+h,t)])
    imp('L5 ranges',T+[gt(g,0)],[(Lc,y),(x,(H0-Lc)/2),(x-f,z),(f+z-y,x-Lc)],strict=True)
    return res,rec,imp,never,blocks
