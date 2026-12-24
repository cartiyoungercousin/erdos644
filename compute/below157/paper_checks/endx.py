import itertools
from checks2x import *
import checks2x as checks2p

def endgame(t, verbose=True):
    res,rec,imp,never,blocks,rowsd,D=run2(t)
    f=S-t; H0=2*S-t; Q=2*t-S; P=3*t-2*S; Lc=P-f; T5=t-5*f
    x,y,z,w=D['x'],D['y'],D['z'],D['w']
    z0=E({},0)
    def alts(nm):
        R=rowsd[nm]; dl=V('dl_'+nm); nu=V('nu_'+nm)
        out=[('T1',[gt(R['n']+S-R['xl']-R['m'],t)])]
        for dc,dcons in (('d0',[eq(dl,0)]),('d+',[ge(dl,0),le(dl,S-R['m']-R['n']-R['e']-R['lam'])])):
            com=dcons+[ge(nu,0),le(nu,R['vl']),lt(nu,R['b'])]
            out+=[('T2'+dc,com+[gt(R['m']+dl+nu,t)]),('T3'+dc,com+[gt(S+R['n']+dl+nu,2*t)]),('T4'+dc,com+[gt(S+2*R['m']+2*dl,2*t)])]
        return out
    AL={nm:alts(nm) for nm in rowsd}
    # which alternatives are individually possible
    contexts=[D['chosen']+D['first']+D['rev']+D['lem8']+D['X7']+L+D['Fbase']+D['cov1']+D['cov2']+c3+k0
              for L in D['Lcases'] for c3 in D['cov3'] for k0 in D['K0c']]
    contexts=[c for c in contexts if not infeasible(c)[0]]
    live=[]
    stats={'ctx':len(contexts),'lp':0}
    for ci,c in enumerate(contexts):
        cur=[([],c)]
        for nm in ('IF','GI','IG'):
            nxt=[]
            for tags,cons in cur:
                for tag,a in AL[nm]:
                    cc=cons+a; stats['lp']+=1
                    if not infeasible(cc)[0]: nxt.append((tags+[nm+':'+tag],cc))
            cur=nxt
        live+=[(ci,tg,cc) for tg,cc in cur]
    stats['live']=len(live)
    X=x-Lc;Y=y-Lc
    miny=1e9; minXY=1e9; maxx=0
    for ci,tg,cc in live:
        v,_=maximize(-1*y,cc); miny=min(miny,-v)
        v,_=maximize(-1*(X+Y-2*w-T5),cc); minXY=min(minXY,-v)
        v,_=maximize(x,cc); maxx=max(maxx,v)
    stats.update(min_y=miny,min_XY_2w_minus7=minXY,max_x=maxx)
    # Corollary 10
    bad=[tg for ci,tg,cc in live if not infeasible(cc+[le(y,2*f+8*(t/157 if False else 1))])[0]]
    rec('Cor10: y>68 given all three tests',not bad,str(bad[:3]))
    bad=[tg for ci,tg,cc in live if not infeasible(cc+[lt(X+Y-2*w,T5)])[0]]
    rec('X+Y>=7+2w',not bad,str(bad[:3]))
    # Lemma 11
    bW,eW,vv={},{},{}; eps={}
    extra={}
    for nm in ('GI','IG'):
        R=rowsd[nm]; b_,e_,v_=V('b_'+nm),V('e_'+nm),V('v_'+nm); nu=V('nu_'+nm); dl=V('dl_'+nm)
        ep=3*S-2*t-R['xl']-b_-(e_+v_)
        al=t-R['xl']-R['ul']-R['lam']
        extra[nm]=(ep,e_+v_,b_,[ge(b_,0),ge(e_,0),ge(v_,0),le(b_,S-R['xl']),le(e_,z-al),le(v_,R['vl']),lt(v_,R['b']),
              gt(R['yl']+R['al']+2*R['gl']+R['hl']+b_+e_,2*t), gt(ep,0), le(nu,v_)])
    bound=X+Y-T5-2*w
    nfail=0; dmax=0; emax=0; bneg=[]
    for ci,tg,cc in live:
        full=cc+extra['GI'][3]+extra['IG'][3]
        if infeasible(full)[0]: continue
        if not infeasible(full+[gt(extra['GI'][0],bound),gt(extra['IG'][0],bound)])[0]: nfail+=1
        for nm,other in (('GI','IG'),('IG','GI')):
            ep,dd,b_,_=extra[nm]
            # selected row nm: its eps is <= bound
            sel=full+[le(ep,bound)]
            if infeasible(sel)[0]: continue
            v,_=maximize(dd,sel); dmax=max(dmax,v)
            v,_=maximize(ep,sel); emax=max(emax,v)
    rec('Lemma11: some row has eps<=X+Y-7-2w',nfail==0,'violations %d'%nfail)
    rec('Lemma11: d<97',dmax<97,'sup d=%.4f, sup eps=%.4f'%(dmax,emax))
    stats.update(sup_d=dmax,sup_eps=emax)
    return res,rec,imp,never,blocks,stats,live

def sec9(t,imp,never,rec):
    f=S-t; H0=2*S-t; Q=2*t-S; P=3*t-2*S; Lc=P-f; T5=t-5*f
    x,y,z,x0,b,d,ep,y0=[V(n) for n in 'x y z x0 b d ep y0'.split()]
    w=x+y-z-P
    for nm,(xa,ya) in (('x0=x',(x,y)),('x0=y',(y,x))):
        hy=[ge(y,Q/2),gt(y,Lc),le(y,x),le(2*x+y,H0),lt(x,Lc+T5),ge(w,0),lt(z,x+y-P),gt(z,x-f),
            gt(ep,0),lt(ep,x+y-2*Lc-T5-2*w),ge(b,0),le(b,S-xa),ge(d,0),lt(d,S-90),eq(3*S-2*t-xa-b-d,ep)]
        hy=hy+checks2p.HOOK["extra"](t,x,y,z)
        if infeasible(hy)[0]: rec("S9 %s vacuous"%nm,True); continue
        x0=xa
        m=(S-t)+(x0+ep)/2
        qB=d-2*f+ep; qE=b-2*f+ep; qW=S-b-d
        us=x0+f-m; vs=(m+qB-qE)/2; vp=(m-qB+qE)/2
        K=2*t+ep
        imp('S9 %s qB,qE>=0 and identities'%nm,hy,[(z0,qB),(z0,qE),(qB,S-x0-b),(S-x0-b,qB),(qE,S-x0-d),(S-x0-d,qE),(qW,S-b-d)])
        imp('S9 %s 63.5<m* (lower side)'%nm,hy,[(Q/2,m)],strict=True)
        imp('S9 %s m*<68 (upper side, replaced by m*<y)'%nm,hy,[(m,2*f+8)],strict=True)
        imp('S9 %s m*<y (replaces m*<68)'%nm,hy,[(m,y)],strict=True)
        imp('S9 %s 60+2eps<m*<x0-eps'%nm,hy,[(2*f+2*ep,m),(m,x0-ep)],strict=True)
        imp('S9 %s u*,v*,v*prime positive'%nm,hy,[(z0,us),(z0,vs),(z0,vp)],strict=True)
        imp('S9 %s amounts fit'%nm,hy,[(us,x0),(vs,d),(vp,b)])
        imp('S9 %s left total = K-t'%nm,hy,[(qB+qE+us+vs+vp,K-t),(K-t,qB+qE+us+vs+vp)])
        hB,hE,hW,aB,aE=[V(n) for n in 'hB hE hW aB aE'.split()]
        tr=hy+[ge(v_,0) for v_ in (hB,hE,hW,aB,aE)]+[le(hB,vs),le(hE,vp),le(hW,us),le(aB,qB),le(aE,qE),le(hB+hE,2*f)]
        s=hW+hB+hE+aB+aE
        imp('S9 %s (24)'%nm,tr,[(s,3*t-K)])
        imp('S9 %s (25)'%nm,tr,[(2*hW+aB+aE,Q),(2*hB+aE,Q),(2*hE+aB,Q)])
        wW=hB+hE; wB=hW+hE+aB; wE=hW+hB+aE
        imp('S9 %s (26)'%nm,tr,[(s+wW-hW+qW,2*Q),(s+wB-hB+qB,2*Q),(s+wE-hE+qE,2*Q)])
    z0_=E({},0)
z0=E({},0)
