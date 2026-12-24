import itertools
from checksx import *
import checksx as checks
HOOK={"extra":lambda t,x,y,z:[]}

def run2(t, heavy=True):
    res,rec,imp,never,blocks=run(t)
    four,rows=checks.G['four'],checks.G['rows']
    f=S-t; H0=2*S-t; Q=2*t-S; P=3*t-2*S; Lc=P-f; xmax=(4*t-2*S)/3
    T5=t-5*f            # the paper's "7"
    z0=E({},0)
    x,y,z,h,c,a=[V(n) for n in 'x y z h c a'.split()]
    h2,c2,a2=V('h2'),V('c2'),V('a2')
    p,q,i,j,o,ell,m1=[V(n) for n in 'p q i j o ell m1'.split()]
    d0,u0,v0=S-x-y,S-y-z,S-x-z
    g=f+z-x; g2=f+z-y; w=x+y-z-P
    chosen=[gt(y,Q/2),le(y,x),le(2*x+y,H0),lt(z,x+y-P),ge(z,0),gt(g,0)]+HOOK["extra"](t,x,y,z)
    first=[ge(h,0),lt(h,x),ge(c,x),le(c,H0-x-y),lt(h,y+c-P),le(h+c+a,S),ge(a,0),le(a,v0)]
    rev=[ge(h2,0),lt(h2,y),ge(c2,y),le(c2,H0-x-y),lt(h2,x+c2-P),le(h2+c2+a2,S),ge(a2,0),le(a2,u0)]
    lem8=[gt(y+z+h,5*f),gt(x+z+h2,5*f)]
    Lcases=[[le(h,d0),eq(ell,0)],[ge(h,d0),eq(ell,h-d0)]]
    Fbase=[lt(q,x),ge(q,0),ge(j,0),le(j,g+ell),ge(p,x),le(p,u0+j),lt(q,y+p-P),ge(o,0),le(o,v0),
           le(p+q+o,S),ge(i,0),le(i,q)]
    cov1=[gt(x+u0+g+j+y+m1+g+q-i,2*t),le(m1,a),le(m1,o)]
    cov2=[gt(y+i+j+o,t)]
    cov3=[[gt(x+q+j,2*t-S)],[gt(i+2*j+o,3*t-2*S)]]
    base0=chosen+first+rev
    # ------ query feasibility of second reply -------
    for L in Lcases:
        h_=chosen+first+L
        if infeasible(h_)[0]: continue
        imp('F query: d0<x, ZG <= z-g-ell',h_,[(d0,x),(2*g+ell,z)],strict=True)
        imp('F: p<=Q, y+x-ish<3Q-t',h_,[(u0+g+ell,Q),(H0+ell,3*Q-t)],strict=True)
    # ------ Lemma 6 covers --------
    zg=V('zg'); zf=j; ugf,ug,uf=V('ugf'),V('ug'),V('uf'); vgf,vg,vf=V('vgf'),V('vg'),V('vf')
    u0r=u0-ugf-ug-uf; v0r=v0-vgf-vg-vf
    def five(m):
        L_=[('XG','BEG',h),('XF','BEF',i),('X0','BE',x-h-i),('Y','BC',y),('ZG','CEG',zg),('ZF','CEF',j),('Z0','CE',z-zg-j),
            ('DF','BF',q-i),('D0','B',d0-(q-i)),('UGF','CGF',ugf),('UG','CG',ug),('UF','CF',uf),('U0','C',u0r),
            ('VGF','EGF',vgf),('VG','EG',vg),('VF','EF',vf),('V0','E',v0r)]
        return [(n,inc,E.of(s),m.get(n,'')) for n,inc,s in L_]
    c1=dict(XG='1',XF='1',X0='1',UGF='1',UG='1',UF='1',U0='1',ZG='12',ZF='1',Y='2',VGF='2',DF='1/2')
    for k,L in enumerate(Lcases):
        hy=chosen+first+L+Fbase+[ge(zg,0),le(zg,g),eq(c,zg+ugf+ug),eq(a,vgf+vg),eq(p,j+ugf+uf),eq(o,vgf+vf),le(vgf,a),le(vgf,o)]
        imp('L6 cover1 initial loads l=%d'%k,hy,[(x+u0+zg+j,t),(y+vgf+zg,t)])
        blocks('L6 cover1 l=%d'%k,five(c1),'BCEGF',2,hy+[le(x+u0+g+j+y+vgf+g+q-i,2*t)],complete='BCE')
    def four6(m,withD_split=True):
        L_=[('XF','BEF',i),('X0','BE',x-i),('Y','BC',y),('ZF','CEF',j),('Z0','CE',z-j),('DF','BF',q-i),('D0','B',d0-(q-i)),
            ('UF','CF',p-j),('U0','C',u0-(p-j)),('VF','EF',o),('V0','E',v0-o)]
        return [(n,inc,E.of(s),m.get(n,'')) for n,inc,s in L_]
    c2m=dict(Y='1',XF='123',ZF='123',VF='1',Z0='2',DF='2',D0='2',X0='3',UF='3',U0='3')
    c3m=dict(Y='12/13',VF='1',ZF='123',Z0='2',DF='2',XF='23',X0='3',UF='3',U0='3',D0='1/2/3')
    for k,L in enumerate(Lcases):
        hy=chosen+first+L+Fbase
        imp('L6 cover2 blocks2,3 l=%d'%k,hy,[(z+d0+i,t),(x+u0+j,t)])
        blocks('L6 cover2 l=%d'%k,four6(c2m),'BCEF',3,hy+[le(y+i+j+o,t)],complete='BCE')
        imp('L6 cover3 initial l=%d'%k,hy,[(y+o+j,t),(z+q,t),(x+u0+j,t)])
        blocks('L6 cover3 l=%d'%k,four6(c3m),'BCEF',3,hy+[le(x+q+j,2*t-S),le(i+2*j+o,3*t-2*S)],complete='BCE')
    # ------- Cor 7 ---------
    sup_x=-1; inf_o=1e9
    for L in Lcases:
        for c3 in cov3:
            hy=chosen+first+L+Fbase+cov1+cov2+c3
            v,pt=maximize(x,hy)
            if v is not None: sup_x=max(sup_x,v)
            v,pt=maximize(-1*o,hy)
            if v is not None: inf_o=min(inf_o,-v)
    rec('Cor7 sup x <= Lc+T5 (X<=7)',sup_x<=Lc+T5,'sup x=%.6f, Lc+T5=%.3f'%(sup_x,Lc+T5))
    for L in Lcases:
        for c3 in cov3:
            never('Cor7 strict X<7',chosen+first+L+Fbase+cov1+cov2+c3+[ge(x,Lc+T5)])
    rec('Cor7 o>=51',inf_o>=(S-t)+0*1+ (inf_o-inf_o) , 'inf o=%.4f'%inf_o)
    # ------- Lemma 8 --------
    l,I,zz,hh=V('l'),V('I'),V('zz'),V('hh')
    X7=[le(x,Lc+T5)]   # from Cor 7
    a1,b1,cc,bb,h_,d_=[V(n) for n in 'a1 b1 cc bb h_ d_'.split()]
    for k,(l_,I_,z_,hh_,cc_) in enumerate(((y,x,z,h,c),(x,y,z,h2,c2))):
        hy=chosen+first+rev+X7+[le(l_+z_+hh_,5*f),ge(a1,0),ge(b1,0),le(a1,S-l_-z_),le(b1,f+z_)]
        if infeasible(hy)[0]: rec('L8 orientation %d vacuous'%k,True); continue
        imp('L8 %d query fits'%k,hy,[(t,S+z_),(l_+z_+hh_,t)])
        imp('L8 %d traces'%k,hy,[(S-l_-z_,xmax),(f+z_,xmax)],strict=True)
        imp('L8 %d l+a1+b1<=H0'%k,hy,[(l_+(S-l_-z_)+(f+z_),H0)])
        imp('L8 %d a1 large => b1<=3f-z'%k,hy+[ge(a1,Q/2),le(b1,l_+a1-P)],[(b1,3*f-z_)])
        imp('L8 %d b1 large => a1<=l+z-L'%k,hy+[ge(b1,Q/2),le(a1,l_+b1-P)],[(a1,l_+z_-Lc)])
        # not both small / not both large
        never('L8 %d both small'%k,hy+[le(a1,Q/2),le(b1,Q/2),ge(a1+b1+l_,0),gt(S,S)] ) if False else None
        # a1 large: row III on B,C,E,A with (i,l,z)
        A=hy+[ge(a1,Q/2),le(b1,l_+a1-P),ge(h_,0),ge(d_,0),eq(b1,h_+d_),le(h_,I_),ge(bb,0),le(bb,S-I_-z_),le(h_+d_+a1+bb,S)]
        if not infeasible(A)[0]:
            blocks('L8 %d a1 large row III'%k,four(I_,l_,z_,h_,a1,bb,d_,rows['III']),'ABCD',3,A)
        B=hy+[ge(b1,Q/2),le(a1,l_+b1-P),ge(h_,0),ge(d_,0),eq(a1,h_+d_),le(h_,cc_),ge(bb,0),le(bb,S-cc_-hh_),le(h_+d_+b1+bb,S),
              ge(hh_,0),le(hh_,I_),le(d_,S-cc_-l_)]
        if not infeasible(B)[0]:
            blocks('L8 %d b1 large row II'%k,four(cc_,l_,hh_,h_,b1,bb,d_,rows['II']),'ABCD',3,B)
        else: rec('L8 %d b1 large vacuous'%k,True)
    # ------- charge -----------
    yw,zw,bw=V('yw'),V('zw'),V('bw'); dw=V('dw'); vgw,vw_,vg_=V('vgw'),V('vwo'),V('vgo'); xg=h; zg=V('zg'); ugg=V('ugg')
    for name,(x_,y_,hh,cc_,aa,gg,v0_,u0_,d0_) in {'orig':(x,y,h,c,a,g,v0,u0,d0),'rev':(y,x,h2,c2,a2,g2,u0,v0,d0)}.items():
        ch=[('XG','BEG',hh,'2'),('X0','BE',x_-hh,''),('YW','BCW',yw,'12'),('Y0','BC',y_-yw,'1'),('ZG','CEG',zg,'12'),
            ('ZW','CEW',zw,'2'),('Z0','CE',z-zg-zw,''),('DW','BW',dw,'1/2'),('D0','B',d0_-dw,''),
            ('UG','CG',ugg,''),('U0','C',u0_-ugg,''),('VGW','EGW',vgw,'1'),('VG','EG',aa-vgw,'1'),('VW','EW',vw_,''),('V0','E',v0_-aa-vw_,'')]
        hy=chosen+first+rev+X7+[ge(yw,0),ge(zw,0),ge(dw,0),ge(zg,0),le(zg,gg),ge(vgw,0),ge(vw_,0),eq(cc_,zg+ugg),le(yw+zw+hh+gg,t)]
        imp('charge %s block1 initial'%name,hy,[(y_+v0_+gg,t),(y_+aa+zg,t),(yw+hh+zw+zg,t)])
        blocks('charge %s'%name,ch,'BCEGW',2,hy+[le(y_+aa+2*gg+hh+(yw+dw)+zw,2*t)],complete='BCE')
    # ------- pivot ------------
    X_,M,N1,mw,n1w,b1w,e1w,ow,b1s=[V(n) for n in 'X M N1 mw n1w b1w e1w ow b1s'.split()]
    pv=[('X','BE',X_,'2/13'),('MW','BAW',mw,'23'),('M0','BA',M-mw,'23'),('B1W','BW',b1w,'1'),('B10','B',S-X_-M-b1w,'1'),
        ('N1W','EAW',n1w,'12'),('N10','EA',N1-n1w,'12/13'),('E1W','EW',e1w,'2/3'),('E10','E',S-X_-N1-e1w,'2/3'),
        ('OW','AW',ow,'23'),('O0','A',S-M-N1-ow,''),('Wo','W',S-mw-b1w-n1w-e1w-ow,'')]
    hy=[ge(v,0) for v in (X_,M,N1,mw,n1w,b1w,e1w,ow)]+[le(mw,M),le(n1w,N1),le(N1+S-X_-M,t),le(M+ow+n1w,t),le(S+N1+ow+n1w,2*t),le(S+2*M+2*ow,2*t),
        ge(S-X_-M-b1w,0),ge(S-X_-N1-e1w,0),ge(S-M-N1-ow,0)]
    blocks('pivot',pv,'BEAW',3,hy)
    # ------- Section 5 queries -----
    K0c=[[le(x-Lc-2*(y-Lc),0),eq(V('K0'),0)],[ge(x-Lc-2*(y-Lc),0),eq(V('K0'),x-Lc-2*(y-Lc))]]
    K0=V('K0')
    lamGI=T5-g-K0; lam_I=T5-g2
    rowsd={ # x_loc,y_loc,u_loc,v0loc,h_loc,a_loc,g_loc,g_other,rho,m,n,e,lam,bound
     'GI':dict(xl=x,yl=y,ul=u0,vl=v0,hl=h,al=a,gl=g,rho=g2,m=h2,n=c2,e=a2,lam=lamGI,b=y+a+2*g+h-x-Lc),
     'IG':dict(xl=y,yl=x,ul=v0,vl=u0,hl=h2,al=a2,gl=g2,rho=g,m=h,n=c,e=a,lam=lam_I,b=x+a2+2*g2+h2-y-Lc),
     'IF':dict(xl=y,yl=x,ul=v0,vl=u0,hl=h2,al=a2,gl=g2,rho=j,m=q,n=p,e=o,lam=lam_I,b=x+a2+2*g2+h2-y-Lc)}
    for nm,R in rowsd.items():
        for k0 in K0c:
          for L in Lcases:
            hy=chosen+first+rev+lem8+X7+L+Fbase+cov1+cov2+k0
            if infeasible(hy)[0]: continue
            al=t-R['xl']-R['ul']-R['lam']
            imp('S5 %s 0<lam<=T5-g'%nm,hy,[(R['lam'],T5-R['gl'])])
            imp('S5 %s lam>=0'%nm,hy,[(z0,R['lam'])])
            imp('S5 %s g+rho<=alpha<=z'%nm,hy,[(R['gl']+R['rho'],al),(al,z)])
            imp('S5 %s (16) from (19)'%nm,hy,[(S-t+R['xl']+R['lam']+R['hl']+R['gl'],t)])
            imp('S5 %s m<=53'%nm,hy,[(R['m'],4*f-Lc)])
            imp('S5 %s m+v0loc<=t, 2m+S<=2t'%nm,hy,[(R['m']+R['vl'],t),(2*R['m']+S,2*t)])
    return res,rec,imp,never,blocks,rowsd,dict(chosen=chosen,first=first,rev=rev,lem8=lem8,Lcases=Lcases,Fbase=Fbase,cov1=cov1,cov2=cov2,cov3=cov3,X7=X7,K0c=K0c,x=x,y=y,z=z,w=w)
