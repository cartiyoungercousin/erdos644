import sys
from checks2 import *
import checks2
# bounding box of the Cor 7 failure set {Lemma 6 consequences, x >= Lc+T5}
def r1(t):
    f=S-t; H0=2*S-t; Q=2*t-S; P=3*t-2*S; Lc=P-f; T5=t-5*f
    x,y,z,h,c,a=[V(n) for n in 'x y z h c a'.split()]
    p,q,i,j,o,ell,m1=[V(n) for n in 'p q i j o ell m1'.split()]
    d0,u0,v0=S-x-y,S-y-z,S-x-z
    g=f+z-x; w=x+y-z-P
    chosen=[gt(y,Q/2),le(y,x),le(2*x+y,H0),lt(z,x+y-P),ge(z,0),gt(g,0)]
    first=[ge(h,0),lt(h,x),ge(c,x),le(c,H0-x-y),lt(h,y+c-P),le(h+c+a,S),ge(a,0),le(a,v0)]
    Lcases=[[le(h,d0),eq(ell,0)],[ge(h,d0),eq(ell,h-d0)]]
    Fbase=[lt(q,x),ge(q,0),ge(j,0),le(j,g+ell),ge(p,x),le(p,u0+j),lt(q,y+p-P),ge(o,0),le(o,v0),le(p+q+o,S),ge(i,0),le(i,q)]
    cov1=[gt(x+u0+g+j+y+m1+g+q-i,2*t),le(m1,a),le(m1,o)]
    cov2=[gt(y+i+j+o,t)]
    cov3=[[gt(x+q+j,2*t-S)],[gt(i+2*j+o,3*t-2*S)]]
    out=[]
    for li,L in enumerate(Lcases):
        for ci,c3 in enumerate(cov3):
            hy=chosen+first+L+Fbase+cov1+cov2+c3+[ge(x,Lc+T5)]
            if infeasible(hy)[0]: out.append((li,ci,None)); continue
            bb=[]
            for e in (x,y,z):
                vmax,_=maximize(e,hy); vmin,_=maximize(-1*e,hy); bb.append((round(-vmin,4),round(vmax,4)))
            out.append((li,ci,bb))
    return Lc+T5,out
for t in [float(a) for a in sys.argv[1:]]:
    xm,o=r1(t); print('t=%.3f need x<=%.4f'%(t,xm),o)
