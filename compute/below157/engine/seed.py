from eng import *
import os
if os.path.exists('lib.json'): os.rename('lib.json','lib_old.json')
l=Lib('lib.json')
def sp(o): return [tuple(int(c)-1 for c in w) for w in o.split('/')]
def add(anch,m):
    d={}
    for k,o in m.items():
        ty=sum(1<<anch.index(c) for c in k); d[ty]=sp(o)
    print(anch,l.add(len(anch),d,save=False))
add('ABC',{'BC':'12/34','AC':'13/24','AB':'14/23','A':'13/24','B':'14/23','C':'12/34'})
add('ABC',{'BC':'234/12','AC':'234/13','AB':'234/14','A':'2','B':'3','C':'4'})
inc={'H':'ACD','Y':'AC','X1':'AB','Z1':'BC','A1':'BD','A0':'B','B1':'CD','B0':'C','C1':'AD','C0':'A'}
rows=[dict(H='123',X1='1',Z1='2',A1='3',A0='1/2/3',B1='1',C1='2',Y='3'),
 dict(H='12',X1='13',Z1='1',A1='2',A0='1/2',B1='1/3',C1='1',Y='2'),
 dict(H='12',X1='13/23',Z1='1',A1='2',A0='1/2',B1='3',C1='1',Y='2'),
 dict(H='123',X1='1',Z1='2',B1='1',C1='2',Y='13/23',A1='12/3',A0='1/2/3'),
 dict(H='123',X1='1',Z1='2',B1='1',C1='2',Y='23',A1='2/3',A0='1/2/3')]
for r in rows: add('ABCD',{inc[k]:v for k,v in r.items()})
add('ABCD',{'AC':'12/13','BD':'1/23','AB':'2','CD':'2','BC':'3','AD':'3'})
# five-anchor cover 1, covers 2,3
add('BCEGF',{'BEG':'1','BEF':'1','BE':'1','CGF':'1','CG':'1','CF':'1','C':'1','CEG':'12','CEF':'1','BC':'2','EGF':'2','BF':'1/2'})
add('BCEF',{'BC':'1','BEF':'123','CEF':'123','EF':'1','CE':'2','BF':'2','B':'2','BE':'3','CF':'3','C':'3'})
add('BCEF',{'BC':'12/13','EF':'1','CEF':'123','CE':'2','BF':'2','BEF':'23','BE':'3','CF':'3','C':'3','B':'1/2/3'})
add('BCEGW',{'BEG':'2','BCW':'12','BC':'1','CEG':'12','CEW':'2','BW':'1/2','EGW':'1','EG':'1'})
add('BEAW',{'BE':'2/13','BAW':'23','BA':'23','BW':'1','B':'1','EAW':'12','EA':'12/13','EW':'2/3','E':'2/3','AW':'23'})
m={}
for i,(Pi,Ui) in enumerate((('BC','A'),('AC','B'),('AB','C'))):
    j,k=[q for q in range(3) if q!=i]; n=lambda *a:''.join(str(q+1) for q in a)
    m[Pi]=n(i)+'/'+n(j,k); m[Pi+'D']=n(j,k)
    m[Ui]=n(j)+'/'+n(i,k)+'/'+n(k)+'/'+n(i,j); m[Ui+'D']=n(i,k)+'/'+n(i,j)
add('ABCD',m)
l.save()
old=Lib('lib_old.json') if os.path.exists('lib_old.json') else None
if old:
    for sz_,mm in old.raw: l.add(sz_,{int(k):[tuple(o) for o in v] for k,v in mm.items()},save=False)
l.save(); print({k:len(v) for k,v in l.cov.items()},{k:v.shape for k,v in l.M.items()})
