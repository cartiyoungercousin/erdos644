import sys,os,time,random,itertools,multiprocessing as mp
from s5mod import *
from strat import *
def mk(order):
    # order: list of (inc string, exc string)
    return gen_query('Q',tuple('BCEGFIZ'),[(tuple(i),tuple(e)) for i,e in order])
def run(arg):
    label,order,t0,box,ms=arg
    import s5mod as cand3
    cand3.t0=t0; cand3.box=box
    lib=Lib('lib_paper.json')
    s=S5(t0,lib,cand3.setup2,[cand3.ALL[n] for n in cand3.names]+([mk(order)] if order else []),maxsec=ms,verbose=False)
    s.find3=bool(os.environ.get('FIND3')); s.tl=5
    T=time.time(); r=s.run()
    res='CLOSED' if r else ('SURV-%s'%s.surv[0])
    extra=''
    if not r and s.surv[0]=='point':
        p=s.surv[2]; st=s.surv[1]; extra='t=%.3f x=%.2f y=%.2f z=%.2f'%(p[0],st.x.ev(p),st.y.ev(p),st.z.ev(p))
    return '%s | %s nodes=%d time=%.0f %s'%(label,res,s.nodes,time.time()-T,extra)
if __name__=='__main__':
    t0=float(sys.argv[1]); ms=float(sys.argv[2]); seed=int(sys.argv[3]); nrand=int(sys.argv[4])
    box=[73.4,74.6,68.6,69.6,45,47]
    hand={'baseline':[],
     'FULL:CFGIZ,EFGIZ,CFGI,EFGI,BEG':[('CFGIZ',''),('EFGIZ',''),('CFGI',''),('EFGI',''),('BEG','')],
     'BC,CE,BEG,BE':[('BC',''),('CE',''),('BEG',''),('BE','')],
     'IZ,BE,BC':[('IZ',''),('BE',''),('BC','')],
     'BEG,BEF,CEG,CE':[('BEG',''),('BEF',''),('CEG',''),('CE','')],
     'CFGIZ,EFGIZ,BC':[('CFGIZ',''),('EFGIZ',''),('BC','')],
     'BZ,BC,CE,BEG':[('BZ',''),('BC',''),('CE',''),('BEG','')],
     'CGI,EGI,BEG,BC':[('CGI',''),('EGI',''),('BEG',''),('BC','')],
     'BCI,BEG,CE,BZ':[('BCI',''),('BEG',''),('CE',''),('BZ','')]}
    rng=random.Random(seed); cands=list(hand.items())[:int(os.environ.get('NH','99'))]
    for i in range(nrand):
        n=rng.randint(3,6); pats=[''.join(sorted(rng.sample('BCEGFIZ',rng.choice([1,2,2,3])))) for _ in range(n)]
        cands.append(('rand%d:'%i+','.join(pats),[(p,'') for p in pats]))
    args=[(l,o,t0,box,ms) for l,o in cands]
    with mp.Pool(2) as pool:
        for r in pool.imap(run,args): print(r,flush=True)
