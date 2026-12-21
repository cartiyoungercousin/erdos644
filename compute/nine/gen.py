"""Writes Nine/Data0.lean .. Data3.lean from the certificate files cert9_slab*.json.
The output is untrusted data: everything about it that matters is checked by the Lean kernel in Nine/Check.lean.
Unplaced points (classes all of whose partner classes are empty on the simplex) get the label 0 (no block)."""
import json,itertools,os
P=list(itertools.permutations(range(3)))
H=os.path.dirname(os.path.abspath(__file__)); R=os.path.join(H,"")
CH=10
for s in range(4):
    J=json.load(open(R+f"cert9_slab{s}.json")); D=[]
    for c in J["cert"]:
        V=c["verts"]; b0=V[0][0]; j=V[0][1]-1; l=V[0][2]; d=[]
        for t in range(3):
            u=[V[t+1][0]-V[t][0], V[t][1]-V[t+1][1], V[t+1][2]-V[t][2]]; d.append(u.index(1))
        p=P.index(tuple(d)); W=[{(a[0],a[1]):a[2] for a in w} for w in c["w"]]
        lab=sorted(set().union(*W)); es=[(cl,S,[w.get((cl,S),0) for w in W]) for cl,S in lab]
        need=lambda v:{6:6*v[0],5:6*v[1],3:6*v[2],4:48-6*v[0]-6*v[1],2:48-6*v[0]-6*v[2],1:48-6*v[1]-6*v[2]}
        for cl in range(1,7):
            r=[need(V[t])[cl]-sum(e[2][t] for e in es if e[0]==cl) for t in range(4)]
            assert min(r)>=0
            if any(r): es.append((cl,0,r))
        es.sort(key=lambda e:(e[0],e[1]))
        D.append((b0,j,l,p,es))
    with open(os.path.join(H,"..","..","Nine",f"Data{s}.lean"),"w") as f:
        f.write(f"import Nine.Cert\n\n/-! Generated certificate data, slab {s}/8 ≤ b ≤ {s+1}/8 (k = 1). Do not edit by hand;\nsee `gen.py`. Correctness is established by the kernel in `Nine/Check.lean`. -/\n\nnamespace Nine\n\n")
        n=0
        for i in range(0,len(D),CH):
            f.write(f"def data{s}_{n} : List Simp := [\n")
            f.write(",\n".join("  ⟨%d, %d, %d, %d, [%s]⟩"%(b,j,l,p,",\n    ".join(", ".join("⟨%d, %d, %d, %d, %d, %d⟩"%(c,S,*w) for c,S,w in es[q:q+4]) for q in range(0,len(es),4))) for b,j,l,p,es in D[i:i+CH]))
            f.write("]\n\n"); n+=1
        f.write(f"def data{s} : List Simp :=\n  "+" ++ ".join(f"data{s}_{i}" for i in range(n))+"\n\nend Nine\n")
