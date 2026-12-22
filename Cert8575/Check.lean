import Cert087.Check

/-!
# The parts of the checker that depend on the constant 3001/3500

Everything else (arithmetic, packed rows, strategies, weights, tree and leaf types) is taken from
`Cert087.Check`.  Constants: potential weight `1000`, `t = 3001/3500`, `3 - 2t = 2249/1750`, budgets `3001 D` on the scale `3500`.
As in Cert865: `rnd`, the cells whose requested amount has to be rounded; a plan may have at most four.
-/

namespace Cert8575
open Cert087

/-- encoded `3001 D - 3500 load` -/
def negT (d tab : Nat) : List (Class × List Nat) → Nat
  | [] => d
  | c :: l => Nat.add (cond c.1.present (Nat.mul (wtF tab c.2) (Aff.smul (-3500) c.1.mass).enc) 0) (negT d tab l)

def patOK (S : Strat) (pat : List (List Nat)) : Bool :=
  decide (pat.length = S.cl.length) &&
  pat.all (fun ls => ls.all (fun L => Nat.blt 0 L && Nat.blt L (2 ^ S.r))) &&
  S.cl.all (fun q => (Aff.smul (-3500) q.mass).small) && validAux S.full (S.cl.zip pat)

def entries (w : Nat → Nat → Tree → Bool) (R cnt d : Nat) (l : List (Class × List Nat)) :
    List Nat → List Tree → List Nat → Bool
  | [], [], _ => true
  | t :: ts, .dual y :: es, seen => dualF R y (negT d t l) && entries w R cnt d l ts es seen
  | t :: ts, .dup :: es, seen => seen.any (Nat.beq (negT d t l)) && entries w R cnt d l ts es seen
  | t :: ts, e :: es, seen =>
    w (addRow R cnt (negT d t l)) (cnt + 1) e && entries w R cnt d l ts es (negT d t l :: seen)
  | _, _, _ => false

def dOf (r : Nat) : Nat := if r = 3 then 36012 else 2520840

/-- the tree refutes the `cnt` rows packed in `R` -/
def walk (sl : Nat) (ok : Nat → Bool) : Nat → Nat → Nat → Tree → Bool
  | n + 1, R, cnt, .node s pat es =>
    ok s && patOK (strat sl s) pat &&
      entries (walk sl ok n) R cnt (dOf (strat sl s).r) ((strat sl s).cl.zip pat) (tabs (strat sl s).r) es []
  | _ + 1, R, _, .empty y => emptyF R y
  | _, _, _, _ => false

/-- the profile region, the root box `[0,1] x [0,1/2] x [0,1/2]`, and the cuts -/
def profRows (cuts : List Cut) : List Row :=
  [ le ⟨[-1,1,0,0,0,0,0,0,0,0], 0⟩,
    le ⟨[0,-1,1,0,0,0,0,0,0,0], 0⟩,
    le ⟨[0,0,-1,0,0,0,0,0,0,0], 0⟩,
    le ⟨[1,1,0,0,0,0,0,0,0,0], -1⟩,
    le ⟨[1750,1750,1750,0,0,0,0,0,0,0], -2249⟩,
    le ⟨[-1,0,0,0,0,0,0,0,0,0], 0⟩,
    le ⟨[1,0,0,0,0,0,0,0,0,0], -1⟩,
    le ⟨[0,-1,0,0,0,0,0,0,0,0], 0⟩,
    le ⟨[0,2,0,0,0,0,0,0,0,0], -1⟩,
    le ⟨[0,0,-1,0,0,0,0,0,0,0], 0⟩,
    le ⟨[0,0,2,0,0,0,0,0,0,0], -1⟩ ] ++ cuts.map Cut.row

/-- `1000 x + y ≤ 1000 w_i + w_j`: the potential has weight 1000 where Cert087 has 8 -/
def potRow (c : Nat) (ij : Nat × Nat) : Row :=
  le ((((Aff.smul 1000 (var 0)).add (var 1)).sub (Aff.smul 1000 (weightW c ij.1))).sub (weightW c ij.2))

def branches : List Nat → List (List Row)
  | [] => [[]]
  | c :: cs => pairs.flatMap (fun ij => (branches cs).map (fun rs => potRow c ij :: rs))

def baseRows (P : Plan) : List Row :=
  (List.range 7).map (fun c => le (Aff.smul (-1) (kv c)))
  ++ (List.range 6).map (fun c => le ((Aff.smul P.dp ((kv c).sub (size c))).add (reqAff P c)))
  ++ (let tot := Aff.sum ((List.range 7).map kv)
      [le (tot.add (cst (-1))), le ((cst 1).sub tot)])
  ++ ((List.range 3).filter (sealedB P.sl)).map (fun c =>
        le ((Aff.smul 1750 (Aff.sum [size c, tr (edge1 c), tr (edge2 c)])).add (cst (-2249))))

def validTargets (P : Plan) : List Aff :=
  ((List.range 6).filter (fun c => !sealedB P.sl c)).flatMap (fun c =>
    [Aff.smul (-1) (reqAff P c), (reqAff P c).sub (Aff.smul P.dp (size c))])
  ++ [(Aff.smul 3500 (Aff.sum ((List.range 6).map (reqAff P)))).add (cst (-3001 * (P.dp : Int)))]

/-- the requested amount of cell `c` may fail to be a whole number of points -/
def rnd (P : Plan) (c : Nat) : Bool :=
  !sealedB P.sl c &&
    (let q := P.req.getD c ⟨0,0,0,0⟩
     let d : Int := P.dp
     !(decide (q.a % d = 0) && decide (q.b0 % d = 0) && decide (q.b1 % d = 0) && decide (q.b2 % d = 0)))

def rndN (P : Plan) (c : Nat) : Nat := if rnd P c then 1 else 0

def checkLeaf (cuts : List Cut) : Leaf → Bool
  | .static t => smallRows (profRows cuts) &&
    walk 0 isStatic fuel (encRows (profRows cuts)) (profRows cuts).length t
  | .plan P valid roots =>
    decide (rndN P 0 + rndN P 1 + rndN P 2 + rndN P 3 + rndN P 4 + rndN P 5 ≤ 4) &&
    decide (0 < P.dp) && checkValidAux (profRows cuts) (validTargets P) valid &&
    smallRows (profRows cuts ++ baseRows P) &&
    checkRoots (walk P.sl (stratOK P.sl) fuel) (encRows (profRows cuts ++ baseRows P))
      (profRows cuts ++ baseRows P).length
      (branches ((List.range 3).filter (sealedB P.sl))) roots

end Cert8575
