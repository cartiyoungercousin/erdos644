/-!
# Computable checker for the 87/100 certificate (no imports beyond core)

Coordinates `u = (x, y, z, kX, kY, kZ, kPE, kPF, kPG, kN)`, normalised by `k`.
An affine function is `c . u + k` with integer data.  A row means `f(u) ≤ 0` (or `< 0`).
Soundness is proved in `Sound.lean` and `Game.lean`; nothing here is trusted.
-/

namespace Cert087

structure Aff where
  c : List Int
  k : Int
deriving Repr

def vadd : List Int → List Int → List Int
  | [], b => b
  | a, [] => a
  | x :: a, y :: b => (x + y) :: vadd a b

def vsmul (n : Int) : List Int → List Int
  | [] => []
  | x :: a => (n * x) :: vsmul n a

def vzero : List Int → Bool
  | [] => true
  | x :: a => decide (x = 0) && vzero a

def Aff.add (f g : Aff) : Aff := ⟨vadd f.c g.c, f.k + g.k⟩
def Aff.smul (n : Int) (f : Aff) : Aff := ⟨vsmul n f.c, n * f.k⟩
def Aff.sub (f g : Aff) : Aff := f.add (g.smul (-1))
def Aff.zero : Aff := ⟨[0,0,0,0,0,0,0,0,0,0], 0⟩
def Aff.sum (l : List Aff) : Aff := l.foldr Aff.add Aff.zero

structure Row where
  f : Aff
  s : Bool

def le (f : Aff) : Row := ⟨f, false⟩

/-- coordinate `i` of `u` -/
def var (i : Nat) : Aff := ⟨(List.range 10).map (fun j => if j = i then 1 else 0), 0⟩
def cst (n : Int) : Aff := ⟨[0,0,0,0,0,0,0,0,0,0], n⟩

/-- cell sizes, in units of `k`: X, Y, Z, PE, PF, PG -/
def size : Nat → Aff
  | 0 => var 0
  | 1 => var 1
  | 2 => var 2
  | 3 => ⟨[-1,-1,0,0,0,0,0,0,0,0], 1⟩
  | 4 => ⟨[-1,0,-1,0,0,0,0,0,0,0], 1⟩
  | 5 => ⟨[0,-1,-1,0,0,0,0,0,0,0], 1⟩
  | _ => Aff.zero

def kv (c : Nat) : Aff := var (3 + c)

/-- edge bits E = 1, F = 2, G = 4, K = 8; membership of the six cells -/
def mem : Nat → Nat
  | 0 => 3
  | 1 => 5
  | 2 => 6
  | 3 => 1
  | 4 => 2
  | 5 => 4
  | _ => 0

/-- `|K ∩ A|` for the anchor edge with bit `e` -/
def tr (e : Nat) : Aff :=
  Aff.sum (((List.range 6).filter (fun c => mem c &&& e != 0)).map kv)

/-- the two anchor edges through pair cell `c` -/
def edge1 : Nat → Nat
  | 0 => 1
  | 1 => 1
  | _ => 2
def edge2 : Nat → Nat
  | 0 => 2
  | 1 => 4
  | _ => 4

/-! ## multiplier certificates -/

/-- decode: bits 0-31 target multiplier; then 40-bit groups (8 bit row index, 32 bit multiplier) -/
def decodeAux : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | fuel + 1, y =>
    if y = 0 then []
    else (y % 256, y / 256 % 4294967296) :: decodeAux fuel (y / 1099511627776)

def decodeM (y : Nat) : Nat := y % 4294967296
def decodeL (y : Nat) : List (Nat × Nat) := decodeAux 64 (y / 4294967296)

def rowAt (rows : List Row) (i : Nat) : Row := rows.getD i ⟨⟨[], 0⟩, false⟩

def combine (rows : List Row) : List (Nat × Nat) → Aff × Nat
  | [] => (⟨[], 0⟩, 0)
  | (i, n) :: l =>
    let r := rowAt rows i
    let p := combine rows l
    (⟨vadd (vsmul n r.f.c) p.1.c, n * r.f.k + p.1.k⟩, if r.s then n + p.2 else p.2)

/-- certifies `tg ≤ 0` on the rows -/
def checkDual (rows : List Row) (y : Nat) (tg : Aff) : Bool :=
  let m := decodeM y
  let p := combine rows (decodeL y)
  decide (0 < m) && vzero (vadd p.1.c (vsmul (-(m : Int)) tg.c)) && decide ((m : Int) * tg.k ≤ p.1.k)

/-! ## closures -/

structure Class where
  m : Nat          -- membership mask
  mass : Aff
  present : Bool

structure Strat where
  cl : List Class
  full : Nat
  r : Nat

def sealedB (sl c : Nat) : Bool := decide (c < 3) && sl.testBit c

/-- the 13 regions of E, F, G, K -/
def regions (sl : Nat) : List Class :=
  (List.range 6).flatMap (fun c =>
      [⟨mem c ||| 8, kv c, !sealedB sl c⟩, ⟨mem c, (size c).sub (kv c), true⟩])
    ++ [⟨8, kv 6, true⟩]

def groupMass (sl keep mm : Nat) : Aff :=
  Aff.sum (((regions sl).filter (fun q => q.m &&& keep == mm)).map Class.mass)

def stratT (sl c : Nat) : Strat :=
  let a := edge1 c
  let b := edge2 c
  let keep := a ||| b ||| 8
  ⟨[a ||| b, a ||| 8, b ||| 8, a, b, 8].map (fun mm => ⟨mm, groupMass sl keep mm, true⟩), keep, 4⟩

def stratS : Strat :=
  ⟨(List.range 6).map (fun c => ⟨mem c, size c, true⟩), 7, 4⟩

/-- 0 = Q; 1,2,3 = T_X, T_Y, T_Z; anything else = static S -/
def strat (sl : Nat) : Nat → Strat
  | 0 => ⟨regions sl, 15, 3⟩
  | 1 => stratT sl 0
  | 2 => stratT sl 1
  | 3 => stratT sl 2
  | _ => stratS

def stratOK (sl : Nat) : Nat → Bool
  | 1 => sealedB sl 0
  | 2 => sealedB sl 1
  | 3 => sealedB sl 2
  | _ => true

def crossOK (a b : List Nat) : Bool :=
  !a.isEmpty && !b.isEmpty && a.all (fun L => b.all (fun M => L &&& M != 0))

def validAux (full : Nat) : List (Class × List Nat) → Bool
  | [] => true
  | p :: l =>
    (!p.1.present || (p.1.m != full &&
      l.all (fun q => !q.1.present || (p.1.m ||| q.1.m != full) || crossOK p.2 q.2)))
    && validAux full l

def lamSum (lam : List Int) (L : Nat) : Int :=
  match lam with
  | [] => 0
  | a :: l => (if L % 2 = 1 then a else 0) + lamSum l (L / 2)

def weight (lam : List Int) : List Nat → Int
  | [] => 0
  | L :: l => l.foldl (fun acc M => min acc (lamSum lam M)) (lamSum lam L)

def loadAff (cls : List (Class × List Nat)) (lam : List Int) : Aff :=
  Aff.sum (cls.map (fun p =>
    if p.1.present then Aff.smul (weight lam p.2) p.1.mass else Aff.zero))

/-! ## the points of the label simplex (their sufficiency is proved in `Lam.lean`) -/
def lamD3 : Int := 12

def lam3 : List (List Int) :=
  [[0, 0, 12],
   [0, 6, 6],
   [0, 12, 0],
   [3, 3, 6],
   [3, 6, 3],
   [4, 4, 4],
   [6, 0, 6],
   [6, 3, 3],
   [6, 6, 0],
   [12, 0, 0]]

def lamD4 : Int := 840

def lam4 : List (List Int) :=
  [[0, 0, 0, 840],
   [0, 0, 420, 420],
   [0, 0, 840, 0],
   [0, 210, 210, 420],
   [0, 210, 420, 210],
   [0, 280, 280, 280],
   [0, 420, 0, 420],
   [0, 420, 210, 210],
   [0, 420, 420, 0],
   [0, 840, 0, 0],
   [84, 168, 252, 336],
   [84, 168, 336, 252],
   [84, 252, 168, 336],
   [84, 252, 336, 168],
   [84, 336, 168, 252],
   [84, 336, 252, 168],
   [105, 105, 210, 420],
   [105, 105, 420, 210],
   [105, 210, 105, 420],
   [105, 210, 210, 315],
   [105, 210, 315, 210],
   [105, 210, 420, 105],
   [105, 315, 210, 210],
   [105, 420, 105, 210],
   [105, 420, 210, 105],
   [120, 120, 240, 360],
   [120, 120, 360, 240],
   [120, 240, 120, 360],
   [120, 240, 360, 120],
   [120, 360, 120, 240],
   [120, 360, 240, 120],
   [140, 140, 140, 420],
   [140, 140, 280, 280],
   [140, 140, 420, 140],
   [140, 280, 140, 280],
   [140, 280, 280, 140],
   [140, 420, 140, 140],
   [168, 84, 252, 336],
   [168, 84, 336, 252],
   [168, 168, 168, 336],
   [168, 168, 336, 168],
   [168, 252, 84, 336],
   [168, 252, 336, 84],
   [168, 336, 84, 252],
   [168, 336, 168, 168],
   [168, 336, 252, 84],
   [210, 0, 210, 420],
   [210, 0, 420, 210],
   [210, 105, 105, 420],
   [210, 105, 210, 315],
   [210, 105, 315, 210],
   [210, 105, 420, 105],
   [210, 210, 0, 420],
   [210, 210, 105, 315],
   [210, 210, 210, 210],
   [210, 210, 315, 105],
   [210, 210, 420, 0],
   [210, 315, 105, 210],
   [210, 315, 210, 105],
   [210, 420, 0, 210],
   [210, 420, 105, 105],
   [210, 420, 210, 0],
   [240, 120, 120, 360],
   [240, 120, 360, 120],
   [240, 360, 120, 120],
   [252, 84, 168, 336],
   [252, 84, 336, 168],
   [252, 168, 84, 336],
   [252, 168, 336, 84],
   [252, 336, 84, 168],
   [252, 336, 168, 84],
   [280, 0, 280, 280],
   [280, 140, 140, 280],
   [280, 140, 280, 140],
   [280, 280, 0, 280],
   [280, 280, 140, 140],
   [280, 280, 280, 0],
   [315, 105, 210, 210],
   [315, 210, 105, 210],
   [315, 210, 210, 105],
   [336, 84, 168, 252],
   [336, 84, 252, 168],
   [336, 168, 84, 252],
   [336, 168, 168, 168],
   [336, 168, 252, 84],
   [336, 252, 84, 168],
   [336, 252, 168, 84],
   [360, 120, 120, 240],
   [360, 120, 240, 120],
   [360, 240, 120, 120],
   [420, 0, 0, 420],
   [420, 0, 210, 210],
   [420, 0, 420, 0],
   [420, 105, 105, 210],
   [420, 105, 210, 105],
   [420, 140, 140, 140],
   [420, 210, 0, 210],
   [420, 210, 105, 105],
   [420, 210, 210, 0],
   [420, 420, 0, 0],
   [840, 0, 0, 0]]

def lamList (r : Nat) : List (List Int) := if r = 3 then lam3 else lam4
def lamD (r : Nat) : Int := if r = 3 then lamD3 else lamD4

/-! ## packed rows

An affine function is one natural number: 23 digits in base `2^96`.  Digits 0-10 hold the positive
parts of the constant and of the ten coefficients, digits 11-21 the negative parts, digit 22 counts
strict rows.  A list of rows is one natural number in base `2^2208`.  The kernel then checks each
certificate with a few operations on big natural numbers.
-/

/-- `2^96`, `2^1056`, `2^960`, `2^2112`, `2^2208` -/
def B1 : Nat := 2 ^ 96
def B10 : Nat := 2 ^ 960
def B11 : Nat := 2 ^ 1056
def B22 : Nat := 2 ^ 2112
def BW : Nat := 2 ^ 2208

def packP : List Int → Nat
  | [] => 0
  | x :: a => Nat.add x.toNat (Nat.mul B1 (packP a))
def packN : List Int → Nat
  | [] => 0
  | x :: a => Nat.add (Int.neg x).toNat (Nat.mul B1 (packN a))

/-- the number of an affine function -/
def Aff.enc (f : Aff) : Nat := Nat.add (packP (f.k :: f.c)) (Nat.mul B11 (packN (f.k :: f.c)))
def Row.enc (r : Row) : Nat := Nat.add r.f.enc (cond r.s B22 0)

def encRows : List Row → Nat
  | [] => 0
  | r :: l => Nat.add r.enc (Nat.mul BW (encRows l))

/-- coefficients at most `2^40` in absolute value, at most ten of them -/
def Aff.small (f : Aff) : Bool :=
  (f.k :: f.c).all (fun x => decide (x.natAbs ≤ 1099511627776)) && decide (f.c.length = 10)

/-- `coefficients = 0` -/
def coef0 (W : Nat) : Bool := Nat.beq (Nat.mod (Nat.div W B1) B10) (Nat.mod (Nat.div W (Nat.mul B11 B1)) B10)
def cP (W : Nat) : Nat := Nat.mod W B1
def cN (W : Nat) : Nat := Nat.mod (Nat.div W B11) B1

def offs : List Nat := (List.range 64).map (fun j => 2 ^ (32 + 40 * j))

def rowN (R i : Nat) : Nat := Nat.mod (Nat.div R (Nat.pow BW i)) BW
/-- `f i`, with `i` evaluated first, so that the kernel can reuse the value -/
def force (f : Nat → Nat) (i : Nat) : Nat := Nat.rec (f 0) (fun n _ => f (Nat.succ n)) i

/-- the combination encoded in `y` (40 bits per item: 8 bit row index, 32 bit multiplier) -/
def comb (R y : Nat) : List Nat → Nat
  | [] => 0
  | o :: os =>
    cond (Nat.beq (Nat.div y o) 0) 0
      (Nat.add (Nat.mul (Nat.mod (Nat.div y (Nat.mul o 256)) 4294967296)
        (force (rowN R) (Nat.mod (Nat.div y o) 256))) (comb R y os))

/-- certifies `value of V ≥ 0` on the rows `R` -/
def dualF (R y V : Nat) : Bool :=
  let W := Nat.add (comb R y offs) (Nat.mul (Nat.mod y 4294967296) V)
  and (Nat.blt 0 (Nat.mod y 4294967296)) (and (coef0 W) (Nat.ble (cN W) (cP W)))

def emptyF (R y : Nat) : Bool :=
  let W := comb R y offs
  and (coef0 W) (or (Nat.blt (cN W) (cP W)) (and (Nat.ble (cN W) (cP W)) (Nat.blt 0 (Nat.div W B22))))

/-! ## weights and load rows -/

/-- table of label sums, 10 bits per label -/
def tabOf (r : Nat) (lam : List Int) : Nat :=
  (List.range (2 ^ r)).foldr (fun L a => (lamSum lam L).toNat + 1024 * a) 0

def tabs (r : Nat) : List Nat := (lamList r).map (tabOf r)

/-- weight of a label, and the least weight of a list of labels -/
def dig (tab L : Nat) : Nat := Nat.mod (Nat.div tab (Nat.pow 1024 L)) 1024
def wtA (tab : Nat) : Nat → List Nat → Nat
  | a, [] => a
  | a, o :: l => Nat.sub a (Nat.sub a (wtA tab (dig tab o) l))
def wtF (tab : Nat) : List Nat → Nat
  | [] => 0
  | o :: l => wtA tab (dig tab o) l

/-- encoded `87 D - 100 load` -/
def negT (d tab : Nat) : List (Class × List Nat) → Nat
  | [] => d
  | c :: l => Nat.add (cond c.1.present (Nat.mul (wtF tab c.2) (Aff.smul (-100) c.1.mass).enc) 0) (negT d tab l)

/-! ## the certificate tree -/

/-- `dup`: the load row equals an earlier one that has a child -/
inductive Tree where
  | empty (y : Nat)
  | node (s : Nat) (pat : List (List Nat)) (es : List Tree)
  | dual (y : Nat)
  | dup

def patOK (S : Strat) (pat : List (List Nat)) : Bool :=
  decide (pat.length = S.cl.length) &&
  pat.all (fun ls => ls.all (fun L => Nat.blt 0 L && Nat.blt L (2 ^ S.r))) &&
  S.cl.all (fun q => (Aff.smul (-100) q.mass).small) && validAux S.full (S.cl.zip pat)

/-- add the strict row `V < 0` as row number `cnt` -/
def addRow (R cnt V : Nat) : Nat := Nat.add R (Nat.mul (Nat.pow BW cnt) (Nat.add V B22))

def entries (w : Nat → Nat → Tree → Bool) (R cnt d : Nat) (l : List (Class × List Nat)) :
    List Nat → List Tree → List Nat → Bool
  | [], [], _ => true
  | t :: ts, .dual y :: es, seen => dualF R y (negT d t l) && entries w R cnt d l ts es seen
  | t :: ts, .dup :: es, seen => seen.any (Nat.beq (negT d t l)) && entries w R cnt d l ts es seen
  | t :: ts, e :: es, seen =>
    w (addRow R cnt (negT d t l)) (cnt + 1) e && entries w R cnt d l ts es (negT d t l :: seen)
  | _, _, _ => false

def dOf (r : Nat) : Nat := if r = 3 then 1044 else 73080

/-- the tree refutes the `cnt` rows packed in `R` -/
def walk (sl : Nat) (ok : Nat → Bool) : Nat → Nat → Nat → Tree → Bool
  | n + 1, R, cnt, .node s pat es =>
    ok s && patOK (strat sl s) pat &&
      entries (walk sl ok n) R cnt (dOf (strat sl s).r) ((strat sl s).cl.zip pat) (tabs (strat sl s).r) es []
  | _ + 1, R, _, .empty y => emptyF R y
  | _, _, _, _ => false

/-! ## leaves -/

/-- a cut `h0 x + h1 y + h2 z ≤ c` -/
structure Cut where
  h0 : Int
  h1 : Int
  h2 : Int
  c : Int

def Cut.row (q : Cut) : Row := le ⟨[q.h0, q.h1, q.h2,0,0,0,0,0,0,0], -q.c⟩
def Cut.neg (q : Cut) : Cut := ⟨-q.h0, -q.h1, -q.h2, -q.c⟩

/-- the profile region, the root box `[0,1] x [0,1/2] x [0,1/2]`, and the cuts -/
def profRows (cuts : List Cut) : List Row :=
  [ le ⟨[-1,1,0,0,0,0,0,0,0,0], 0⟩,
    le ⟨[0,-1,1,0,0,0,0,0,0,0], 0⟩,
    le ⟨[0,0,-1,0,0,0,0,0,0,0], 0⟩,
    le ⟨[1,1,0,0,0,0,0,0,0,0], -1⟩,
    le ⟨[50,50,50,0,0,0,0,0,0,0], -63⟩,
    le ⟨[-1,0,0,0,0,0,0,0,0,0], 0⟩,
    le ⟨[1,0,0,0,0,0,0,0,0,0], -1⟩,
    le ⟨[0,-1,0,0,0,0,0,0,0,0], 0⟩,
    le ⟨[0,2,0,0,0,0,0,0,0,0], -1⟩,
    le ⟨[0,0,-1,0,0,0,0,0,0,0], 0⟩,
    le ⟨[0,0,2,0,0,0,0,0,0,0], -1⟩ ] ++ cuts.map Cut.row

/-- an affine request: `Dp * d_c = a + b0 x + b1 y + b2 z` -/
structure Req where
  a : Int
  b0 : Int
  b1 : Int
  b2 : Int

structure Plan where
  sl : Nat                  -- sealed pair cells (bit mask)
  dp : Nat                  -- common denominator
  req : List Req            -- six entries (ignored on sealed cells)

def reqAff (P : Plan) (c : Nat) : Aff :=
  if sealedB P.sl c then Aff.smul P.dp (size c)
  else
    let q := P.req.getD c ⟨0,0,0,0⟩
    ⟨[q.b0, q.b1, q.b2,0,0,0,0,0,0,0], q.a⟩

def baseRows (P : Plan) : List Row :=
  (List.range 7).map (fun c => le (Aff.smul (-1) (kv c)))
  ++ (List.range 6).map (fun c => le ((Aff.smul P.dp ((kv c).sub (size c))).add (reqAff P c)))
  ++ (let tot := Aff.sum ((List.range 7).map kv)
      [le (tot.add (cst (-1))), le ((cst 1).sub tot)])
  ++ ((List.range 3).filter (sealedB P.sl)).map (fun c =>
        le ((Aff.smul 50 (Aff.sum [size c, tr (edge1 c), tr (edge2 c)])).add (cst (-63))))

def weightW (c : Nat) : Nat → Aff
  | 0 => size c
  | 1 => tr (edge1 c)
  | _ => tr (edge2 c)

/-- `8 x + y ≤ 8 w_i + w_j` -/
def potRow (c : Nat) (ij : Nat × Nat) : Row :=
  le ((((Aff.smul 8 (var 0)).add (var 1)).sub (Aff.smul 8 (weightW c ij.1))).sub (weightW c ij.2))

def pairs : List (Nat × Nat) := [(0,1), (0,2), (1,0), (1,2), (2,0), (2,1)]

def branches : List Nat → List (List Row)
  | [] => [[]]
  | c :: cs => pairs.flatMap (fun ij => (branches cs).map (fun rs => potRow c ij :: rs))

def checkValidAux (rows : List Row) : List Aff → List Nat → Bool
  | [], [] => true
  | tg :: tgs, y :: ys => checkDual rows y tg && checkValidAux rows tgs ys
  | _, _ => false

def validTargets (P : Plan) : List Aff :=
  ((List.range 6).filter (fun c => !sealedB P.sl c)).flatMap (fun c =>
    [Aff.smul (-1) (reqAff P c), (reqAff P c).sub (Aff.smul P.dp (size c))])
  ++ [(Aff.smul 100 (Aff.sum ((List.range 6).map (reqAff P)))).add (cst (-87 * (P.dp : Int)))]

def smallRows (l : List Row) : Bool := l.all (fun r => r.f.small)

def checkRoots (w : Nat → Nat → Tree → Bool) (R c : Nat) : List (List Row) → List Tree → Bool
  | [], [] => true
  | br :: brs, t :: ts =>
    smallRows br && w (Nat.add R (Nat.mul (Nat.pow BW c) (encRows br))) (c + br.length) t &&
      checkRoots w R c brs ts
  | _, _ => false

inductive Leaf where
  | static (t : Tree)
  | plan (P : Plan) (valid : List Nat) (roots : List Tree)

def fuel : Nat := 40

def isStatic (s : Nat) : Bool := s == 4

def checkLeaf (cuts : List Cut) : Leaf → Bool
  | .static t => smallRows (profRows cuts) &&
    walk 0 isStatic fuel (encRows (profRows cuts)) (profRows cuts).length t
  | .plan P valid roots =>
    decide (0 < P.dp) && checkValidAux (profRows cuts) (validTargets P) valid &&
    smallRows (profRows cuts ++ baseRows P) &&
    checkRoots (walk P.sl (stratOK P.sl) fuel) (encRows (profRows cuts ++ baseRows P))
      (profRows cuts ++ baseRows P).length
      (branches ((List.range 3).filter (sealedB P.sl))) roots

end Cert087
