/-!
# The certificate checker (pure computation)

A linear form over the variables is packed into two natural numbers (positive and negative
coefficients, 128 bits per variable); the coefficient of `k` and the constant are kept apart.

Compared with the checker of the 156.9 proof there is one more node, `up` (the upper gap): a pair of members
meets in at most `2k - T - 2y` points or in at least `(4T - 2k) / 3`.  This rule, and the four requests R, N, D
and O that the certificate for this budget uses, are due to L. Lopez Sanz (direction) and OpenAI Codex
(repository `erdos-644-adaptive`, sixth note).
-/

namespace Cand

def KMIN : Nat := 1000000000000
def DELTA : Nat := 1000000
def ETAD : Nat := 187000
def NVMAX : Nat := 256

/-- linear form `p - n` (packed) `+ kc * k + c`; `bd` bounds every packed digit -/
structure Ex where
  p : Nat
  n : Nat
  kc : Int
  c : Int
  bd : Nat

namespace Ex
def zero : Ex := ⟨0, 0, 0, 0, 0⟩
def add (a b : Ex) : Ex := ⟨a.p + b.p, a.n + b.n, a.kc + b.kc, a.c + b.c, a.bd + b.bd⟩
def neg (a : Ex) : Ex := ⟨a.n, a.p, -a.kc, -a.c, a.bd⟩
def sub (a b : Ex) : Ex := a.add b.neg
def smul (m : Nat) (a : Ex) : Ex := ⟨m * a.p, m * a.n, (m : Int) * a.kc, (m : Int) * a.c, m * a.bd⟩
def var (j : Nat) : Ex := ⟨1 <<< (128 * j), 0, 0, 0, 1⟩
def K : Ex := ⟨0, 0, 1, 0, 0⟩
def const (c : Int) : Ex := ⟨0, 0, 0, c, 0⟩
def sum (l : List Ex) : Ex := l.foldr add zero
end Ex

/-- a linear form written out, as exported by the search -/
structure Lin where
  ts : List (Nat × Int)
  kc : Int
  c : Int

def termEx (t : Nat × Int) : Ex :=
  match t.2 with
  | .ofNat m => Ex.smul m (Ex.var t.1)
  | .negSucc m => (Ex.smul (m + 1) (Ex.var t.1)).neg

def Lin.ok (nv : Nat) (l : Lin) : Bool := l.ts.all (fun t => Nat.blt t.1 nv)

def Lin.ex (l : Lin) : Ex := (Ex.sum (l.ts.map termEx)).add ⟨0, 0, l.kc, l.c, 0⟩

/-! ## linear certificates -/

/-- add `mult * row` for the packed entries `(skip : 8 bits, mult : 104 bits)` -/
def combEs : Nat → List Ex → Nat → Ex → Ex
  | 0, _, _, acc => acc
  | fuel + 1, rows, es, acc =>
    if es == 0 then acc else
    match rows.drop (es % 256) with
    | [] => acc
    | r :: rs => combEs fuel rs (es >>> 112) (acc.add (r.smul ((es >>> 8) % (1 <<< 104))))

/-- add `mult * (k - v_j)` for the packed entries `(j : 12 bits, mult : 100 bits)` -/
def combBs : Nat → Nat → Ex → Ex
  | 0, _, acc => acc
  | fuel + 1, bs, acc =>
    if bs == 0 then acc else
    let j := bs % 4096
    let m := (bs >>> 12) % (1 <<< 100)
    combBs fuel (bs >>> 112)
      (if Nat.blt j NVMAX then acc.add ⟨0, m <<< (128 * j), m, 0, m⟩ else acc)

def guardN : Nat → Nat
  | 0 => 0
  | n + 1 => (guardN n <<< 128) ||| (1 <<< 127)

/-- the top bit of each of the fields -/
def guard : Nat := (((1 <<< (128 * NVMAX)) - 1) / ((1 <<< 128) - 1)) <<< 127

def closes (e : Ex) : Bool :=
  Nat.ble (e.bd + 1) (1 <<< 127) && Nat.ble e.p e.n && (((e.n - e.p) &&& guard) == 0)
    && decide (e.kc ≤ 0) && decide (e.kc * (KMIN : Int) + e.c < 0)

def refutes (rows : List Ex) (es bs : Nat) : Bool :=
  closes (combEs 256 rows es (combBs 256 bs Ex.zero))

/-! ## forcing: hand literal values to the continuation

The kernel evaluates lazily. These functions put numerals into normal form before a state is used many times;
each of them equals plain application (`forceN_eq` and so on in `Cand.Fast`). -/

def forceN (n : Nat) (k : Nat → Bool) : Bool :=
  match n with
  | 0 => k 0
  | m + 1 => k (m + 1)

def forceI (i : Int) (k : Int → Bool) : Bool :=
  match i with
  | .ofNat n => forceN n fun n => k (.ofNat n)
  | .negSucc n => forceN n fun n => k (.negSucc n)

def forceEx (e : Ex) (k : Ex → Bool) : Bool :=
  forceN e.p fun p => forceN e.n fun n => forceI e.kc fun kc => forceI e.c fun c => forceN e.bd fun bd =>
    k ⟨p, n, kc, c, bd⟩

def forceL : List Ex → (List Ex → Bool) → Bool
  | [], k => k []
  | e :: l, k => forceEx e fun e => forceL l fun l => k (e :: l)

def forceA : List (Nat × Ex) → (List (Nat × Ex) → Bool) → Bool
  | [], k => k []
  | a :: l, k => forceN a.1 fun s => forceEx a.2 fun e => forceA l fun l => k ((s, e) :: l)

/-! ## the tree -/

structure Item where
  sigs : List Nat
  /-- `none`: the whole group is avoided; `some (num, d, tau)`: `num / d` points of it -/
  part : Option (Lin × Nat × Nat)

mutual
inductive Cert where
  | leaf (es bs : Nat)
  | split (e : Lin) (a b : Cert)
  | proj (ci mask : Nat) (c : Cert)
  | req (ci : Nat) (keep : Bool) (items : List Item) (L beta : Nat) (obls : List (Nat × Nat)) (c : Cert)
  | gap (ci a b : Nat) (c0 c1 : Cert)
  /-- upper gap (L. Lopez Sanz / OpenAI Codex) -/
  | up (ci a b : Nat) (c0 c1 : Cert)
  | tri (ci a b c : Nat) (c0 c1 c2 c3 c4 c5 : Cert)
  | cov (ci : Nat) (ms : List Nat) (pid : Nat) (cs : Certs)
  /-- a cut point: the subtree here is checked separately (`check` rejects it) -/
  | hole
inductive Certs where
  | nil
  | cons (c : Cert) (cs : Certs)
end

structure Clq where
  mem : Nat
  atoms : List (Nat × Ex)

structure St where
  nm : Nat
  nv : Nat
  cls : List Clq
  rows : List Ex

/-! ## cover patterns -/

inductive VT where
  | leaf (choice : List Nat) (decs : List (Nat × List (Nat × Nat)))
  | node (ty i j : Nat) (l r : VT)

structure Pat where
  s : Nat
  nb : Nat
  opts : List (List Nat)
  /-- the vertices used as alternatives -/
  verts : List (List Nat)
  /-- further vertices, each with the index of a vertex in `verts` that dominates it -/
  dverts : List (List Nat × Nat)
  tree : VT

def bval (nb : Nat) (g : List Nat) (o : Nat) : Nat :=
  ((List.range nb).map (fun i => if o.testBit i then g.getD i 0 else 0)).sum

def mval (nb : Nat) (g : List Nat) : List Nat → Nat
  | [] => 0
  | [o] => bval nb g o
  | o :: o' :: os => min (bval nb g o) (mval nb g (o' :: os))

def vsum (nb : Nat) (v : List Nat) : Nat := bval nb v ((1 <<< nb) - 1)

def Pat.allV (P : Pat) : List (List Nat) := P.verts ++ P.dverts.map Prod.fst

def domOK (P : Pat) : Bool :=
  P.dverts.all (fun d =>
    let w := P.verts.getD d.2 []
    Nat.blt 0 (vsum P.nb w) &&
    (List.range (1 <<< P.s)).all (fun ty =>
      Nat.ble (mval P.nb d.1 (P.opts.getD ty []) * vsum P.nb w) (mval P.nb w (P.opts.getD ty []) * vsum P.nb d.1)))

def vadd (nb : Nat) (a b : List Nat) : List Nat := (List.range nb).map (fun i => a.getD i 0 + b.getD i 0)
def vsmul (nb : Nat) (m : Nat) (a : List Nat) : List Nat := (List.range nb).map (fun i => m * a.getD i 0)
def vzero (nb : Nat) : List Nat := (List.range nb).map (fun _ => 0)
def vunit (nb i : Nat) : List Nat := (List.range nb).map (fun j => if i == j then 1 else 0)
def veq (nb : Nat) (a b : List Nat) : Bool := (List.range nb).all (fun i => a.getD i 0 == b.getD i 0)

/-- at `v`, the chosen option of every type is a cheapest one -/
def minAt (P : Pat) (choice : List Nat) (v : List Nat) : Bool :=
  (List.range (1 <<< P.s)).all (fun ty =>
    let os := P.opts.getD ty []
    os.isEmpty || (Nat.blt (choice.getD ty 0) os.length &&
      Nat.ble (bval P.nb v (os.getD (choice.getD ty 0) 0)) (mval P.nb v os)))

def decOK (P : Pat) (choice : List Nat) (g : List Nat) (dec : Nat × List (Nat × Nat)) : Bool :=
  Nat.blt 0 dec.1 &&
  veq P.nb (vsmul P.nb dec.1 g)
    (dec.2.foldr (fun t acc => vadd P.nb (vsmul P.nb t.2 (P.allV.getD t.1 [])) acc) (vzero P.nb)) &&
  dec.2.all (fun t => Nat.blt t.1 P.allV.length && minAt P choice (P.allV.getD t.1 []))

def decsOK (P : Pat) (choice : List Nat) : List (List Nat) → List (Nat × List (Nat × Nat)) → Bool
  | [], [] => true
  | g :: gs, d :: ds => decOK P choice g d && decsOK P choice gs ds
  | _, _ => false

def combos (nb oi oj : Nat) (pos neg : List (List Nat)) : List (List Nat) :=
  pos.flatMap (fun p => neg.map (fun q =>
    vadd nb (vsmul nb (bval nb p oi - bval nb p oj) q) (vsmul nb (bval nb q oj - bval nb q oi) p)))

/-- every point of the cone over `gens` is handled by the tree -/
def vtOK (P : Pat) : List (List Nat) → VT → Bool
  | gens, .leaf choice decs => minAt P choice (vzero P.nb) && decsOK P choice gens decs
  | gens, .node ty i j l r =>
    let oi := (P.opts.getD ty []).getD i 0
    let oj := (P.opts.getD ty []).getD j 0
    let pos := gens.filter (fun g => Nat.blt (bval P.nb g oj) (bval P.nb g oi))
    let neg := gens.filter (fun g => Nat.blt (bval P.nb g oi) (bval P.nb g oj))
    let cs := combos P.nb oi oj pos neg
    vtOK P (gens.filter (fun g => Nat.ble (bval P.nb g oi) (bval P.nb g oj)) ++ cs) l &&
    vtOK P (gens.filter (fun g => Nat.ble (bval P.nb g oj) (bval P.nb g oi)) ++ cs) r

def patOK (P : Pat) : Bool :=
  Nat.blt 0 P.s && (P.s + P.nb == 7) && (P.opts.length == 1 <<< P.s) &&
  P.opts.all (fun os => Nat.ble os.length 16 && os.all (fun o => Nat.blt o (1 <<< P.nb))) &&
  (List.range (1 <<< P.s)).all (fun a => (List.range (1 <<< P.s)).all (fun b =>
    ((a ||| b) != (1 <<< P.s) - 1) ||
    (P.opts.getD a []).all (fun x => (P.opts.getD b []).all (fun y => (x &&& y) != 0)))) &&
  domOK P && vtOK P ((List.range P.nb).map (vunit P.nb)) P.tree

/-! ## the node rules -/

def getA (atoms : List (Nat × Ex)) (m : Nat) : Ex :=
  match atoms.find? (fun a => a.1 == m) with
  | some a => a.2
  | none => Ex.zero

def hasA (atoms : List (Nat × Ex)) (m : Nat) : Bool := atoms.any (fun a => a.1 == m)

def gsize (atoms : List (Nat × Ex)) (sigs : List Nat) : Ex := Ex.sum (sigs.map (getA atoms))

def nodupB : List Nat → Bool
  | [] => true
  | a :: l => !(l.contains a) && nodupB l

/-- keeps the last occurrence of each element -/
def dd : List Nat → List Nat
  | [] => []
  | a :: l => if l.contains a then dd l else a :: dd l

def projAtoms (atoms : List (Nat × Ex)) (mask : Nat) : List (Nat × Ex) :=
  (dd ((atoms.map (fun a => a.1 &&& mask)).filter (fun m => m != 0))).map
    (fun m => (m, Ex.sum ((atoms.filter (fun a => (a.1 &&& mask) == m)).map Prod.snd)))

def inter (atoms : List (Nat × Ex)) (jm : Nat) : Ex :=
  Ex.sum ((atoms.filter (fun a => (a.1 &&& jm) == jm)).map Prod.snd)

/-! ### requests -/

def allSigs (items : List Item) : List Nat := items.flatMap (fun i => i.sigs)
def fullSigs (items : List Item) : List Nat :=
  items.flatMap (fun i => match i.part with | none => i.sigs | some _ => [])

def itemsOK (atoms : List (Nat × Ex)) (items : List Item) : Bool :=
  nodupB (allSigs items) && (allSigs items).all (hasA atoms)

def numsOK (nv L : Nat) (items : List Item) : Bool :=
  items.all (fun i => match i.part with
    | none => true
    | some (num, d, _) => num.ok nv && Nat.blt 0 d && (L % d == 0))

def taus : List Item → Nat
  | [] => 0
  | i :: l => (match i.part with | none => 0 | some (_, _, t) => t) + taus l

/-- what the budget leaves over, multiplied by `L` -/
def budgetEx (atoms : List (Nat × Ex)) (L : Nat) : List Item → Ex
  | [] => Ex.smul L (Ex.var 0)
  | i :: l =>
    (budgetEx atoms L l).sub
      (match i.part with
       | none => Ex.smul L (gsize atoms i.sigs)
       | some (num, d, _) => Ex.smul (L / d) num.ex)

/-- pairs `(E, margin)`: to be shown, `E ≥ -margin` -/
def itemObls (atoms : List (Nat × Ex)) (i : Item) : List (Ex × Nat) :=
  match i.part with
  | none => []
  | some (num, d, tau) => [(num.ex, d * tau), ((Ex.smul d (gsize atoms i.sigs)).sub num.ex, d * tau)]

def oblList (atoms : List (Nat × Ex)) (items : List Item) (L beta : Nat) : List (Ex × Nat) :=
  items.flatMap (itemObls atoms) ++ [(budgetEx atoms L items, L * beta)]

def checkObls (rows : List Ex) : List (Ex × Nat) → List (Nat × Nat) → Bool
  | [], [] => true
  | (E, marg) :: os, (es, bs) :: ls =>
    refutes (E.neg.sub (Ex.const ((marg + 1 : Nat) : Int)) :: rows) es bs && checkObls rows os ls
  | _, _ => false

structure Acc where
  nv : Nat
  atoms : List (Nat × Ex)
  rows : List Ex
  ws : List (Nat × Ex)

/-- split every atom by the new member (bit `bit`); fully avoided atoms are left alone -/
def splitAll (full : List Nat) (bit : Nat) : List (Nat × Ex) → Nat → Acc
  | [], nv => ⟨nv, [], [], []⟩
  | a :: l, nv =>
    if full.contains a.1 then
      let r := splitAll full bit l nv
      ⟨r.nv, a :: r.atoms, r.rows, r.ws⟩
    else
      let r := splitAll full bit l (nv + 1)
      ⟨r.nv, (a.1, a.2.sub (Ex.var nv)) :: (a.1 ||| bit, Ex.var nv) :: r.atoms,
        a.2.sub (Ex.var nv) :: r.rows, (a.1, Ex.var nv) :: r.ws⟩

def itemRow (atoms ws : List (Nat × Ex)) (rows : List Ex) (i : Item) : List Ex :=
  match i.part with
  | none => rows
  | some (num, d, tau) =>
    ((Ex.smul d ((gsize atoms i.sigs).sub (gsize ws i.sigs))).sub num.ex).add
      (Ex.const ((d * tau + d - 1 : Nat) : Int)) :: rows

/-- the state after the reply to a request made from clique `c` -/
def reqSt (st : St) (ci : Nat) (keep : Bool) (c : Clq) (items : List Item) : St :=
  let bit := 1 <<< st.nm
  let acc := splitAll (fullSigs items) bit c.atoms st.nv
  let out := Ex.K.sub (Ex.sum (acc.ws.map Prod.snd))
  let c2 : Clq := ⟨c.mem ||| bit, acc.atoms ++ [(bit, out)]⟩
  { nm := st.nm + 1, nv := acc.nv,
    cls := if keep then st.cls ++ [c2] else st.cls.set ci c2,
    rows := out :: items.foldl (itemRow c.atoms acc.ws) (acc.rows.foldl (fun l r => r :: l) st.rows) }

def reqOK (st : St) (c : Clq) (items : List Item) (L beta : Nat) (obls : List (Nat × Nat)) : Bool :=
  itemsOK c.atoms items && Nat.blt 0 L && numsOK st.nv L items && Nat.ble (beta + taus items) DELTA &&
  checkObls st.rows (oblList c.atoms items L beta) obls

/-! ### covers -/

def typeOf (sig : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => 2 * typeOf sig ms + (if sig.testBit m then 1 else 0)

def covRow (P : Pat) (ms : List Nat) (atoms : List (Nat × Ex)) (v : List Nat) : Ex :=
  (Ex.sum (atoms.map (fun a => Ex.smul (ETAD * mval P.nb v (P.opts.getD (typeOf a.1 ms) [])) a.2))).sub
    (Ex.smul (vsum P.nb v) ((Ex.smul ETAD (Ex.var 0)).add Ex.K))

/-- the set, as a bit mask, of the types that occur among the atoms -/
def present (ms : List Nat) (atoms : List (Nat × Ex)) : Nat :=
  atoms.foldr (fun a m => m ||| (1 <<< typeOf a.1 ms)) 0

/-- no atom lies in all the chosen members, and two atoms whose types together cover all of them both have
options; linear in the number of atoms -/
def covOK (c : Clq) (P : Pat) (ms : List Nat) : Bool :=
  (ms.length == P.s) && nodupB ms && ms.all (fun m => c.mem.testBit m) &&
  (let pr := present ms c.atoms
   (!pr.testBit ((1 <<< P.s) - 1)) &&
   (List.range (1 <<< P.s)).all (fun a => !pr.testBit a || !(P.opts.getD a []).isEmpty ||
     (List.range (1 <<< P.s)).all (fun b => !pr.testBit b || (a ||| b) != (1 <<< P.s) - 1)))

/-- add the size `e` to the group of type `t` -/
def insT (t : Nat) (e : Ex) : List (Nat × Ex) → List (Nat × Ex)
  | [] => [(t, e)]
  | g :: l => bif Nat.beq g.1 t then (g.1, g.2.add e) :: l else g :: insT t e l

/-- the atoms of a clique, added up by type -/
def groupT (ms : List Nat) (atoms : List (Nat × Ex)) : List (Nat × Ex) :=
  atoms.foldr (fun a gs => insT (typeOf a.1 ms) a.2 gs) []

/-- `covRow`, computed from the grouped atoms -/
def covRowG (P : Pat) (gs : List (Nat × Ex)) (v : List Nat) : Ex :=
  (Ex.sum (gs.map (fun g => Ex.smul (ETAD * mval P.nb v (P.opts.getD g.1 [])) g.2))).sub
    (Ex.smul (vsum P.nb v) ((Ex.smul ETAD (Ex.var 0)).add Ex.K))

/-! ### the checker -/

def St.add (st : St) (rs : List Ex) : St := { st with rows := rs.foldl (fun l r => r :: l) st.rows }

def gapE (c : Clq) (a b : Nat) : Ex := inter c.atoms (1 <<< a ||| 1 <<< b)

def gapRow0 (e : Ex) : Ex := ((Ex.smul 2 Ex.K).sub (Ex.smul 2 (Ex.var 0))).sub e
def yRow (e : Ex) : Ex := e.sub (Ex.var 3)
def xRow (e : Ex) : Ex := e.sub (Ex.var 2)
def bigRow (e : Ex) : Ex := ((Ex.smul 3 e).sub (Ex.smul 4 (Ex.var 0))).add (Ex.smul 2 Ex.K)

/-- upper gap, first alternative: `2k - T - 2y - e ≥ 0` -/
def upRow0 (e : Ex) : Ex := (((Ex.smul 2 Ex.K).sub (Ex.var 0)).sub (Ex.smul 2 (Ex.var 3))).sub e

def isBC (a b : Nat) : Bool := (a == 0 && b == 1) || (a == 1 && b == 0)

/-- the rows of the last three alternatives of a triple -/
def triAlts (a b c : Nat) (d0 d1 d2 : Ex) : List Ex × List Ex × List Ex :=
  if isBC a b then ([xRow d1], [xRow d2], [yRow d1, yRow d2])
  else if isBC a c then ([xRow d0], [xRow d2], [yRow d0, yRow d2])
  else if isBC b c then ([xRow d0], [xRow d1], [yRow d0, yRow d1])
  else ([yRow d0, yRow d1], [yRow d0, yRow d2], [yRow d1, yRow d2])

def triOK (c : Clq) (a b d : Nat) : Bool :=
  (a != b) && (a != d) && (b != d) && c.mem.testBit a && c.mem.testBit b && c.mem.testBit d &&
  c.atoms.all (fun x => (x.1 &&& (1 <<< a ||| 1 <<< b ||| 1 <<< d)) != (1 <<< a ||| 1 <<< b ||| 1 <<< d))

def gapOK (c : Clq) (a b : Nat) : Bool := (a != b) && c.mem.testBit a && c.mem.testBit b

def projOK (c : Clq) (mask : Nat) : Bool := ((mask &&& c.mem) == mask) && (mask != 0)

def pushF : List Ex → List Ex → (List Ex → Bool) → Bool
  | [], acc, k => k acc
  | r :: rs, acc, k => forceEx r fun r => pushF rs (r :: acc) k

/-- `k (st.add rs)`, with the new rows forced -/
def withRows (st : St) (rs : List Ex) (k : St → Bool) : Bool :=
  pushF rs st.rows fun rows => k ⟨st.nm, st.nv, st.cls, rows⟩

/-- `k (reqSt st ci keep c items)`, with the new data forced -/
def withReq (st : St) (ci : Nat) (keep : Bool) (c : Clq) (items : List Item) (k : St → Bool) : Bool :=
  forceN (1 <<< st.nm) fun bit =>
  let acc := splitAll (fullSigs items) bit c.atoms st.nv
  let out := Ex.K.sub (Ex.sum (acc.ws.map Prod.snd))
  forceN acc.nv fun nv =>
  forceA (acc.atoms ++ [(bit, out)]) fun atoms =>
  forceA acc.ws fun ws =>
  pushF acc.rows st.rows fun rows =>
  pushF (items.foldl (itemRow c.atoms ws) []).reverse rows fun rows =>
  forceEx out fun out =>
  let c2 : Clq := ⟨c.mem ||| bit, atoms⟩
  k ⟨st.nm + 1, nv, if keep then st.cls ++ [c2] else st.cls.set ci c2, out :: rows⟩

mutual
def check (pats : List Pat) : Cert → St → Bool
  | .leaf es bs, st => refutes st.rows es bs
  | .split e a b, st =>
    e.ok st.nv && withRows st [e.ex] (fun s => check pats a s) &&
      withRows st [e.ex.neg.sub (Ex.const 1)] (fun s => check pats b s)
  | .proj ci mask c, st =>
    match st.cls[ci]? with
    | none => false
    | some cl =>
      projOK cl mask && forceA (projAtoms cl.atoms mask) (fun atoms =>
        check pats c ⟨st.nm, st.nv, st.cls ++ [⟨mask, atoms⟩], st.rows⟩)
  | .req ci keep items L beta obls c, st =>
    match st.cls[ci]? with
    | none => false
    | some cl =>
      reqOK st cl items L beta obls &&
        withReq st ci keep cl items (fun s => Nat.ble s.nv NVMAX && check pats c s)
  | .gap ci a b c0 c1, st =>
    match st.cls[ci]? with
    | none => false
    | some cl =>
      gapOK cl a b && withRows st [gapRow0 (gapE cl a b)] (fun s => check pats c0 s) &&
        withRows st [yRow (gapE cl a b)] (fun s => check pats c1 s)
  | .up ci a b c0 c1, st =>
    match st.cls[ci]? with
    | none => false
    | some cl =>
      gapOK cl a b && withRows st [upRow0 (gapE cl a b)] (fun s => check pats c0 s) &&
        withRows st [bigRow (gapE cl a b)] (fun s => check pats c1 s)
  | .tri ci a b d c0 c1 c2 c3 c4 c5, st =>
    match st.cls[ci]? with
    | none => false
    | some cl =>
      let d0 := gapE cl a b
      let d1 := gapE cl a d
      let d2 := gapE cl b d
      let alts := triAlts a b d d0 d1 d2
      triOK cl a b d && withRows st [bigRow d0] (fun s => check pats c0 s) &&
        withRows st [bigRow d1] (fun s => check pats c1 s) &&
        withRows st [bigRow d2] (fun s => check pats c2 s) && withRows st alts.1 (fun s => check pats c3 s) &&
        withRows st alts.2.1 (fun s => check pats c4 s) && withRows st alts.2.2 (fun s => check pats c5 s)
  | .cov ci ms pid cs, st =>
    match st.cls[ci]?, pats[pid]? with
    | some cl, some P =>
      covOK cl P ms && forceA (groupT ms cl.atoms) (fun gs => checkL pats cs st (P.verts.map (covRowG P gs)))
    | _, _ => false
  | .hole, _ => false

def checkL (pats : List Pat) : Certs → St → List Ex → Bool
  | .nil, _, [] => true
  | .cons c cs, st, r :: rs => withRows st [r] (fun s => check pats c s) && checkL pats cs st rs
  | _, _, _ => false
end

/-! ## cutting the tree into pieces

`expandH` checks everything above the holes and returns the states at the holes, from left to right. -/

mutual
def expandH (pats : List Pat) : Cert → St → Bool × List St
  | .hole, st => (true, [st])
  | .leaf es bs, st => (refutes st.rows es bs, [])
  | .split e a b, st =>
    let ra := expandH pats a (st.add [e.ex])
    let rb := expandH pats b (st.add [e.ex.neg.sub (Ex.const 1)])
    (e.ok st.nv && ra.1 && rb.1, ra.2 ++ rb.2)
  | .proj ci mask c, st =>
    match st.cls[ci]? with
    | none => (false, [])
    | some cl =>
      let r := expandH pats c { st with cls := st.cls ++ [⟨mask, projAtoms cl.atoms mask⟩] }
      (projOK cl mask && r.1, r.2)
  | .req ci keep items L beta obls c, st =>
    match st.cls[ci]? with
    | none => (false, [])
    | some cl =>
      let r := expandH pats c (reqSt st ci keep cl items)
      (reqOK st cl items L beta obls && Nat.ble (reqSt st ci keep cl items).nv NVMAX && r.1, r.2)
  | .gap ci a b c0 c1, st =>
    match st.cls[ci]? with
    | none => (false, [])
    | some cl =>
      let r0 := expandH pats c0 (st.add [gapRow0 (gapE cl a b)])
      let r1 := expandH pats c1 (st.add [yRow (gapE cl a b)])
      (gapOK cl a b && r0.1 && r1.1, r0.2 ++ r1.2)
  | .up ci a b c0 c1, st =>
    match st.cls[ci]? with
    | none => (false, [])
    | some cl =>
      let r0 := expandH pats c0 (st.add [upRow0 (gapE cl a b)])
      let r1 := expandH pats c1 (st.add [bigRow (gapE cl a b)])
      (gapOK cl a b && r0.1 && r1.1, r0.2 ++ r1.2)
  | .tri ci a b d c0 c1 c2 c3 c4 c5, st =>
    match st.cls[ci]? with
    | none => (false, [])
    | some cl =>
      let d0 := gapE cl a b
      let d1 := gapE cl a d
      let d2 := gapE cl b d
      let alts := triAlts a b d d0 d1 d2
      let r0 := expandH pats c0 (st.add [bigRow d0])
      let r1 := expandH pats c1 (st.add [bigRow d1])
      let r2 := expandH pats c2 (st.add [bigRow d2])
      let r3 := expandH pats c3 (st.add alts.1)
      let r4 := expandH pats c4 (st.add alts.2.1)
      let r5 := expandH pats c5 (st.add alts.2.2)
      (triOK cl a b d && r0.1 && r1.1 && r2.1 && r3.1 && r4.1 && r5.1,
        r0.2 ++ r1.2 ++ r2.2 ++ r3.2 ++ r4.2 ++ r5.2)
  | .cov ci ms pid cs, st =>
    match st.cls[ci]?, pats[pid]? with
    | some cl, some P =>
      let r := expandHL pats cs st (P.verts.map (covRowG P (groupT ms cl.atoms)))
      (covOK cl P ms && r.1, r.2)
    | _, _ => (false, [])

def expandHL (pats : List Pat) : Certs → St → List Ex → Bool × List St
  | .nil, _, [] => (true, [])
  | .cons c cs, st, r :: rs =>
    let a := expandH pats c (st.add [r])
    let b := expandHL pats cs st rs
    (a.1 && b.1, a.2 ++ b.2)
  | _, _, _ => (false, [])
end

def forceC : List Clq → (List Clq → Bool) → Bool
  | [], k => k []
  | c :: l, k => forceA c.atoms fun a => forceC l fun l => k (⟨c.mem, a⟩ :: l)

/-- check a subtree from a state, after forcing the state -/
def checkSt (pats : List Pat) (c : Cert) (st : St) : Bool :=
  forceL st.rows fun rows => forceC st.cls fun cls => check pats c ⟨st.nm, st.nv, cls, rows⟩

/-- check consecutive subtrees from consecutive holes -/
def checkFrom (pats : List Pat) : List St → List Cert → Bool
  | _, [] => true
  | [], _ :: _ => false
  | st :: l, c :: cs => checkSt pats c st && checkFrom pats l cs

/-! ## the root state: `B`, `G` (middle), `E` are members 0, 1, 2; variables `T`=0, `x`=2, `y`=3, `z`=4 -/

/-- **The budget**, in units of `k / 187000`: the theorem is `τ ≤ ⌈BUDGET · k / 187000⌉ + C`.
The certificate works with `T = ⌊(BUDGET - 1) k / 187000⌋`; lowering it needs new data. -/
def BUDGET : Nat := 156700

def T1N : Nat := BUDGET - 1
def T1D : Nat := 187000

def rootAtoms : List (Nat × Ex) :=
  let x := Ex.var 2
  let y := Ex.var 3
  let z := Ex.var 4
  [(5, x), (3, y), (6, z), (1, (Ex.K.sub x).sub y), (2, (Ex.K.sub y).sub z), (4, (Ex.K.sub x).sub z)]

def rootRows : List Ex :=
  let T := Ex.var 0
  let x := Ex.var 2
  let y := Ex.var 3
  let z := Ex.var 4
  let K := Ex.K
  [ ((Ex.smul T1D T).sub (Ex.smul T1N K)).add (Ex.const (T1D : Int)),
    (Ex.smul T1N K).sub (Ex.smul T1D T),
    ((Ex.smul 2 y).sub (Ex.smul 2 T)).add K,
    x.sub y,
    (((Ex.smul 2 K).sub T).sub (Ex.smul 2 x)).sub y,
    (((x.add y).sub (Ex.smul 3 T)).add (Ex.smul 2 K)).sub z,
    (K.sub x).sub y ]

def root : St := St.add ⟨3, 5, [⟨7, rootAtoms⟩], []⟩ rootRows

end Cand
