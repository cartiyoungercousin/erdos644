/-!
# The certificate format and its checker (core Lean only)

Points of `A ∪ B₁ ∪ B₂` are sorted into six classes by membership in the three anchors, coded as
`4·[x∈A] + 2·[x∈B₁] + [x∈B₂]`, so the classes are `1,…,6` (class `7` is empty by construction).
A label is a subset of the six static blocks, coded as a bitmask `< 64`.

A `Simp` describes one simplex of a triangulation of the parameter region
`(b, y, z) = (|A∩B₁|, |A∩B₂|, |(B₁∩B₂)∖A|)`, in units of `k/8`: the cell `(b₀, j, l)` and one of the
six orders `p`, together with, for every (class, label) used, its mass at the four vertices in
units of `k/48`.
-/

namespace Nine

/-- One part: class `c`, label `S`, and its mass (units `k/48`) at the four vertices. -/
structure Entry where
  c : Nat
  S : Nat
  w0 : Nat
  w1 : Nat
  w2 : Nat
  w3 : Nat

/-- One simplex with its parts. -/
structure Simp where
  b0 : Nat
  j : Nat
  l : Nat
  p : Nat
  es : List Entry

/-- `1` if the `b`-coordinate has already been incremented at vertex `t`, else `0`. Orders `p`:
`0 = b,y,z`, `1 = b,z,y`, `2 = y,b,z`, `3 = y,z,b`, `4 = z,b,y`, `5 = z,y,b`. -/
def db (p t : Nat) : Nat :=
  match p with
  | 0 => if 1 ≤ t then 1 else 0
  | 1 => if 1 ≤ t then 1 else 0
  | 2 => if 2 ≤ t then 1 else 0
  | 3 => if 3 ≤ t then 1 else 0
  | 4 => if 2 ≤ t then 1 else 0
  | _ => if 3 ≤ t then 1 else 0

/-- `0` if the `y`-coordinate has already been decremented at vertex `t`, else `1`. -/
def dy (p t : Nat) : Nat :=
  match p with
  | 0 => if 2 ≤ t then 0 else 1
  | 1 => if 3 ≤ t then 0 else 1
  | 2 => if 1 ≤ t then 0 else 1
  | 3 => if 1 ≤ t then 0 else 1
  | 4 => if 3 ≤ t then 0 else 1
  | _ => if 2 ≤ t then 0 else 1

/-- `1` if the `z`-coordinate has already been incremented at vertex `t`, else `0`. -/
def dz (p t : Nat) : Nat :=
  match p with
  | 0 => if 3 ≤ t then 1 else 0
  | 1 => if 2 ≤ t then 1 else 0
  | 2 => if 3 ≤ t then 1 else 0
  | 3 => if 2 ≤ t then 1 else 0
  | 4 => if 1 ≤ t then 1 else 0
  | _ => if 1 ≤ t then 1 else 0

/-- Mass of an entry at vertex `t`. -/
def Entry.w (e : Entry) (t : Nat) : Nat :=
  match t with
  | 0 => e.w0
  | 1 => e.w1
  | 2 => e.w2
  | _ => e.w3

/-- Total of `f` over the entries satisfying `P`. -/
def sumIf (P : Entry → Bool) (f : Entry → Nat) : List Entry → Nat
  | [] => 0
  | e :: es => (if P e then f e else 0) + sumIf P f es

/-- Total mass of class `c` at vertex `t`. -/
def cls (es : List Entry) (c t : Nat) : Nat := sumIf (fun e => e.c == c) (fun e => e.w t) es

/-- The six class masses at vertex `t` are the right ones (written without subtraction). -/
def massOK (s : Simp) (t : Nat) : Bool :=
  let b := s.b0 + db s.p t
  let y := s.j + dy s.p t
  let z := s.l + dz s.p t
  cls s.es 6 t == 6 * b && cls s.es 5 t == 6 * y && cls s.es 3 t == 6 * z &&
  cls s.es 4 t + 6 * b + 6 * y == 48 && cls s.es 2 t + 6 * b + 6 * z == 48 &&
  cls s.es 1 t + 6 * y + 6 * z == 48

/-- Block `i` has mass at most `36/48 = 3/4` at vertex `t`. -/
def loadOK (s : Simp) (i t : Nat) : Bool :=
  Nat.ble (sumIf (fun e => e.S.testBit i) (fun e => e.w t) s.es) 36

/-- Block `i` consists of at most 18 parts. -/
def countOK (s : Simp) (i : Nat) : Bool :=
  Nat.ble (sumIf (fun e => e.S.testBit i) (fun _ => 1) s.es) 18

/-- Parts of complementary classes have a common block. -/
def crossOK (s : Simp) : Bool :=
  s.es.all fun e => s.es.all fun f => !(e.c ||| f.c == 7) || !(e.S &&& f.S == 0)

/-- The full check of one simplex. -/
def Simp.ok (s : Simp) : Bool :=
  [0, 1, 2, 3].all (massOK s) &&
  [0, 1, 2, 3, 4, 5].all (fun i => countOK s i && [0, 1, 2, 3].all (loadOK s i)) &&
  s.es.all (fun e => Nat.blt e.S 64) && crossOK s

/-- `x₁` in units of `k/8`: `3` on the first slab `b < 1/8`, and `2` afterwards. -/
def x1 (b0 : Nat) : Nat := if b0 = 0 then 3 else 2

/-- The simplex `(b₀, j, l, p)` lies in the parameter region. -/
def inside (b0 j l p : Nat) : Bool :=
  Nat.ble (b0 + j + 1 + (if p = 0 ∨ p = 1 ∨ p = 4 then 1 else 0) + x1 b0) 8 &&
  Nat.ble (l + 1) (2 + x1 b0) &&
  Nat.ble (j + 1 + l + (if p = 1 ∨ p = 4 ∨ p = 5 then 1 else 0)) 8

def key (b0 j l p : Nat) : Nat := 512 * b0 + 64 * j + 8 * l + p

def Simp.key (s : Simp) : Nat := Nine.key s.b0 s.j s.l s.p

end Nine
