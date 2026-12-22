import Cert087.Check
import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Push
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# The finitely many label weights suffice

For `r = 3, 4`: a linear function bounded on every listed point (`Check.lam3`, `Check.lam4`) of
the cell of `l` is bounded at `l`.  The cell of `l` is cut out by the sign conditions
`h . mu <= 0`, `h` in `{-1,0,1}^r`, that hold at `l`.  No analysis and no matrix theory is used.
-/

namespace Cert087

variable {r : ℕ}

/-! ## small sum lemmas -/

lemma mul_sumF {ι : Type*} (s : Finset ι) (c : ℚ) (f : ι → ℚ) :
    c * ∑ i ∈ s, f i = ∑ i ∈ s, c * f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, mul_add, ih]

lemma sumF_mul {ι : Type*} (s : Finset ι) (c : ℚ) (f : ι → ℚ) :
    (∑ i ∈ s, f i) * c = ∑ i ∈ s, f i * c := by
  rw [mul_comm, mul_sumF]; exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

lemma sumFin_succ {n : ℕ} (f : Fin (n+1) → ℚ) : ∑ i, f i = f 0 + ∑ i : Fin n, f i.succ := by
  rw [Fin.univ_succ, Finset.sum_cons, Finset.sum_map]
  rfl

lemma sumFin3 (f : Fin 3 → ℚ) : ∑ i, f i = f 0 + f 1 + f 2 := by
  simp [sumFin_succ, add_assoc]

/-- a vector given by its entries -/
def v3 (a b c : ℚ) : Fin 3 → ℚ := fun j => [a, b, c].getD j 0

lemma v3_0 (a b c : ℚ) : v3 a b c 0 = a := rfl
lemma v3_1 (a b c : ℚ) : v3 a b c 1 = b := rfl
lemma v3_2 (a b c : ℚ) : v3 a b c 2 = c := rfl

def dot (h μ : Fin r → ℚ) : ℚ := ∑ j, h j * μ j

lemma dot_line (h μ v : Fin r → ℚ) (s : ℚ) :
    dot h (fun j => μ j + s * v j) = dot h μ + s * dot h v := by
  unfold dot
  rw [mul_sumF, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun j _ => by ring)

lemma dot_sub (h μ ν : Fin r → ℚ) : dot h (fun j => μ j - ν j) = dot h μ - dot h ν := by
  have := dot_line h μ ν (-1)
  have e : (fun j => μ j + -1 * ν j) = (fun j => μ j - ν j) := by funext j; ring
  rw [e] at this; rw [this]; ring

def dotR (h : Fin r → ℤ) (μ : Fin r → ℚ) : ℚ := dot (fun j => (h j : ℚ)) μ

def InP (Z : Finset (Fin r → ℤ)) (μ : Fin r → ℚ) : Prop :=
  (∑ j, μ j) = 1 ∧ ∀ h ∈ Z, dotR h μ ≤ 0

lemma dotR_single (j : Fin r) (μ : Fin r → ℚ) : dotR (Pi.single j (-1)) μ = -μ j := by
  unfold dotR dot
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi; simp [Pi.single_eq_of_ne hi]
  · simp

lemma exists_min_on {ι : Type*} (s : Finset ι) (f : ι → ℚ) (hs : s.Nonempty) :
    ∃ x ∈ s, ∀ y ∈ s, f x ≤ f y := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a s _ ih =>
    by_cases h : s.Nonempty
    · obtain ⟨x, hx, hmin⟩ := ih h
      by_cases hax : f a ≤ f x
      · refine ⟨a, Finset.mem_insert_self _ _, fun y hy => ?_⟩
        rcases Finset.mem_insert.1 hy with rfl | hy
        · exact le_rfl
        · exact hax.trans (hmin y hy)
      · refine ⟨x, Finset.mem_insert_of_mem hx, fun y hy => ?_⟩
        rcases Finset.mem_insert.1 hy with rfl | hy
        · exact (not_le.1 hax).le
        · exact hmin y hy
    · refine ⟨a, Finset.mem_insert_self _ _, fun y hy => ?_⟩
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact le_rfl
      · exact absurd ⟨y, hy⟩ h

/-- Move along a direction that keeps the active conditions until a new one becomes active. -/
lemma push_dir (Z : Finset (Fin r → ℤ)) (hneg : ∀ j : Fin r, Pi.single j (-1) ∈ Z)
    (μ v : Fin r → ℚ) (hμ : InP Z μ) (hv0 : ∑ j, v j = 0) (hv : v ≠ 0)
    (hact : ∀ h ∈ Z, dotR h μ = 0 → dotR h v = 0) :
    ∃ s : ℚ, 0 < s ∧ InP Z (fun j => μ j + s * v j) ∧
      (Z.filter (fun h => dotR h (fun j => μ j + s * v j) ≠ 0)).card <
        (Z.filter (fun h => dotR h μ ≠ 0)).card := by
  classical
  have hex : ∃ j, v j < 0 := by
    by_contra hc
    push Not at hc
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hc j)).1 hv0
    exact hv (funext fun j => h0 j (Finset.mem_univ j))
  have line : ∀ (h : Fin r → ℤ) (s : ℚ),
      dotR h (fun j => μ j + s * v j) = dotR h μ + s * dotR h v := fun h s => dot_line _ _ _ _
  set I := Z.filter (fun h => 0 < dotR h v) with hI
  have hIne : I.Nonempty := by
    obtain ⟨j, hj⟩ := hex
    exact ⟨Pi.single j (-1), Finset.mem_filter.2 ⟨hneg j, by rw [dotR_single]; linarith⟩⟩
  obtain ⟨h₀, h₀I, hmin⟩ := exists_min_on I (fun h => -dotR h μ / dotR h v) hIne
  have h₀Z := (Finset.mem_filter.1 h₀I).1
  have h₀v := (Finset.mem_filter.1 h₀I).2
  have h₀μ : dotR h₀ μ < 0 := by
    rcases lt_or_eq_of_le (hμ.2 h₀ h₀Z) with h | h
    · exact h
    · have := hact h₀ h₀Z h; linarith
  set s := -dotR h₀ μ / dotR h₀ v with hs
  have spos : 0 < s := by rw [hs]; exact div_pos (by linarith) h₀v
  refine ⟨s, spos, ⟨?_, ?_⟩, ?_⟩
  · rw [Finset.sum_add_distrib, ← mul_sumF, hv0, hμ.1]; ring
  · intro h hh
    rw [line]
    by_cases hpos : 0 < dotR h v
    · have := hmin h (Finset.mem_filter.2 ⟨hh, hpos⟩)
      rw [le_div_iff₀ hpos] at this
      linarith
    · have h1 := hμ.2 h hh
      have h2 : s * dotR h v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos spos.le (not_lt.1 hpos)
      linarith
  · apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨h₀, Finset.mem_filter.2 ⟨h₀Z, h₀μ.ne⟩, fun hc => ?_⟩
      have := (Finset.mem_filter.1 hc).2
      apply this
      rw [line, hs, div_mul_cancel₀ _ h₀v.ne']
      ring
    · intro h hh
      obtain ⟨hhZ, hne⟩ := Finset.mem_filter.1 hh
      refine Finset.mem_filter.2 ⟨hhZ, fun h0 => hne ?_⟩
      rw [line, h0, hact h hhZ h0]; ring

/-- A linear function bounded at every point of `P` where the active conditions pin the point
down is bounded on `P`. -/
theorem vertex_bound (Z : Finset (Fin r → ℤ)) (hneg : ∀ j : Fin r, Pi.single j (-1) ∈ Z)
    (g : Fin r → ℚ) (B : ℚ)
    (hV : ∀ μ, InP Z μ →
      (∀ v : Fin r → ℚ, ∑ j, v j = 0 → (∀ h ∈ Z, dotR h μ = 0 → dotR h v = 0) → v = 0) →
      dot g μ ≤ B)
    (μ : Fin r → ℚ) (hμ : InP Z μ) : dot g μ ≤ B := by
  classical
  induction hn : (Z.filter (fun h => dotR h μ ≠ 0)).card using Nat.strong_induction_on
    generalizing μ with
  | _ n ih =>
    by_cases hrig : ∀ v : Fin r → ℚ, ∑ j, v j = 0 → (∀ h ∈ Z, dotR h μ = 0 → dotR h v = 0) → v = 0
    · exact hV μ hμ hrig
    · push Not at hrig
      obtain ⟨v, hv0, hact, hv⟩ := hrig
      obtain ⟨s, spos, hs, cs⟩ := push_dir Z hneg μ v hμ hv0 hv hact
      obtain ⟨t, tpos, ht, ct⟩ := push_dir Z hneg μ (fun j => -v j) hμ
        (by
          have : (∑ j, -v j) = -∑ j, v j := Finset.sum_neg_distrib _
          rw [this, hv0, neg_zero])
        (fun h => hv (funext fun j => by
          have := congrFun h j
          simpa using this))
        (fun h hh h0 => by
          have := hact h hh h0
          have e : dotR h (fun j => -v j) = -dotR h v := by
            unfold dotR dot
            rw [← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl (fun _ _ => by ring)
          rw [e, this, neg_zero])
      have m1 := ih _ (hn ▸ cs) _ hs rfl
      have m2 := ih _ (hn ▸ ct) _ ht rfl
      rw [dot_line] at m1 m2
      have e : dot g (fun j => -v j) = -dot g v := by
        unfold dot
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl (fun _ _ => by ring)
      rw [e] at m2
      have hst : (0:ℚ) < s + t := by linarith
      have key : (s + t) * dot g μ ≤ (s + t) * B := by
        have a := mul_le_mul_of_nonneg_left m1 tpos.le
        have b := mul_le_mul_of_nonneg_left m2 spos.le
        linarith [show t * (dot g μ + s * dot g v) + s * (dot g μ + t * -dot g v)
          = (s + t) * dot g μ by ring, show t * B + s * B = (s + t) * B by ring]
      exact le_of_mul_le_mul_left key hst

/-! ## the vertices are among the listed points -/

def vecL (r : ℕ) (D : ℤ) (n : List ℤ) : Fin r → ℚ := fun j => (n.getD j 0 : ℚ) / (D : ℚ)

/-- sign vectors -/
def signs : ℕ → List (List ℤ)
  | 0 => [[]]
  | n + 1 => (signs n).flatMap (fun v => [-1 :: v, 0 :: v, 1 :: v])

def lead : List ℤ → Bool
  | [] => false
  | 0 :: l => lead l
  | x :: _ => x == 1

/-- sign vectors whose first nonzero entry is `1` -/
def reps (r : ℕ) : List (List ℤ) := (signs r).filter lead

def vecZ (r : ℕ) (v : List ℤ) : Fin r → ℤ := fun j => v.getD j 0

def idot : List ℤ → List ℤ → ℤ
  | x :: a, y :: b => x * y + idot a b
  | _, _ => 0

def det3 (a b c d e f g h i : ℤ) : ℤ := a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)

def cof3 : List ℤ → List ℤ → List ℤ
  | [a0, a1, a2], [b0, b1, b2] => [a1 * b2 - a2 * b1, a2 * b0 - a0 * b2, a0 * b1 - a1 * b0]
  | _, _ => [0, 0, 0]

def cof4 : List ℤ → List ℤ → List ℤ → List ℤ
  | [a0, a1, a2, a3], [b0, b1, b2, b3], [c0, c1, c2, c3] =>
    [ det3 a1 a2 a3 b1 b2 b3 c1 c2 c3,
      -det3 a0 a2 a3 b0 b2 b3 c0 c2 c3,
      det3 a0 a1 a3 b0 b1 b3 c0 c1 c3,
      -det3 a0 a1 a2 b0 b1 b2 c0 c1 c2 ]
  | _, _, _ => [0, 0, 0, 0]

/-- `v` shows that `1` and the vectors of `hs` do not separate points -/
def isKer (hs : List (List ℤ)) (v : List ℤ) : Bool :=
  v.any (fun x => x != 0) && decide (v.sum = 0) && hs.all (fun h => decide (idot h v = 0))

/-- `c / c.sum` solves the system, and is outside the orthant or a listed point -/
def isSol (D : ℤ) (pts : List (List ℤ)) (hs : List (List ℤ)) (c : List ℤ) : Bool :=
  decide (c.sum ≠ 0) && hs.all (fun h => decide (idot h c = 0)) &&
    (c.any (fun x => decide (x * c.sum < 0)) ||
      pts.any (fun n => (List.range c.length).all (fun j => decide (n.getD j 0 * c.sum = D * c.getD j 0))))

def one3 : List ℤ := [1, 1, 1]
def one4 : List ℤ := [1, 1, 1, 1]
def units3 : List (List ℤ) := [[1,0,0], [0,1,0], [0,0,1]]
def units4 : List (List ℤ) := [[1,0,0,0], [0,1,0,0], [0,0,1,0], [0,0,0,1]]

def ok3 (a b : List ℤ) : Bool :=
  isSol lamD3 lam3 [a, b] (cof3 a b) ||
    (cof3 one3 a :: cof3 one3 b :: units3.map (cof3 one3)).any (isKer [a, b])

def ok4 (a b c : List ℤ) : Bool :=
  isSol lamD4 lam4 [a, b, c] (cof4 a b c) ||
    (cof4 one4 a b :: cof4 one4 a c :: cof4 one4 b c ::
      (units4.flatMap (fun e => [cof4 one4 a e, cof4 one4 b e, cof4 one4 c e]) ++
       units4.flatMap (fun e => units4.map (cof4 one4 e)))).any (isKer [a, b, c])

def pairsAll {α : Type} (p : α → α → Bool) : List α → Bool
  | [] => true
  | a :: l => l.all (p a) && pairsAll p l

def triplesAll {α : Type} (p : α → α → α → Bool) : List α → Bool
  | [] => true
  | a :: l => pairsAll (p a) l && triplesAll p l

theorem check3_true : pairsAll ok3 (reps 3) = true := by decide +kernel
/-- the triples that start with the first element -/
def headOK {α : Type} (p : α → α → α → Bool) : List α → Bool
  | [] => true
  | a :: l => pairsAll (p a) l

lemma heads {α : Type} (p : α → α → α → Bool) (l : List α) (i : ℕ) (h : headOK p (l.drop i) = true)
    (h' : triplesAll p (l.drop (i + 1)) = true) : triplesAll p (l.drop i) = true := by
  have e : l.drop (i + 1) = (l.drop i).tail := by rw [List.tail_drop]
  rw [e] at h'
  cases hl : l.drop i with
  | nil => rfl
  | cons a t =>
    rw [hl] at h h'
    simp only [triplesAll, Bool.and_eq_true]
    exact ⟨h, h'⟩

-- one declaration for each first element: this keeps the kernel's memory small
theorem ch0 : headOK ok4 ((reps 4).drop 0) = true := by decide +kernel
theorem ch1 : headOK ok4 ((reps 4).drop 1) = true := by decide +kernel
theorem ch2 : headOK ok4 ((reps 4).drop 2) = true := by decide +kernel
theorem ch3 : headOK ok4 ((reps 4).drop 3) = true := by decide +kernel
theorem ch4 : headOK ok4 ((reps 4).drop 4) = true := by decide +kernel
theorem ch5 : headOK ok4 ((reps 4).drop 5) = true := by decide +kernel
theorem ch6 : headOK ok4 ((reps 4).drop 6) = true := by decide +kernel
theorem ch7 : headOK ok4 ((reps 4).drop 7) = true := by decide +kernel
theorem ch8 : headOK ok4 ((reps 4).drop 8) = true := by decide +kernel
theorem ch9 : headOK ok4 ((reps 4).drop 9) = true := by decide +kernel
theorem ch10 : headOK ok4 ((reps 4).drop 10) = true := by decide +kernel
theorem ch11 : headOK ok4 ((reps 4).drop 11) = true := by decide +kernel
theorem ch12 : headOK ok4 ((reps 4).drop 12) = true := by decide +kernel
theorem ch13 : headOK ok4 ((reps 4).drop 13) = true := by decide +kernel
theorem ch14 : headOK ok4 ((reps 4).drop 14) = true := by decide +kernel
theorem ch15 : headOK ok4 ((reps 4).drop 15) = true := by decide +kernel
theorem ch16 : headOK ok4 ((reps 4).drop 16) = true := by decide +kernel
theorem ch17 : headOK ok4 ((reps 4).drop 17) = true := by decide +kernel
theorem ch18 : headOK ok4 ((reps 4).drop 18) = true := by decide +kernel
theorem ch19 : headOK ok4 ((reps 4).drop 19) = true := by decide +kernel
theorem ch20 : headOK ok4 ((reps 4).drop 20) = true := by decide +kernel
theorem ch21 : headOK ok4 ((reps 4).drop 21) = true := by decide +kernel
theorem ch22 : headOK ok4 ((reps 4).drop 22) = true := by decide +kernel
theorem ch23 : headOK ok4 ((reps 4).drop 23) = true := by decide +kernel
theorem ch24 : triplesAll ok4 ((reps 4).drop 24) = true := by decide +kernel

theorem check4_true : triplesAll ok4 (reps 4) = true :=
  heads _ _ 0 ch0 (heads _ _ 1 ch1 (heads _ _ 2 ch2 (heads _ _ 3 ch3 (heads _ _ 4 ch4 (heads _ _ 5 ch5 (heads _ _ 6 ch6 (heads _ _ 7 ch7 (heads _ _ 8 ch8 (heads _ _ 9 ch9 (heads _ _ 10 ch10 (heads _ _ 11 ch11 (heads _ _ 12 ch12 (heads _ _ 13 ch13 (heads _ _ 14 ch14 (heads _ _ 15 ch15 (heads _ _ 16 ch16 (heads _ _ 17 ch17 (heads _ _ 18 ch18 (heads _ _ 19 ch19 (heads _ _ 20 ch20 (heads _ _ 21 ch21 (heads _ _ 22 ch22 (heads _ _ 23 ch23 (ch24))))))))))))))))))))))))

lemma pairsAll_spec {α : Type} (p : α → α → Bool) (Q : α → α → Prop) (sym : ∀ a b, Q a b → Q b a)
    (hp : ∀ a b, p a b = true → Q a b) :
    ∀ l : List α, pairsAll p l = true → ∀ a ∈ l, ∀ b ∈ l, a ≠ b → Q a b := by
  intro l
  induction l with
  | nil => intro _ a ha; simp at ha
  | cons x l ih =>
    intro h a ha b hb hab
    simp only [pairsAll, Bool.and_eq_true, List.all_eq_true] at h
    rcases List.mem_cons.1 ha with rfl | ha'
    · rcases List.mem_cons.1 hb with rfl | hb'
      · exact absurd rfl hab
      · exact hp _ _ (h.1 b hb')
    · rcases List.mem_cons.1 hb with rfl | hb'
      · exact sym _ _ (hp _ _ (h.1 a ha'))
      · exact ih h.2 a ha' b hb' hab

lemma triplesAll_spec {α : Type} (p : α → α → α → Bool) (Q : α → α → α → Prop)
    (s12 : ∀ a b c, Q a b c → Q b a c) (s23 : ∀ a b c, Q a b c → Q a c b)
    (hp : ∀ a b c, p a b c = true → Q a b c) :
    ∀ l : List α, triplesAll p l = true → ∀ a ∈ l, ∀ b ∈ l, ∀ c ∈ l,
      a ≠ b → a ≠ c → b ≠ c → Q a b c := by
  intro l
  induction l with
  | nil => intro _ a ha; simp at ha
  | cons x l ih =>
    intro h a ha b hb c hc hab hac hbc
    simp only [triplesAll, Bool.and_eq_true] at h
    have key : ∀ u ∈ l, ∀ v ∈ l, u ≠ v → Q x u v :=
      pairsAll_spec (p x) (Q x) (fun u v => s23 _ _ _) (hp x) l h.1
    rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with hbx | hb' <;>
      rcases List.mem_cons.1 hc with hcx | hc'
    all_goals first
      | exact absurd hbx.symm hab
      | exact absurd hcx.symm hac
      | exact absurd (hbx.trans hcx.symm) hbc
      | exact key _ hb' _ hc' hbc
      | (subst hbx; exact s12 _ _ _ (key _ ha' _ hc' hac))
      | (subst hcx; exact s23 _ _ _ (s12 _ _ _ (key _ ha' _ hb' hab)))
      | exact ih h.2 _ ha' _ hb' _ hc' hab hac hbc

lemma reps_len3 : ∀ a ∈ reps 3, a.length = 3 := by decide +kernel
lemma reps_len4 : ∀ a ∈ reps 4, a.length = 4 := by decide +kernel

/-- `r` vectors of a separating set already separate (elimination) -/
lemma exists_separating : ∀ (n : ℕ) (S : Set (Fin n → ℚ)),
    (∀ v : Fin n → ℚ, (∀ s ∈ S, dot s v = 0) → v = 0) →
    ∃ H : Fin n → (Fin n → ℚ), (∀ i, H i ∈ S) ∧ ∀ v, (∀ i, dot (H i) v = 0) → v = 0 := by
  intro n
  induction n with
  | zero =>
    intro S _
    exact ⟨fun i => i.elim0, fun i => i.elim0, fun v _ => funext fun i => i.elim0⟩
  | succ n ih =>
    intro S hS
    have hp : ∃ p ∈ S, p 0 ≠ 0 := by
      by_contra h
      push Not at h
      have := hS (Pi.single 0 1) (fun s hs => by
        unfold dot
        rw [Finset.sum_eq_single (0 : Fin (n+1))]
        · rw [h s hs]; ring
        · intro i _ hi; rw [Pi.single_eq_of_ne hi]; ring
        · simp)
      have := congrFun this 0
      simp at this
    obtain ⟨p, hpS, hp0⟩ := hp
    set proj : (Fin (n+1) → ℚ) → (Fin n → ℚ) :=
      fun s j => s j.succ - s 0 / p 0 * p j.succ with hproj
    have key : ∀ (s : Fin (n+1) → ℚ) (w : Fin n → ℚ),
        dot s (Fin.cons (α := fun _ => ℚ) (-(dot (fun j => p j.succ) w) / p 0) w) = dot (proj s) w := by
      intro s w
      have e1 : dot s (Fin.cons (α := fun _ => ℚ) (-(dot (fun j => p j.succ) w) / p 0) w) =
          s 0 * (-(dot (fun j => p j.succ) w) / p 0) + dot (fun j => s j.succ) w := by
        unfold dot
        rw [sumFin_succ]
        simp
      have e2 : dot (proj s) w = dot (fun j => s j.succ) w - s 0 / p 0 * dot (fun j => p j.succ) w := by
        unfold dot
        rw [mul_sumF, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun j _ => by simp only [hproj]; ring)
      rw [e1, e2]; field_simp; ring
    have hS' : ∀ w : Fin n → ℚ, (∀ s ∈ proj '' S, dot s w = 0) → w = 0 := by
      intro w hw
      have := hS (Fin.cons (α := fun _ => ℚ) (-(dot (fun j => p j.succ) w) / p 0) w)
        (fun s hs => by rw [key]; exact hw _ ⟨s, hs, rfl⟩)
      funext j
      have := congrFun this j.succ
      simpa using this
    obtain ⟨H, hH, hsep⟩ := ih (proj '' S) hS'
    choose G hG hGe using hH
    refine ⟨Fin.cons (α := fun _ => Fin (n+1) → ℚ) p G, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa using hpS
      · simpa using hG i
    · intro v hv
      have h0 : dot p v = 0 := by simpa using hv 0
      set w : Fin n → ℚ := fun j => v j.succ with hw
      have ev : v = Fin.cons (α := fun _ => ℚ) (-(dot (fun j => p j.succ) w) / p 0) w := by
        funext j
        refine Fin.cases ?_ (fun j => ?_) j
        · rw [Fin.cons_zero]
          unfold dot at h0 ⊢
          rw [sumFin_succ] at h0
          rw [eq_div_iff hp0]
          simp only [hw]
          linarith [mul_comm (v 0) (p 0)]
        · simp [hw]
      have w0 : w = 0 := by
        apply hsep
        intro i
        rw [← hGe i, ← key, ← ev]
        simpa using hv i.succ
      rw [ev, w0]
      funext j
      refine Fin.cases ?_ (fun j => ?_) j
      · simp [dot]
      · simp

/-- a rigid point of `P` has `r - 1` active conditions which, with `1`, separate points -/
lemma rigid_basis {n : ℕ} (Z : Finset (Fin (n+1) → ℤ)) (μ : Fin (n+1) → ℚ)
    (hrig : ∀ v : Fin (n+1) → ℚ, ∑ j, v j = 0 → (∀ h ∈ Z, dotR h μ = 0 → dotR h v = 0) → v = 0) :
    ∃ H : Fin n → (Fin (n+1) → ℤ), (∀ i, H i ∈ Z ∧ dotR (H i) μ = 0) ∧
      ∀ v : Fin (n+1) → ℚ, ∑ j, v j = 0 → (∀ i, dotR (H i) v = 0) → v = 0 := by
  set proj : (Fin (n+1) → ℤ) → (Fin n → ℚ) := fun h j => (h j.succ : ℚ) - (h 0 : ℚ) with hproj
  set S : Set (Fin n → ℚ) := proj '' {h | h ∈ Z ∧ dotR h μ = 0} with hS
  have lift : ∀ (h : Fin (n+1) → ℤ) (w : Fin n → ℚ),
      dotR h (Fin.cons (α := fun _ => ℚ) (-∑ j, w j) w) = dot (proj h) w := by
    intro h w
    unfold dotR dot
    rw [sumFin_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, hproj]
    rw [mul_neg, mul_sumF, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  have sum0 : ∀ w : Fin n → ℚ, ∑ j, (Fin.cons (α := fun _ => ℚ) (-∑ j, w j) w) j = 0 := by
    intro w
    rw [sumFin_succ]
    simp
  have hsep : ∀ w : Fin n → ℚ, (∀ s ∈ S, dot s w = 0) → w = 0 := by
    intro w hw
    have := hrig _ (sum0 w) (fun h hh h0 => by rw [lift]; exact hw _ ⟨h, ⟨hh, h0⟩, rfl⟩)
    funext j
    have := congrFun this j.succ
    simpa using this
  obtain ⟨K, hK, hKsep⟩ := exists_separating n S hsep
  choose H hH hHe using hK
  refine ⟨H, hH, fun v hv h0 => ?_⟩
  set w : Fin n → ℚ := fun j => v j.succ with hw
  have ev : v = Fin.cons (α := fun _ => ℚ) (-∑ j, w j) w := by
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · rw [Fin.cons_zero]
      rw [sumFin_succ] at hv
      simp only [hw]; linarith
    · simp [hw]
  have w0 : w = 0 := by
    apply hKsep
    intro i
    rw [← hHe i, ← lift, ← ev]
    exact h0 i
  rw [ev, w0]
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp
  · simp

/-- turning a passed check into the conclusion, for a separating system -/
lemma sol_mem {n : ℕ} (D : ℤ) (hD : 0 < D) (pts hs : List (List ℤ)) (c : List ℤ) (hc : c.length = n)
    (μ : Fin n → ℚ) (hμ : ∀ j, 0 ≤ μ j) (hsum : ∑ j, μ j = 1)
    (hμs : ∀ h ∈ hs, dot (fun j => (vecZ n h j : ℚ)) μ = 0)
    (hsep : ∀ v : Fin n → ℚ, ∑ j, v j = 0 → (∀ h ∈ hs, dot (fun j => (vecZ n h j : ℚ)) v = 0) → v = 0)
    (hlen : ∀ h ∈ hs, h.length = n) (hok : isSol D pts hs c = true) :
    ∃ p ∈ pts, μ = vecL n D p := by
  have idot_dot : ∀ (n : ℕ) (a b : List ℤ), a.length = n → b.length = n →
      ((idot a b : ℤ) : ℚ) = ∑ j : Fin n, ((a.getD j 0 : ℤ) : ℚ) * ((b.getD j 0 : ℤ) : ℚ) := by
    intro n
    induction n with
    | zero =>
      intro a b ha _
      rw [List.length_eq_zero_iff.1 ha]; simp [idot]
    | succ n ih =>
      intro a b ha hb
      obtain ⟨x, a, rfl⟩ := List.exists_cons_of_length_eq_add_one ha
      obtain ⟨y, b, rfl⟩ := List.exists_cons_of_length_eq_add_one hb
      rw [sumFin_succ]
      simp only [idot, Int.cast_add, Int.cast_mul]
      rw [ih a b (by simpa using ha) (by simpa using hb)]
      simp
  have sum_c : ∀ (n : ℕ) (c : List ℤ), c.length = n →
      ((c.sum : ℤ) : ℚ) = ∑ j : Fin n, ((c.getD j 0 : ℤ) : ℚ) := by
    intro n
    induction n with
    | zero =>
      intro c hc
      rw [List.length_eq_zero_iff.1 hc]; simp
    | succ n ih =>
      intro c hc
      obtain ⟨x, c, rfl⟩ := List.exists_cons_of_length_eq_add_one hc
      rw [sumFin_succ, List.sum_cons, Int.cast_add, ih c (by simpa using hc)]
      simp
  simp only [isSol, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    List.any_eq_true] at hok
  obtain ⟨⟨hd, hker⟩, hrest⟩ := hok
  have hdQ : ((c.sum : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hd
  set ν : Fin n → ℚ := fun j => (c.getD j 0 : ℚ) / (c.sum : ℚ) with hν
  have νsum : ∑ j, ν j = 1 := by
    have : (∑ j, ν j) * (c.sum : ℚ) = (c.sum : ℚ) := by
      rw [sumF_mul]
      conv_rhs => rw [sum_c n c hc]
      exact Finset.sum_congr rfl (fun j _ => by simp only [hν]; field_simp)
    exact mul_right_cancel₀ hdQ (by rw [this, one_mul])
  have νs : ∀ h ∈ hs, dot (fun j => (vecZ n h j : ℚ)) ν = 0 := by
    intro h hh
    have : dot (fun j => (vecZ n h j : ℚ)) ν * (c.sum : ℚ) = 0 := by
      unfold dot
      rw [sumF_mul]
      have e := idot_dot n h c (hlen h hh) hc
      rw [hker h hh, Int.cast_zero] at e
      rw [e]
      exact Finset.sum_congr rfl (fun j _ => by simp only [hν, vecZ]; field_simp)
    rcases mul_eq_zero.1 this with h' | h'
    · exact h'
    · exact absurd h' hdQ
  have μν : μ = ν := by
    have := hsep (fun j => μ j - ν j) (by rw [Finset.sum_sub_distrib, hsum, νsum, sub_self])
      (fun h hh => by rw [dot_sub, hμs h hh, νs h hh, sub_self])
    funext j
    exact sub_eq_zero.1 (congrFun this j)
  rcases hrest with ⟨x, hx, hneg⟩ | ⟨p, hp, hall⟩
  · exfalso
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
    have hi' : i < n := hc ▸ hi
    have h' : (c[i] : ℚ) * (c.sum : ℚ) < 0 := by exact_mod_cast hneg
    have e : μ ⟨i, hi'⟩ * (c.sum : ℚ) = (c[i] : ℚ) := by
      rw [μν]; simp only [hν]; rw [show c.getD i 0 = c[i] by simp [hi]]; field_simp
    rw [← e] at h'
    have : 0 ≤ μ ⟨i, hi'⟩ * ((c.sum : ℚ) * (c.sum : ℚ)) := mul_nonneg (hμ _) (mul_self_nonneg _)
    rw [← mul_assoc] at this
    linarith
  · refine ⟨p, hp, ?_⟩
    rw [μν]
    funext j
    have := hall j (List.mem_range.2 (hc ▸ j.2))
    have h' : (p.getD j 0 : ℚ) * (c.sum : ℚ) = (D : ℚ) * (c.getD j 0 : ℚ) := by exact_mod_cast this
    have hDQ : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
    simp only [hν, vecL]
    rw [div_eq_div_iff hdQ hDQ, h']; ring

lemma ker_absurd {n : ℕ} (hs : List (List ℤ)) (v : List ℤ) (hv : v.length = n)
    (hsep : ∀ w : Fin n → ℚ, ∑ j, w j = 0 → (∀ h ∈ hs, dot (fun j => (vecZ n h j : ℚ)) w = 0) → w = 0)
    (hlen : ∀ h ∈ hs, h.length = n) (hk : isKer hs v = true) : False := by
  simp only [isKer, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true] at hk
  obtain ⟨⟨⟨x, hx, hx0⟩, hsum⟩, hall⟩ := hk
  have idot_dot : ∀ (n : ℕ) (a b : List ℤ), a.length = n → b.length = n →
      ((idot a b : ℤ) : ℚ) = ∑ j : Fin n, ((a.getD j 0 : ℤ) : ℚ) * ((b.getD j 0 : ℤ) : ℚ) := by
    intro n
    induction n with
    | zero =>
      intro a b ha _
      rw [List.length_eq_zero_iff.1 ha]; simp [idot]
    | succ n ih =>
      intro a b ha hb
      obtain ⟨x, a, rfl⟩ := List.exists_cons_of_length_eq_add_one ha
      obtain ⟨y, b, rfl⟩ := List.exists_cons_of_length_eq_add_one hb
      rw [sumFin_succ]
      simp only [idot, Int.cast_add, Int.cast_mul]
      rw [ih a b (by simpa using ha) (by simpa using hb)]
      simp
  have sum_c : ∀ (n : ℕ) (c : List ℤ), c.length = n →
      ((c.sum : ℤ) : ℚ) = ∑ j : Fin n, ((c.getD j 0 : ℤ) : ℚ) := by
    intro n
    induction n with
    | zero =>
      intro c hc
      rw [List.length_eq_zero_iff.1 hc]; simp
    | succ n ih =>
      intro c hc
      obtain ⟨x, c, rfl⟩ := List.exists_cons_of_length_eq_add_one hc
      rw [sumFin_succ, List.sum_cons, Int.cast_add, ih c (by simpa using hc)]
      simp
  have w0 := hsep (fun j => (v.getD j 0 : ℚ))
    (by rw [← sum_c n v hv, hsum, Int.cast_zero])
    (fun h hh => by
      have e := idot_dot n h v (hlen h hh) hv
      rw [hall h hh, Int.cast_zero] at e
      exact e.symm)
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
  have := congrFun w0 ⟨i, hv ▸ hi⟩
  simp only [Pi.zero_apply] at this
  rw [show v.getD i 0 = v[i] by simp [hi]] at this
  exact (bne_iff_ne.1 hx0) (by exact_mod_cast this)

def signsF (r : ℕ) : Finset (Fin r → ℤ) := ((signs r).map (vecZ r)).toFinset

lemma signs_vals3 : ∀ a ∈ signs 3, ∀ j : Fin 3, vecZ 3 a j ∈ ({-1,0,1} : Finset ℤ) := by
  decide +kernel
lemma signs_vals4 : ∀ a ∈ signs 4, ∀ j : Fin 4, vecZ 4 a j ∈ ({-1,0,1} : Finset ℤ) := by
  decide +kernel

lemma signs_mem3 : ∀ x ∈ ({-1,0,1} : Finset ℤ), ∀ y ∈ ({-1,0,1} : Finset ℤ),
    ∀ z ∈ ({-1,0,1} : Finset ℤ), [x, y, z] ∈ signs 3 := by decide +kernel
lemma signs_mem4 : ∀ x ∈ ({-1,0,1} : Finset ℤ), ∀ y ∈ ({-1,0,1} : Finset ℤ),
    ∀ z ∈ ({-1,0,1} : Finset ℤ), ∀ w ∈ ({-1,0,1} : Finset ℤ), [x, y, z, w] ∈ signs 4 := by
  decide +kernel

lemma mem_signsF_vals {r : ℕ} (hr : r = 3 ∨ r = 4) (h : Fin r → ℤ) (hh : h ∈ signsF r) (j : Fin r) :
    h j ∈ ({-1,0,1} : Finset ℤ) := by
  rw [signsF, List.mem_toFinset, List.mem_map] at hh
  obtain ⟨a, ha, rfl⟩ := hh
  rcases hr with rfl | rfl
  exacts [signs_vals3 a ha j, signs_vals4 a ha j]

lemma vals_mem_signsF {r : ℕ} (hr : r = 3 ∨ r = 4) (h : Fin r → ℤ)
    (hh : ∀ j, h j ∈ ({-1,0,1} : Finset ℤ)) : h ∈ signsF r := by
  rw [signsF, List.mem_toFinset, List.mem_map]
  rcases hr with rfl | rfl
  · refine ⟨_, signs_mem3 _ (hh 0) _ (hh 1) _ (hh 2), ?_⟩
    funext j; fin_cases j <;> rfl
  · refine ⟨_, signs_mem4 _ (hh 0) _ (hh 1) _ (hh 2) _ (hh 3), ?_⟩
    funext j; fin_cases j <;> rfl

/-- every nonzero sign vector is `±` a representative -/
lemma reps_cover3 : ∀ x ∈ ({-1,0,1} : Finset ℤ), ∀ y ∈ ({-1,0,1} : Finset ℤ),
    ∀ z ∈ ({-1,0,1} : Finset ℤ), ¬(x = 0 ∧ y = 0 ∧ z = 0) →
    [x, y, z] ∈ reps 3 ∨ [-x, -y, -z] ∈ reps 3 := by decide +kernel

lemma reps_cover4 : ∀ x ∈ ({-1,0,1} : Finset ℤ), ∀ y ∈ ({-1,0,1} : Finset ℤ),
    ∀ z ∈ ({-1,0,1} : Finset ℤ), ∀ w ∈ ({-1,0,1} : Finset ℤ),
    ¬(x = 0 ∧ y = 0 ∧ z = 0 ∧ w = 0) →
    [x, y, z, w] ∈ reps 4 ∨ [-x, -y, -z, -w] ∈ reps 4 := by decide +kernel

lemma len3 (l : List ℤ) (h : l.length = 3) : ∃ a b c, l = [a, b, c] := List.length_eq_three.1 h

lemma len4 (l : List ℤ) (h : l.length = 4) : ∃ a b c d, l = [a, b, c, d] := by
  match l, h with
  | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩

lemma cof3_len (a b : List ℤ) : (cof3 a b).length = 3 := by
  unfold cof3; split <;> rfl

lemma cof4_len (a b c : List ℤ) : (cof4 a b c).length = 4 := by
  unfold cof4; split <;> rfl

/-- the three-label case: a rigid point of the simplex is listed -/
lemma rigid_mem3 (Z : Finset (Fin 3 → ℤ)) (hZ : Z ⊆ signsF 3) (μ : Fin 3 → ℚ)
    (hsum : ∑ j, μ j = 1) (hpos : ∀ j, 0 ≤ μ j)
    (hrig : ∀ v : Fin 3 → ℚ, ∑ j, v j = 0 → (∀ h ∈ Z, dotR h μ = 0 → dotR h v = 0) → v = 0) :
    ∃ p ∈ lam3, μ = vecL 3 lamD3 p := by
  obtain ⟨H, hH, hsep⟩ := rigid_basis (n := 2) Z μ hrig
  have rep : ∀ i : Fin 2, ∃ a ∈ reps 3, ∀ w : Fin 3 → ℚ,
      dot (fun j => (vecZ 3 a j : ℚ)) w = 0 ↔ dotR (H i) w = 0 := by
    intro i
    have h0 : ¬(H i 0 = 0 ∧ H i 1 = 0 ∧ H i 2 = 0) := by
      intro h0
      have hz : H i = 0 := by
        funext j; fin_cases j
        exacts [h0.1, h0.2.1, h0.2.2]
      -- a zero condition cannot be part of a separating system
      obtain ⟨K, hK⟩ : ∃ K : Fin 2, ∀ k, k ≠ K → k ≠ i := ⟨i, fun k hk => hk⟩
      have m := hsep
      have o : ∀ k : Fin 2, k ≠ i → k = 1 - i := by
        intro k hk; fin_cases i <;> fin_cases k <;> first | rfl | exact absurd rfl hk
      set g := H (1 - i) with hg
      set v : Fin 3 → ℚ := (v3 ((g 1 : ℚ) - g 2) ((g 2 : ℚ) - g 0) ((g 0 : ℚ) - g 1)) with hv
      have v0 : v = 0 := by
        apply m v
        · simp [hv, sumFin3, v3_0, v3_1, v3_2]
        · intro k
          by_cases hk : k = i
          · rw [hk, hz]; simp [dotR, dot]
          · rw [o k hk, ← hg]
            simp [dotR, dot, hv, sumFin3, v3_0, v3_1, v3_2]; ring
      have e0 := congrFun v0 0
      have e1 := congrFun v0 1
      simp only [hv, v3_0, v3_1, Pi.zero_apply] at e0 e1
      have c1 : (g 1 : ℚ) = g 0 := by linarith
      have c2 : (g 2 : ℚ) = g 0 := by linarith
      have := m (v3 (1) (-1) (0)) (by simp [sumFin3, v3_0, v3_1, v3_2]) (fun k => by
        by_cases hk : k = i
        · rw [hk, hz]; simp [dotR, dot]
        · rw [o k hk, ← hg]
          simp [dotR, dot, sumFin3, v3_0, v3_1, v3_2, c1])
      have := congrFun this 0
      simp [v3_0] at this
    have mem : ∀ j, H i j ∈ ({-1,0,1} : Finset ℤ) := mem_signsF_vals (Or.inl rfl) _ (hZ (hH i).1)
    rcases reps_cover3 _ (mem 0) _ (mem 1) _ (mem 2) h0 with h | h
    · refine ⟨_, h, fun w => ?_⟩
      have : (fun j => (vecZ 3 [H i 0, H i 1, H i 2] j : ℚ)) = (fun j => (H i j : ℚ)) := by
        funext j; fin_cases j <;> rfl
      rw [this]; rfl
    · refine ⟨_, h, fun w => ?_⟩
      have : dot (fun j => (vecZ 3 [-H i 0, -H i 1, -H i 2] j : ℚ)) w = -dotR (H i) w := by
        unfold dotR dot
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        fin_cases j <;> simp [vecZ]
      rw [this, neg_eq_zero]
  choose a ha hiff using rep
  have hsep' : ∀ (x y : List ℤ), (x = a 0 ∧ y = a 1) ∨ (x = a 1 ∧ y = a 0) →
      (∀ w : Fin 3 → ℚ, ∑ j, w j = 0 → (∀ h ∈ [x, y], dot (fun j => (vecZ 3 h j : ℚ)) w = 0) → w = 0) ∧
      (∀ h ∈ [x, y], dot (fun j => (vecZ 3 h j : ℚ)) μ = 0) ∧ (∀ h ∈ [x, y], h.length = 3) := by
    intro x y hxy
    have mem : ∀ i : Fin 2, a i ∈ [x, y] := by
      intro i
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases i <;> simp
    have sub : ∀ h ∈ [x, y], ∃ i : Fin 2, h = a i := by
      intro h hh
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at hh <;> rcases hh with rfl | rfl <;>
        first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩
    refine ⟨fun w hw hall => hsep w hw (fun i => (hiff i w).1 (hall _ (mem i))), fun h hh => ?_,
      fun h hh => ?_⟩
    · obtain ⟨i, rfl⟩ := sub h hh; exact (hiff i μ).2 (hH i).2
    · obtain ⟨i, rfl⟩ := sub h hh; exact reps_len3 _ (ha i)
  have done : ∀ x y, (x = a 0 ∧ y = a 1) ∨ (x = a 1 ∧ y = a 0) → ok3 x y = true →
      ∃ p ∈ lam3, μ = vecL 3 lamD3 p := by
    intro x y hxy hok
    obtain ⟨s1, s2, s3⟩ := hsep' x y hxy
    simp only [ok3, Bool.or_eq_true, List.any_eq_true] at hok
    rcases hok with h | ⟨v, hv, h⟩
    · exact sol_mem lamD3 (by decide) lam3 _ _ (cof3_len _ _) μ hpos hsum s2 s1 s3 h
    · refine (ker_absurd _ v ?_ s1 s3 h).elim
      simp only [units3, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl <;> exact cof3_len _ _
  have hne : a 0 ≠ a 1 := by
    intro h
    obtain ⟨x, y, z, e⟩ := len3 _ (reps_len3 _ (ha 0))
    set v : Fin 3 → ℚ := (v3 ((y : ℚ) - z) ((z : ℚ) - x) ((x : ℚ) - y)) with hv
    have v0 : v = 0 := by
      apply hsep v (by simp [hv, sumFin3, v3_0, v3_1, v3_2])
      intro i
      apply (hiff i v).1
      have : a i = a 0 := by fin_cases i <;> first | rfl | exact h.symm
      rw [this, e]
      simp [dot, vecZ, hv, sumFin3, v3_0, v3_1, v3_2]; ring
    have e0 := congrFun v0 0
    have e1 := congrFun v0 1
    simp only [hv, v3_0, v3_1, Pi.zero_apply] at e0 e1
    have c1 : (y : ℚ) = x := by linarith
    have c2 : (z : ℚ) = x := by linarith
    have := hsep (v3 (1) (-1) (0)) (by simp [sumFin3, v3_0, v3_1, v3_2]) (fun i => by
      apply (hiff i _).1
      have : a i = a 0 := by fin_cases i <;> first | rfl | exact h.symm
      rw [this, e]
      simp [dot, vecZ, sumFin3, v3_0, v3_1, v3_2, c1])
    have := congrFun this 0
    simp [v3_0] at this
  exact pairsAll_spec ok3 (fun x y => (x = a 0 ∧ y = a 1) ∨ (x = a 1 ∧ y = a 0) →
      ∃ p ∈ lam3, μ = vecL 3 lamD3 p)
    (fun x y h hxy => h (hxy.symm.imp And.symm And.symm))
    (fun x y h hxy => done x y hxy h) _ check3_true _ (ha 0) _ (ha 1) hne (Or.inl ⟨rfl, rfl⟩)

-- two vectors of `ℚ³` always have a common nonzero orthogonal vector
lemma cross3 (a b : Fin 3 → ℚ) : ∃ w : Fin 3 → ℚ, w ≠ 0 ∧ dot a w = 0 ∧ dot b w = 0 := by
  set c : Fin 3 → ℚ := (v3 (a 1 * b 2 - a 2 * b 1) (a 2 * b 0 - a 0 * b 2) (a 0 * b 1 - a 1 * b 0)) with hc
  by_cases c0 : c = 0
  · have e0 := congrFun c0 0
    have e1 := congrFun c0 1
    have e2 := congrFun c0 2
    simp only [hc, v3_0, v3_1, v3_2, Pi.zero_apply] at e0 e1 e2
    by_cases a0 : a = 0
    · by_cases b0 : b = 0
      · refine ⟨(v3 (1) (0) (0)), fun h => by simpa [v3_0] using congrFun h 0, by simp [a0, dot], by simp [b0, dot]⟩
      · by_cases q : b 0 = 0 ∧ b 1 = 0
        · refine ⟨(v3 (1) (0) (0)), fun h => by simpa [v3_0] using congrFun h 0, by simp [a0, dot],
            by simp [dot, sumFin3, v3_0, v3_1, v3_2, q.1]⟩
        · refine ⟨(v3 (b 1) (-b 0) (0)), fun h => q ⟨by simpa [v3_1] using congrFun h 1, by simpa [v3_0] using congrFun h 0⟩,
            by simp [a0, dot], by simp [dot, sumFin3, v3_0, v3_1, v3_2]; ring⟩
    · by_cases q : a 0 = 0 ∧ a 1 = 0
      · have a2 : a 2 ≠ 0 := by
          intro h
          apply a0
          funext j; fin_cases j
          exacts [q.1, q.2, h]
        have b0' : b 0 = 0 := by
          rw [q.1] at e1
          have : a 2 * b 0 = 0 := by linarith
          exact (mul_eq_zero.1 this).resolve_left a2
        have b1' : b 1 = 0 := by
          rw [q.2] at e0
          have : a 2 * b 1 = 0 := by linarith
          exact (mul_eq_zero.1 this).resolve_left a2
        exact ⟨(v3 (1) (0) (0)), fun h => by simpa [v3_0] using congrFun h 0,
          by simp [dot, sumFin3, v3_0, v3_1, v3_2, q.1], by simp [dot, sumFin3, v3_0, v3_1, v3_2, b0']⟩
      · refine ⟨(v3 (a 1) (-a 0) (0)), fun h => q ⟨by simpa [v3_1] using congrFun h 1, by simpa [v3_0] using congrFun h 0⟩,
          by simp [dot, sumFin3, v3_0, v3_1, v3_2]; ring, ?_⟩
        simp [dot, sumFin3, v3_0, v3_1, v3_2]
        linarith
  · refine ⟨c, c0, ?_, ?_⟩ <;> simp [hc, dot, sumFin3, v3_0, v3_1, v3_2] <;> ring

lemma lift4 (h : Fin 4 → ℤ) (w : Fin 3 → ℚ) :
    dotR h (Fin.cons (α := fun _ => ℚ) (-∑ j, w j) w) = dot (fun j : Fin 3 => (h j.succ : ℚ) - h 0) w := by
  unfold dotR dot
  rw [sumFin_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rw [mul_neg, mul_sumF, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun j _ => by ring)

/-- the four-label case -/
lemma rigid_mem4 (Z : Finset (Fin 4 → ℤ)) (hZ : Z ⊆ signsF 4) (μ : Fin 4 → ℚ)
    (hsum : ∑ j, μ j = 1) (hpos : ∀ j, 0 ≤ μ j)
    (hrig : ∀ v : Fin 4 → ℚ, ∑ j, v j = 0 → (∀ h ∈ Z, dotR h μ = 0 → dotR h v = 0) → v = 0) :
    ∃ p ∈ lam4, μ = vecL 4 lamD4 p := by
  obtain ⟨H, hH, hsep⟩ := rigid_basis (n := 3) Z μ hrig
  have nz : ∀ i : Fin 3, H i ≠ 0 := by
    intro i h0
    -- with a zero condition only two remain, which cannot separate the three-dimensional space
    have two : ∀ w : Fin 3 → ℚ, (∀ k : Fin 3, k ≠ i →
        dot (fun j : Fin 3 => (H k j.succ : ℚ) - H k 0) w = 0) → w = 0 := by
      intro w hw
      have sum0 : ∑ j, (Fin.cons (α := fun _ => ℚ) (-∑ j, w j) w) j = 0 := by
        rw [sumFin_succ]; simp
      have := hsep _ sum0 (fun k => by
        by_cases hk : k = i
        · rw [hk, h0]; simp [dotR, dot]
        · rw [lift4]; exact hw k hk)
      funext j
      have := congrFun this j.succ
      simpa using this
    have others : ∃ p q : Fin 3, ∀ k : Fin 3, k ≠ i → k = p ∨ k = q := by
      fin_cases i
      · exact ⟨1, 2, by decide⟩
      · exact ⟨0, 2, by decide⟩
      · exact ⟨0, 1, by decide⟩
    obtain ⟨p, q, hpq⟩ := others
    obtain ⟨w, w0, wp, wq⟩ := cross3 (fun j : Fin 3 => (H p j.succ : ℚ) - H p 0)
      (fun j : Fin 3 => (H q j.succ : ℚ) - H q 0)
    exact w0 (two w (fun k hk => by
      rcases hpq k hk with rfl | rfl
      · exact wp
      · exact wq))
  have rep : ∀ i : Fin 3, ∃ a ∈ reps 4, ∀ w : Fin 4 → ℚ,
      dot (fun j => (vecZ 4 a j : ℚ)) w = 0 ↔ dotR (H i) w = 0 := by
    intro i
    have h0 : ¬(H i 0 = 0 ∧ H i 1 = 0 ∧ H i 2 = 0 ∧ H i 3 = 0) := by
      intro h0
      apply nz i
      funext j; fin_cases j
      exacts [h0.1, h0.2.1, h0.2.2.1, h0.2.2.2]
    have mem : ∀ j, H i j ∈ ({-1,0,1} : Finset ℤ) := mem_signsF_vals (Or.inr rfl) _ (hZ (hH i).1)
    rcases reps_cover4 _ (mem 0) _ (mem 1) _ (mem 2) _ (mem 3) h0 with h | h
    · refine ⟨_, h, fun w => ?_⟩
      have : (fun j => (vecZ 4 [H i 0, H i 1, H i 2, H i 3] j : ℚ)) = (fun j => (H i j : ℚ)) := by
        funext j; fin_cases j <;> rfl
      rw [this]; rfl
    · refine ⟨_, h, fun w => ?_⟩
      have : dot (fun j => (vecZ 4 [-H i 0, -H i 1, -H i 2, -H i 3] j : ℚ)) w = -dotR (H i) w := by
        unfold dotR dot
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        fin_cases j <;> simp [vecZ]
      rw [this, neg_eq_zero]
  choose a ha hiff using rep
  -- the three representatives are different, else two conditions would do
  have hne : ∀ i k : Fin 3, i ≠ k → a i ≠ a k := by
    intro i k hik h
    -- a repeated condition leaves only two
    have same : ∀ w : Fin 4 → ℚ, dotR (H i) w = 0 ↔ dotR (H k) w = 0 := by
      intro w; rw [← hiff i w, ← hiff k w, h]
    have others : ∃ q : Fin 3, ∀ m : Fin 3, m ≠ q → m ≠ i → m = k := by
      have key : ∀ i k : Fin 3, i ≠ k → ∃ q : Fin 3, q ≠ i ∧ q ≠ k ∧ ∀ m : Fin 3, m ≠ q → m ≠ i → m = k := by
        decide
      obtain ⟨q, _, _, hq⟩ := key i k hik
      exact ⟨q, hq⟩
    obtain ⟨q, hq⟩ := others
    obtain ⟨w, w0, wi, wq⟩ := cross3 (fun j : Fin 3 => (H i j.succ : ℚ) - H i 0)
      (fun j : Fin 3 => (H q j.succ : ℚ) - H q 0)
    have val : ∀ m : Fin 3, dotR (H m) (Fin.cons (α := fun _ => ℚ) (-∑ j, w j) w) =
        dot (fun j : Fin 3 => (H m j.succ : ℚ) - H m 0) w := fun m => lift4 (H m) w
    have sum0 : ∑ j, (Fin.cons (α := fun _ => ℚ) (-∑ j, w j) w) j = 0 := by
      rw [sumFin_succ]; simp
    have := hsep _ sum0 (fun m => by
      by_cases hmq : m = q
      · rw [hmq, val]; exact wq
      by_cases hmi : m = i
      · rw [hmi, val]; exact wi
      · rw [hq m hmq hmi]
        exact (same _).1 (by rw [val]; exact wi))
    apply w0
    funext j
    have := congrFun this j.succ
    simpa using this
  have done : ∀ x y z : List ℤ, (∀ i, a i ∈ [x, y, z]) → (∀ h ∈ [x, y, z], ∃ i, h = a i) →
      ok4 x y z = true → ∃ p ∈ lam4, μ = vecL 4 lamD4 p := by
    intro x y z mem sub hok
    have s1 : ∀ w : Fin 4 → ℚ, ∑ j, w j = 0 →
        (∀ h ∈ [x, y, z], dot (fun j => (vecZ 4 h j : ℚ)) w = 0) → w = 0 :=
      fun w hw hall => hsep w hw (fun i => (hiff i w).1 (hall _ (mem i)))
    have s2 : ∀ h ∈ [x, y, z], dot (fun j => (vecZ 4 h j : ℚ)) μ = 0 := by
      intro h hh
      obtain ⟨i, rfl⟩ := sub h hh
      exact (hiff i μ).2 (hH i).2
    have s3 : ∀ h ∈ [x, y, z], h.length = 4 := by
      intro h hh
      obtain ⟨i, rfl⟩ := sub h hh
      exact reps_len4 _ (ha i)
    simp only [ok4, Bool.or_eq_true, List.any_eq_true] at hok
    rcases hok with h | ⟨v, hv, h⟩
    · exact sol_mem lamD4 (by decide) lam4 _ _ (cof4_len _ _ _) μ hpos hsum s2 s1 s3 h
    · refine (ker_absurd _ v ?_ s1 s3 h).elim
      rcases List.mem_cons.1 hv with rfl | hv
      · exact cof4_len _ _ _
      rcases List.mem_cons.1 hv with rfl | hv
      · exact cof4_len _ _ _
      rcases List.mem_cons.1 hv with rfl | hv
      · exact cof4_len _ _ _
      rcases List.mem_append.1 hv with hv | hv
      · obtain ⟨e, -, hv⟩ := List.mem_flatMap.1 hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl <;> exact cof4_len _ _ _
      · obtain ⟨e, -, hv⟩ := List.mem_flatMap.1 hv
        obtain ⟨e', -, rfl⟩ := List.mem_map.1 hv
        exact cof4_len _ _ _
  let Q : List ℤ → List ℤ → List ℤ → Prop := fun x y z =>
    (∀ i, a i ∈ [x, y, z]) → (∀ h ∈ [x, y, z], ∃ i, h = a i) → ∃ p ∈ lam4, μ = vecL 4 lamD4 p
  have q : Q (a 0) (a 1) (a 2) := by
    refine triplesAll_spec ok4 Q ?_ ?_ (fun x y z h mem sub => done x y z mem sub h) _ check4_true
      _ (ha 0) _ (ha 1) _ (ha 2) (hne 0 1 (by decide)) (hne 0 2 (by decide)) (hne 1 2 (by decide))
    · intro x y z h mem sub
      have e : ∀ t : List ℤ, t ∈ [x, y, z] ↔ t ∈ [y, x, z] := by
        intro t; simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto
      exact h (fun i => (e _).2 (mem i)) (fun t ht => sub t ((e t).1 ht))
    · intro x y z h mem sub
      have e : ∀ t : List ℤ, t ∈ [x, y, z] ↔ t ∈ [x, z, y] := by
        intro t; simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto
      exact h (fun i => (e _).2 (mem i)) (fun t ht => sub t ((e t).1 ht))
  refine q (fun i => by fin_cases i <;> simp) (fun h hh => ?_)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl
  exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]

/-! ## the statement used by the closure lemma -/

/-- label `L` (a bit mask) receives weight `lsum l L` -/
def lsum (l : Fin r → ℚ) (L : ℕ) : ℚ := ∑ j : Fin r, if L.testBit j then l j else 0

theorem lam_bound (hr : r = 3 ∨ r = 4) (l : Fin r → ℚ) (hpos : ∀ j, 0 ≤ l j)
    (hsum : ∑ j, l j = 1) (g : Fin r → ℚ) (B : ℚ)
    (h : ∀ p ∈ lamList r, (∀ L M : ℕ, lsum l L ≤ lsum l M →
        lsum (vecL r (lamD r) p) L ≤ lsum (vecL r (lamD r) p) M) → dot g (vecL r (lamD r) p) ≤ B) :
    dot g l ≤ B := by
  classical
  set Z := (signsF r).filter (fun h => dotR h l ≤ 0) with hZ
  have memS : ∀ j : Fin r, Pi.single j (-1) ∈ signsF r := by
    intro j
    refine vals_mem_signsF hr _ (fun i => ?_)
    by_cases h : i = j
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  have hneg : ∀ j : Fin r, Pi.single j (-1) ∈ Z := fun j =>
    Finset.mem_filter.2 ⟨memS j, by rw [dotR_single]; linarith [hpos j]⟩
  have hl : InP Z l := ⟨hsum, fun h hh => (Finset.mem_filter.1 hh).2⟩
  have nonneg : ∀ μ, InP Z μ → ∀ j, 0 ≤ μ j := by
    intro μ hμ j
    have := hμ.2 _ (hneg j)
    rw [dotR_single] at this
    linarith
  refine vertex_bound Z hneg g B (fun μ hμ hrig => ?_) l hl
  have hZs : Z ⊆ signsF r := Finset.filter_subset _ _
  have listed : ∃ p ∈ lamList r, μ = vecL r (lamD r) p := by
    rcases hr with rfl | rfl
    · exact rigid_mem3 Z hZs μ hμ.1 (nonneg μ hμ) hrig
    · exact rigid_mem4 Z hZs μ hμ.1 (nonneg μ hμ) hrig
  obtain ⟨p, hp, rfl⟩ := listed
  refine h p hp (fun L M hLM => ?_)
  set w : Fin r → ℤ := fun j => (if L.testBit j then 1 else 0) - (if M.testBit j then 1 else 0) with hw
  have hd : ∀ ν : Fin r → ℚ, dotR w ν = lsum ν L - lsum ν M := by
    intro ν
    unfold dotR dot lsum
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [w]
    split_ifs <;> simp
  have hZw : w ∈ Z := by
    refine Finset.mem_filter.2 ⟨?_, by rw [hd]; linarith⟩
    refine vals_mem_signsF hr _ (fun j => ?_)
    simp only [w]
    split_ifs <;> simp
  have := hμ.2 w hZw
  rw [hd] at this
  linarith

end Cert087
