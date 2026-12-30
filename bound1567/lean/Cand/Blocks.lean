import Nine.Defs
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Push

/-!
# The two ingredients of the cover rule

* `blocks`: `s` anchors with empty common intersection and `n ≤ 7 - s` blocks of at most `M` points
  covering all two-point transversals of the anchors do not exist (as in `Paper156977/Blocks.lean`,
  for an arbitrary budget `M`).
* `farkas` and `fractional`: if every price vector is paid for, the points can be distributed
  fractionally among the blocks (linear programming duality, proved by Fourier–Motzkin elimination).
-/

namespace Cand

open Finset

variable {α : Type*} [DecidableEq α]

/-! ## splitting sets into pieces -/

/-- load of block `j` coming from a list of pieces `(set of blocks, number of points)` -/
def ld {n : ℕ} (ps : List (Finset (Fin n) × ℕ)) (j : Fin n) : ℕ :=
  (ps.map fun p => if j ∈ p.1 then p.2 else 0).sum

/-- total number of points provided for by a list of pieces -/
def tot {n : ℕ} (ps : List (Finset (Fin n) × ℕ)) : ℕ := (ps.map Prod.snd).sum

theorem ld_cons {n : ℕ} (p : Finset (Fin n) × ℕ) (ps) (j : Fin n) :
    ld (p :: ps) j = (if j ∈ p.1 then p.2 else 0) + ld ps j := by simp [ld]
theorem tot_cons {n : ℕ} (p : Finset (Fin n) × ℕ) (ps) : tot (p :: ps) = p.2 + tot ps := by
  simp [tot]

theorem split_set {n : ℕ} : ∀ (ps : List (Finset (Fin n) × ℕ)) (S : Finset α), S.card ≤ tot ps →
    ∃ B : Fin n → Finset α, (∀ j, (B j).card ≤ ld ps j) ∧ ∀ x ∈ S, ∃ p ∈ ps, ∀ j ∈ p.1, x ∈ B j
  | [], S, h => by
      refine ⟨fun _ => ∅, fun j => by simp, fun x hx => ?_⟩
      have : S = ∅ := Finset.card_eq_zero.1 (by simpa [tot] using h)
      simp [this] at hx
  | p :: ps, S, h => by
      obtain ⟨Y, hY, hYc⟩ := Finset.exists_subset_card_eq (s := S) (n := min p.2 S.card)
        (Nat.min_le_right _ _)
      have h1 : (S \ Y).card ≤ tot ps := by
        have h2 := Finset.card_sdiff_add_card_eq_card hY
        rw [tot_cons] at h
        omega
      obtain ⟨B, hB, hx⟩ := split_set ps (S \ Y) h1
      refine ⟨fun j => (if j ∈ p.1 then Y else ∅) ∪ B j, fun j => ?_, fun x hxS => ?_⟩
      · refine le_trans (Finset.card_union_le _ _) ?_
        rw [ld_cons]
        refine Nat.add_le_add ?_ (hB j)
        split
        · omega
        · simp
      · by_cases hxY : x ∈ Y
        · exact ⟨p, List.mem_cons_self, fun j hj => by simp [hj, hxY]⟩
        · obtain ⟨q, hq, h3⟩ := hx x (Finset.mem_sdiff.2 ⟨hxS, hxY⟩)
          exact ⟨q, List.mem_cons_of_mem _ hq, fun j hj => Finset.mem_union_right _ (h3 j hj)⟩

/-- **The block lemma.** Points are grouped into cells `c : γ`; cell `c` lies in the set `X c`, its
points are in no anchor outside `sg c`, and they are spread over blocks as `ps c` says. -/
theorem blocks {H : Set (Finset α)} {M : ℕ} (hp : Nine.HasProp H 7 2)
    (hav : ∀ S : Finset α, S.card ≤ M → ∃ E ∈ H, ∀ x ∈ E, x ∉ S)
    {s n : ℕ} (hsn : s + n ≤ 7) (hs : 0 < s) (A : Fin s → Finset α)
    (hA : ∀ i, A i ∈ H) (h0 : ∀ x, ∃ i, x ∉ A i)
    {γ : Type*} [Fintype γ] (X : γ → Finset α) (sg : γ → Finset (Fin s))
    (ps : γ → List (Finset (Fin n) × ℕ))
    (hcov : ∀ i, ∀ x ∈ A i, ∃ c, x ∈ X c)
    (hsig : ∀ c, ∀ x ∈ X c, ∀ i, x ∈ A i → i ∈ sg c)
    (hcard : ∀ c, (X c).card ≤ tot (ps c))
    (hmask : ∀ c d, (∀ i, i ∈ sg c ∨ i ∈ sg d) → ∀ p ∈ ps c, ∀ q ∈ ps d, ∃ j ∈ p.1, j ∈ q.1)
    (hload : ∀ j, ∑ c, ld (ps c) j ≤ M) : False := by
  have hsplit : ∀ c, ∃ B : Fin n → Finset α, (∀ j, (B j).card ≤ ld (ps c) j) ∧
      ∀ x ∈ X c, ∃ p ∈ ps c, ∀ j ∈ p.1, x ∈ B j := fun c => split_set (ps c) (X c) (hcard c)
  choose B hB hx using hsplit
  have hD : ∀ j : Fin n, ∃ D ∈ H, ∀ x ∈ D, x ∉ univ.biUnion (fun c => B c j) := fun j =>
    hav _ (le_trans card_biUnion_le (le_trans (sum_le_sum fun c _ => hB c j) (hload j)))
  choose D hDH hDa using hD
  obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
  obtain ⟨x, y, h00, hL⟩ := hp.pair (A 0) (List.ofFn (fun i : Fin m => A i.succ) ++ List.ofFn D)
    (by simp only [List.length_append, List.length_ofFn]; omega) (hA _) (by
      intro E hE
      rcases List.mem_append.1 hE with h | h
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 h
        exact hA _
      · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 h
        exact hDH j)
  have hAxy : ∀ i, x ∈ A i ∨ y ∈ A i := fun i => by
    refine Fin.cases h00 (fun i => ?_) i
    exact hL _ (List.mem_append_left _ (List.mem_ofFn.2 ⟨i, rfl⟩))
  have hDxy : ∀ j, x ∈ D j ∨ y ∈ D j := fun j =>
    hL _ (List.mem_append_right _ (List.mem_ofFn.2 ⟨j, rfl⟩))
  have mem : ∀ u v : α, (∀ i, u ∈ A i ∨ v ∈ A i) → ∃ c, u ∈ X c := by
    intro u v huv
    obtain ⟨i, hi⟩ := h0 v
    exact hcov i u ((huv i).resolve_right hi)
  obtain ⟨c, hxc⟩ := mem x y hAxy
  obtain ⟨d, hyd⟩ := mem y x (fun i => (hAxy i).symm)
  have hsigs : ∀ i, i ∈ sg c ∨ i ∈ sg d := fun i => by
    rcases hAxy i with h | h
    · exact Or.inl (hsig c x hxc i h)
    · exact Or.inr (hsig d y hyd i h)
  obtain ⟨p, hpc, hxp⟩ := hx c x hxc
  obtain ⟨q, hqd, hyq⟩ := hx d y hyd
  obtain ⟨j, hjp, hjq⟩ := hmask c d hsigs p hpc q hqd
  have hxj : x ∈ univ.biUnion (fun c => B c j) := mem_biUnion.2 ⟨c, mem_univ _, hxp j hjp⟩
  have hyj : y ∈ univ.biUnion (fun c => B c j) := mem_biUnion.2 ⟨d, mem_univ _, hyq j hjq⟩
  rcases hDxy j with h | h
  · exact hDa j x h hxj
  · exact hDa j y h hyj

/-! ## Farkas' lemma by Fourier–Motzkin elimination -/

theorem farkas : ∀ (n : ℕ) {ι : Type} [Fintype ι] (a : ι → Fin n → ℚ) (b : ι → ℚ),
    (∀ y : ι → ℚ, (∀ i, 0 ≤ y i) → (∀ j, ∑ i, y i * a i j = 0) → 0 ≤ ∑ i, y i * b i) →
    ∃ x : Fin n → ℚ, ∀ i, ∑ j, a i j * x j ≤ b i
  | 0, ι, _, a, b, h => by
    classical
    refine ⟨Fin.elim0, fun i => ?_⟩
    have := h (Pi.single i 1) (fun k => by
      by_cases hk : k = i
      · subst hk; simp
      · simp [hk]) (fun j => j.elim0)
    simpa [Pi.single_apply] using this
  | n + 1, ι, _, a, b, h => by
    classical
    let c : ι → ℚ := fun i => a i (Fin.last n)
    let Z := {i : ι // c i = 0}
    let P := {i : ι // 0 < c i}
    let N := {i : ι // c i < 0}
    let a' : Z ⊕ (P × N) → Fin n → ℚ := fun z j =>
      match z with
      | .inl z => a z.1 j.castSucc
      | .inr (p, q) => c p.1 * a q.1 j.castSucc + (-c q.1) * a p.1 j.castSucc
    let b' : Z ⊕ (P × N) → ℚ := fun z =>
      match z with
      | .inl z => b z.1
      | .inr (p, q) => c p.1 * b q.1 + (-c q.1) * b p.1
    have hx' : ∃ x' : Fin n → ℚ, ∀ z, ∑ j, a' z j * x' j ≤ b' z := by
      refine farkas n a' b' fun y' hy' hz => ?_
      let y : ι → ℚ := fun i =>
        (∑ z : Z, if z.1 = i then y' (.inl z) else 0)
        + (∑ pq : P × N, if pq.1.1 = i then y' (.inr pq) * (-c pq.2.1) else 0)
        + (∑ pq : P × N, if pq.2.1 = i then y' (.inr pq) * c pq.1.1 else 0)
      have push : ∀ f : ι → ℚ, ∑ i, y i * f i = (∑ z : Z, y' (.inl z) * f z.1)
          + ∑ pq : P × N, y' (.inr pq) * (c pq.1.1 * f pq.2.1 + (-c pq.2.1) * f pq.1.1) := by
        intro f
        have h1 : ∀ {β : Type} [Fintype β] (g : β → ι) (w : β → ℚ),
            ∑ i, (∑ z : β, if g z = i then w z else 0) * f i = ∑ z : β, w z * f (g z) := by
          intro β _ g w
          simp only [sum_mul, ite_mul, zero_mul]
          rw [sum_comm]
          exact sum_congr rfl fun z _ => by rw [sum_ite_eq univ (g z), if_pos (mem_univ _)]
        simp only [y, add_mul, sum_add_distrib]
        rw [h1 (fun z : Z => z.1), h1 (fun pq : P × N => pq.1.1), h1 (fun pq : P × N => pq.2.1),
          add_assoc, ← sum_add_distrib]
        congr 1
        exact sum_congr rfl fun pq _ => by ring
      have hy : ∀ i, 0 ≤ y i := by
        intro i
        refine add_nonneg (add_nonneg ?_ ?_) ?_
        · exact sum_nonneg fun z _ => by split <;> [exact hy' _; exact le_rfl]
        · refine sum_nonneg fun pq _ => ?_
          split
          · exact mul_nonneg (hy' _) (by have := pq.2.2; linarith)
          · exact le_rfl
        · refine sum_nonneg fun pq _ => ?_
          split
          · exact mul_nonneg (hy' _) pq.1.2.le
          · exact le_rfl
      have hya : ∀ j : Fin (n + 1), ∑ i, y i * a i j = 0 := by
        intro j
        rw [push]
        refine Fin.lastCases ?_ (fun j => ?_) j
        · have e1 : ∑ z : Z, y' (.inl z) * a z.1 (Fin.last n) = 0 :=
            sum_eq_zero fun z _ => by
              have : a z.1 (Fin.last n) = 0 := z.2
              rw [this, mul_zero]
          have e2 : ∑ pq : P × N, y' (.inr pq) * (c pq.1.1 * a pq.2.1 (Fin.last n)
              + (-c pq.2.1) * a pq.1.1 (Fin.last n)) = 0 :=
            sum_eq_zero fun pq _ => by
              show y' (.inr pq) * (c pq.1.1 * c pq.2.1 + (-c pq.2.1) * c pq.1.1) = 0
              ring
          rw [e1, e2, add_zero]
        · have := hz j
          rw [Fintype.sum_sum_type] at this
          exact this
      have := h y hy hya
      rw [push, show (∑ z : Z, y' (.inl z) * b z.1)
          + ∑ pq : P × N, y' (.inr pq) * (c pq.1.1 * b pq.2.1 + (-c pq.2.1) * b pq.1.1)
          = ∑ z, y' z * b' z from (Fintype.sum_sum_type (fun z => y' z * b' z)).symm] at this
      exact this
    obtain ⟨x', hx'⟩ := hx'
    let r : ι → ℚ := fun i => b i - ∑ j : Fin n, a i j.castSucc * x' j
    have pair : ∀ (p : P) (q : N), r q.1 / c q.1 ≤ r p.1 / c p.1 := by
      intro p q
      have h1 := hx' (.inr (p, q))
      have h2 : ∑ j, a' (.inr (p, q)) j * x' j
          = c p.1 * ∑ j : Fin n, a q.1 j.castSucc * x' j + (-c q.1) * ∑ j : Fin n, a p.1 j.castSucc * x' j := by
        rw [mul_sum, mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun j _ => by simp only [a']; ring
      rw [h2] at h1
      simp only [b'] at h1
      have h3 : 0 ≤ c p.1 * r q.1 + (-c q.1) * r p.1 := by
        simp only [r]; nlinarith [h1]
      have hp := p.2
      have hq := q.2
      rw [div_le_iff_of_neg hq, div_mul_eq_mul_div, div_le_iff₀ hp]
      nlinarith [h3]
    have ht : ∃ t : ℚ, (∀ p : P, t ≤ r p.1 / c p.1) ∧ (∀ q : N, r q.1 / c q.1 ≤ t) := by
      by_cases hN : Nonempty N
      · have hne : (univ : Finset N).Nonempty := univ_nonempty
        exact ⟨univ.sup' hne (fun q => r q.1 / c q.1),
          fun p => sup'_le _ _ fun q _ => pair p q,
          fun q => le_sup' (fun q : N => r q.1 / c q.1) (mem_univ q)⟩
      · by_cases hP : Nonempty P
        · have hne : (univ : Finset P).Nonempty := univ_nonempty
          exact ⟨univ.inf' hne (fun p => r p.1 / c p.1),
            fun p => inf'_le (fun p : P => r p.1 / c p.1) (mem_univ p),
            fun q => absurd ⟨q⟩ hN⟩
        · exact ⟨0, fun p => absurd ⟨p⟩ hP, fun q => absurd ⟨q⟩ hN⟩
    obtain ⟨t, htP, htN⟩ := ht
    refine ⟨Fin.snoc x' t, fun i => ?_⟩
    have hsum : ∑ j, a i j * (Fin.snoc x' t : Fin (n + 1) → ℚ) j
        = (∑ j : Fin n, a i j.castSucc * x' j) + c i * t := by
      rw [Fin.sum_univ_castSucc]
      congr 1
      · exact sum_congr rfl fun j _ => by rw [Fin.snoc_castSucc]
      · rw [Fin.snoc_last]
    rw [hsum]
    rcases lt_trichotomy (c i) 0 with hc | hc | hc
    · have := htN ⟨i, hc⟩
      rw [div_le_iff_of_neg hc] at this
      simp only [r] at this
      linarith [mul_comm t (c i)]
    · have h1 := hx' (.inl ⟨i, hc⟩)
      simp only [a', b'] at h1
      rw [hc, zero_mul, add_zero]
      exact h1
    · have := htP ⟨i, hc⟩
      rw [le_div_iff₀ hc] at this
      simp only [r] at this
      linarith [mul_comm t (c i)]

/-- Farkas' lemma with an arbitrary finite set of variables -/
theorem farkas' {σ ι : Type} [Fintype σ] [Fintype ι] (a : ι → σ → ℚ) (b : ι → ℚ)
    (h : ∀ y : ι → ℚ, (∀ i, 0 ≤ y i) → (∀ v, ∑ i, y i * a i v = 0) → 0 ≤ ∑ i, y i * b i) :
    ∃ x : σ → ℚ, ∀ i, ∑ v, a i v * x v ≤ b i := by
  let e := Fintype.equivFin σ
  obtain ⟨x, hx⟩ := farkas (Fintype.card σ) (fun i j => a i (e.symm j)) b
    (fun y hy hz => h y hy fun v => by simpa using hz (e v))
  refine ⟨fun v => x (e v), fun i => ?_⟩
  have := hx i
  rw [← Equiv.sum_comp e] at this
  simpa using this

/-! ## fractional assignment -/

/-- price of the cheapest option -/
def rmin {n : ℕ} (lam : Fin n → ℚ) (os : Finset (Finset (Fin n))) : ℚ :=
  if h : os.Nonempty then os.inf' h (fun o => ∑ j ∈ o, lam j) else 0

theorem fractional {τ : Type} [Fintype τ] [DecidableEq τ] {n : ℕ} (opts : τ → Finset (Finset (Fin n)))
    (m : τ → ℚ) (C : ℚ)
    (h : ∀ lam : Fin n → ℚ, (∀ j, 0 ≤ lam j) → ∑ t, m t * rmin lam (opts t) ≤ C * ∑ j, lam j)
    (hm : ∀ t, 0 ≤ m t) :
    ∃ w : τ → Finset (Fin n) → ℚ, (∀ t o, 0 ≤ w t o) ∧
      (∀ t, (opts t).Nonempty → m t ≤ ∑ o ∈ opts t, w t o) ∧
      (∀ j, ∑ t, ∑ o ∈ (opts t).filter (fun o => j ∈ o), w t o ≤ C) := by
  classical
  -- variables: a type and one of its options; rows: signs, demands, block capacities
  let V := Σ t : τ, {o : Finset (Fin n) // o ∈ opts t}
  let D := {t : τ // (opts t).Nonempty}
  let a : V ⊕ (D ⊕ Fin n) → V → ℚ := fun r v =>
    match r with
    | .inl u => if u = v then -1 else 0
    | .inr (.inl d) => if v.1 = d.1 then -1 else 0
    | .inr (.inr j) => if j ∈ v.2.1 then 1 else 0
  let b : V ⊕ (D ⊕ Fin n) → ℚ := fun r =>
    match r with
    | .inl _ => 0
    | .inr (.inl d) => -m d.1
    | .inr (.inr _) => C
  have hx : ∃ x : V → ℚ, ∀ r, ∑ v, a r v * x v ≤ b r := by
    refine farkas' a b fun y hy hz => ?_
    let lam : Fin n → ℚ := fun j => y (.inr (.inr j))
    let mu : D → ℚ := fun d => y (.inr (.inl d))
    have hmu : ∀ d : D, mu d ≤ rmin lam (opts d.1) := by
      intro d
      rw [rmin, dif_pos d.2]
      refine le_inf' _ _ fun o ho => ?_
      have := hz ⟨d.1, o, ho⟩
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at this
      have e1 : ∑ u : V, y (.inl u) * a (.inl u) ⟨d.1, o, ho⟩ = - y (.inl ⟨d.1, o, ho⟩) := by
        simp only [a, mul_ite, mul_neg, mul_one, mul_zero]
        rw [sum_ite_eq' univ (⟨d.1, o, ho⟩ : V), if_pos (mem_univ _)]
      have e2 : ∑ d' : D, y (.inr (.inl d')) * a (.inr (.inl d')) ⟨d.1, o, ho⟩ = - mu d := by
        rw [sum_eq_single d]
        · simp [a, mu]
        · intro d' _ hd'
          have : d.1 ≠ d'.1 := fun e => hd' (Subtype.ext e.symm)
          simp [a, this]
        · intro h; exact absurd (mem_univ _) h
      have e3 : ∑ j, y (.inr (.inr j)) * a (.inr (.inr j)) ⟨d.1, o, ho⟩ = ∑ j ∈ o, lam j := by
        simp only [a, lam, mul_ite, mul_one, mul_zero]
        rw [sum_ite_mem, univ_inter]
      rw [e1, e2, e3] at this
      have := hy (.inl ⟨d.1, o, ho⟩)
      linarith
    have hsum : ∑ d : D, mu d * m d.1 ≤ C * ∑ j, lam j := by
      refine le_trans ?_ (h lam fun j => hy _)
      have h1 : ∑ d : D, mu d * m d.1 ≤ ∑ d : D, m d.1 * rmin lam (opts d.1) :=
        sum_le_sum fun d _ => by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hmu d) (hm _)
      refine le_trans h1 ?_
      have h2 : ∑ t, m t * rmin lam (opts t)
          = ∑ t ∈ univ.filter (fun t => (opts t).Nonempty), m t * rmin lam (opts t) := by
        refine (sum_filter_of_ne fun t _ ht => ?_).symm
        by_contra hc
        exact ht (by rw [rmin, dif_neg hc, mul_zero])
      rw [h2]
      exact le_of_eq (sum_subtype (univ.filter (fun t => (opts t).Nonempty)) (by simp)
        (fun t => m t * rmin lam (opts t))).symm
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    have e1 : ∑ u : V, y (.inl u) * b (.inl u) = 0 := sum_eq_zero fun u _ => by simp [b]
    have e2 : ∑ d : D, y (.inr (.inl d)) * b (.inr (.inl d)) = - ∑ d : D, mu d * m d.1 := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun d _ => by simp [b, mu]
    have e3 : ∑ j, y (.inr (.inr j)) * b (.inr (.inr j)) = C * ∑ j, lam j := by
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by simp [b, lam, mul_comm]
    rw [e1, e2, e3]
    linarith
  obtain ⟨x, hx⟩ := hx
  let w : τ → Finset (Fin n) → ℚ := fun t o => if ho : o ∈ opts t then x ⟨t, o, ho⟩ else 0
  have hx0 : ∀ v : V, 0 ≤ x v := by
    intro v
    have := hx (.inl v)
    simp only [a, b, ite_mul, neg_mul, one_mul, zero_mul] at this
    rw [sum_ite_eq univ v, if_pos (mem_univ _)] at this
    linarith
  have hsumV : ∀ f : V → ℚ, ∑ v : V, f v = ∑ t, ∑ o : {o // o ∈ opts t}, f ⟨t, o⟩ := fun f => by
    exact Fintype.sum_sigma f
  have hw_sum : ∀ t (p : Finset (Fin n) → Prop) [DecidablePred p],
      ∑ o ∈ (opts t).filter p, w t o = ∑ o : {o // o ∈ opts t}, if p o.1 then x ⟨t, o⟩ else 0 := by
    intro t p _
    rw [sum_filter, sum_subtype (opts t) (fun _ => Iff.rfl) (fun o => if p o then w t o else 0)]
    refine sum_congr rfl fun o _ => ?_
    simp only [w, dif_pos o.2]
  refine ⟨w, fun t o => ?_, fun t ht => ?_, fun j => ?_⟩
  · simp only [w]; split
    · exact hx0 _
    · exact le_rfl
  · have := hx (.inr (.inl ⟨t, ht⟩))
    simp only [a, b, ite_mul, neg_mul, one_mul, zero_mul] at this
    rw [hsumV] at this
    rw [sum_eq_single t] at this
    · have e : ∑ o ∈ opts t, w t o = ∑ o : {o // o ∈ opts t}, x ⟨t, o⟩ := by
        have := hw_sum t (fun _ => True)
        simpa using this
      simp only [if_true, sum_neg_distrib] at this
      rw [e]; linarith
    · intro t' _ ht'
      exact sum_eq_zero fun o _ => by simp [ht']
    · intro h; exact absurd (mem_univ _) h
  · have := hx (.inr (.inr j))
    simp only [a, b, ite_mul, one_mul, zero_mul] at this
    rw [hsumV] at this
    refine le_trans (le_of_eq ?_) this
    exact sum_congr rfl fun t _ => hw_sum t (fun o => j ∈ o)

end Cand
