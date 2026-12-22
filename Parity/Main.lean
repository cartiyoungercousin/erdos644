import Parity.Statement
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel

/-!
# F₂-quotient families: `4 τ ≤ 3k + 12d + 27`, given three-base packing

Outline.
* `cover_succ`      : property (6,2) gives `τ ≤ k + 1` (used when `k ≤ 3d + 3`).
* `exists_good`     : delete few points until Edmonds' condition for three bases holds.
* `exists_pairs`    : Lemma A, disjoint pairs with independent differences.
* `exists_target`   : swap inside pairs to reach a given label sum.
* `exists_classes`  : seven colour classes of equal size, three of them containing the bases.
* `parity_bound_of` : the Fano colouring.

Each point `x` gets the lifted label `(1, σ x)`, so that linear rank is affine dimension plus one.
`Nine.HasProp` allows repeated members, so the seven sets of a colouring need not be distinct.
-/

namespace Parity

/-! The helper lemmas live in `Parity.Bound`, so their names cannot clash with other modules. -/
namespace Bound

set_option linter.unusedSectionVars false

variable {α : Type*} [DecidableEq α]

/-! ## The bound `τ ≤ k + 1` -/

theorem cover_succ {H : Set (Finset α)} {k : ℕ} (hu : Nine.IsUniform H k)
    (h : Nine.HasProp H 7 2) : Nine.Coverable H (k + 1) := by
  by_cases hint : ∀ A ∈ H, ∀ B ∈ H, (A ∩ B).Nonempty
  · by_cases hne : ∃ A, A ∈ H
    · obtain ⟨A, hA⟩ := hne
      exact ⟨A, by rw [hu A hA]; omega, fun E hE => hint E hE A hA⟩
    · exact ⟨∅, by simp, fun E hE => absurd ⟨E, hE⟩ hne⟩
  · have hex : ∃ A ∈ H, ∃ B ∈ H, ¬ (A ∩ B).Nonempty := by
      by_contra hc
      refine hint fun A hA B hB => ?_
      by_contra hAB
      exact hc ⟨A, hA, B, hB, hAB⟩
    obtain ⟨A, hA, B, hB, hAB⟩ := hex
    have halve : ∀ E ∈ H, ∃ P : Fin 2 → Finset α,
        (∀ i, (P i).card ≤ (k + 1) / 2) ∧ (∀ i, P i ⊆ E) ∧ ∀ x ∈ E, ∃ i, x ∈ P i := by
      intro E hE
      have hk := hu E hE
      obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq (s := E) (n := (k + 1) / 2) (by omega)
      refine ⟨![T, E \ T], ?_, ?_, ?_⟩
      · intro i
        fin_cases i
        · simp [hTc]
        · simp [Finset.card_sdiff_of_subset hT]; omega
      · intro i
        fin_cases i
        · simpa using hT
        · simp
      · intro x hx
        by_cases hxT : x ∈ T
        · exact ⟨0, by simpa using hxT⟩
        · exact ⟨1, by simp [hx, hxT]⟩
    obtain ⟨P, hPc, hPs, hPm⟩ := halve A hA
    obtain ⟨Q, hQc, hQs, hQm⟩ := halve B hB
    by_cases hcov : ∃ i j : Fin 2, ∀ E ∈ H, (E ∩ (P i ∪ Q j)).Nonempty
    · obtain ⟨i, j, hij⟩ := hcov
      refine ⟨P i ∪ Q j, ?_, hij⟩
      have h1 := Finset.card_union_le (P i) (Q j)
      have h2 := hPc i
      have h3 := hQc j
      omega
    · have hC : ∀ i j : Fin 2, ∃ C ∈ H, ¬ (C ∩ (P i ∪ Q j)).Nonempty := by
        intro i j
        by_contra hc
        refine hcov ⟨i, j, fun E hE => ?_⟩
        by_contra hn
        exact hc ⟨E, hE, hn⟩
      let C : Fin 2 → Fin 2 → Finset α := fun i j => Classical.choose (hC i j)
      have hCH : ∀ i j, C i j ∈ H := fun i j => (Classical.choose_spec (hC i j)).1
      have hCm : ∀ i j, ¬ (C i j ∩ (P i ∪ Q j)).Nonempty :=
        fun i j => (Classical.choose_spec (hC i j)).2
      let E : Fin 7 → Finset α := ![A, B, C 0 0, C 0 1, C 1 0, C 1 1, A]
      have hE : ∀ n, E n ∈ H := by
        intro n
        fin_cases n <;> first | exact hA | exact hB | exact hCH _ _
      obtain ⟨S, hS, hhit⟩ := h E hE
      have hit : ∀ n, (E n ∩ S).Nonempty := fun n => hhit _ ⟨n, rfl⟩
      obtain ⟨a, ha⟩ : (A ∩ S).Nonempty := hit 0
      obtain ⟨b, hb⟩ : (B ∩ S).Nonempty := hit 1
      rw [Finset.mem_inter] at ha hb
      have hab : a ≠ b := by
        intro e
        exact hAB ⟨a, Finset.mem_inter.2 ⟨ha.1, e ▸ hb.1⟩⟩
      have hSab : ∀ z ∈ S, z = a ∨ z = b := by
        intro z hz
        by_contra hc
        have hsub : ({z, a, b} : Finset α) ⊆ S := by
          intro w hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl
          · exact hz
          · exact ha.2
          · exact hb.2
        have h3 : ({z, a, b} : Finset α).card = 3 :=
          Finset.card_eq_three.2 ⟨z, a, b, fun e => hc (Or.inl e), fun e => hc (Or.inr e),
            hab, rfl⟩
        have := Finset.card_le_card hsub
        omega
      obtain ⟨i, hi⟩ := hPm a ha.1
      obtain ⟨j, hj⟩ := hQm b hb.1
      have hCij : (C i j ∩ S).Nonempty := by
        have h2 : ∀ i j : Fin 2, (C i j ∩ S).Nonempty := by
          intro i j
          fin_cases i <;> fin_cases j
          · exact hit 2
          · exact hit 3
          · exact hit 4
          · exact hit 5
        exact h2 i j
      obtain ⟨z, hz⟩ := hCij
      rw [Finset.mem_inter] at hz
      refine absurd ⟨z, Finset.mem_inter.2 ⟨hz.1, Finset.mem_union.2 ?_⟩⟩ (hCm i j)
      rcases hSab z hz.2 with rfl | rfl
      · exact Or.inl hi
      · exact Or.inr hj

/-! ## Rank -/

section Rank

variable {d : ℕ} (v : α → (Fin (d + 1) → ZMod 2))

theorem vec_add_self (a : Fin (d + 1) → ZMod 2) : a + a = 0 := by
  have h : ∀ z : ZMod 2, z + z = 0 := by decide
  funext i
  exact h (a i)

theorem rk_mono {F Y : Finset α} (h : F ⊆ Y) : rk (ZMod 2) v F ≤ rk (ZMod 2) v Y :=
  Submodule.finrank_mono (Submodule.span_mono (Set.image_mono (Finset.coe_subset.2 h)))

theorem rk_le (Y : Finset α) : rk (ZMod 2) v Y ≤ d + 1 := by
  have h := Submodule.finrank_le (Submodule.span (ZMod 2) (v '' (Y : Set α)))
  rwa [Module.finrank_fin_fun] at h

theorem mem_sp {R : Finset α} {x : α} (hx : x ∈ R) :
    v x ∈ Submodule.span (ZMod 2) (v '' (R : Set α)) :=
  Submodule.subset_span ⟨x, hx, rfl⟩

/-- Delete at most `3·(drop in rank)` points until Edmonds' condition holds. -/
theorem exists_good (Y : Finset α) : ∃ Y' ⊆ Y,
    (Y \ Y').card + 3 * rk (ZMod 2) v Y' ≤ 3 * rk (ZMod 2) v Y ∧
    ∀ F ⊆ Y', 3 * (rk (ZMod 2) v Y' - rk (ZMod 2) v F) ≤ (Y' \ F).card := by
  induction Y using Finset.strongInduction with
  | _ Y ih =>
    by_cases hY : ∀ F ⊆ Y, 3 * (rk (ZMod 2) v Y - rk (ZMod 2) v F) ≤ (Y \ F).card
    · exact ⟨Y, subset_rfl, by simp, hY⟩
    · have : ∃ F ⊆ Y, (Y \ F).card < 3 * (rk (ZMod 2) v Y - rk (ZMod 2) v F) := by
        by_contra hc
        refine hY fun F hF => ?_
        by_contra hn
        exact hc ⟨F, hF, by omega⟩
      obtain ⟨F, hF, hlt⟩ := this
      have hne : F ≠ Y := by
        rintro rfl
        omega
      obtain ⟨Y', hY', hcard, hgood⟩ := ih F (hF.ssubset_of_ne hne)
      refine ⟨Y', hY'.trans hF, ?_, hgood⟩
      have h1 := Finset.card_sdiff_add_card_eq_card hF
      have h2 := Finset.card_sdiff_add_card_eq_card hY'
      have h3 := Finset.card_sdiff_add_card_eq_card (hY'.trans hF)
      have h4 := rk_mono v hF
      omega

/-! ## Lemma A -/

/-- `m` disjoint pairs `(a i, b i)` in `R` with linearly independent differences. -/
structure Pairs (R : Finset α) (m : ℕ) (a b : Fin m → α) : Prop where
  inj_a : Function.Injective a
  inj_b : Function.Injective b
  ne : ∀ i j, a i ≠ b j
  mem_a : ∀ i, a i ∈ R
  mem_b : ∀ i, b i ∈ R
  indep : LinearIndependent (ZMod 2) (fun i => v (a i) + v (b i))

/-- The part of the span of the labels on `R` with first coordinate `0`. -/
def flatPart (R : Finset α) : Submodule (ZMod 2) (Fin (d + 1) → ZMod 2) :=
  Submodule.span (ZMod 2) (v '' (R : Set α)) ⊓ LinearMap.ker (LinearMap.proj 0)

variable (hv : ∀ x, v x 0 = 1)

include hv in
theorem finrank_flatPart_lt {R : Finset α} (hR : R.Nonempty) :
    Module.finrank (ZMod 2) (flatPart v R) < rk (ZMod 2) v R := by
  obtain ⟨x, hx⟩ := hR
  refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne inf_le_left fun e => ?_)
  have h1 : v x ∈ flatPart v R := by
    rw [flatPart] at e ⊢
    rw [e]
    exact mem_sp v hx
  have h2 : v x 0 = 0 := (Submodule.mem_inf.1 h1).2
  rw [hv x] at h2
  exact one_ne_zero h2

include hv in
theorem diff_mem_flatPart {R : Finset α} {x y : α} (hx : x ∈ R) (hy : y ∈ R) :
    v x + v y ∈ flatPart v R := by
  refine Submodule.mem_inf.2 ⟨add_mem (mem_sp v hx) (mem_sp v hy), ?_⟩
  have h : (1 : ZMod 2) + 1 = 0 := by decide
  show v x 0 + v y 0 = 0
  rw [hv, hv, h]

/-- Add one more pair, when `x, y` are unused and their difference is new. -/
theorem pairs_snoc {R : Finset α} {m : ℕ} {a b : Fin m → α} (P : Pairs v R m a b) {x y : α}
    (hx : x ∈ R) (hy : y ∈ R) (hxy : x ≠ y) (hxa : ∀ i, a i ≠ x) (hxb : ∀ i, b i ≠ x)
    (hya : ∀ i, a i ≠ y) (hyb : ∀ i, b i ≠ y)
    (hind : v x + v y ∉ Submodule.span (ZMod 2) (Set.range fun i => v (a i) + v (b i))) :
    Pairs v R (m + 1) (Fin.snoc a x) (Fin.snoc b y) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Fin.snoc_injective_of_injective P.inj_a (fun ⟨i, hi⟩ => hxa i hi)
  · exact Fin.snoc_injective_of_injective P.inj_b (fun ⟨i, hi⟩ => hyb i hi)
  · intro i j
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => simpa using hxy
      | cast j => simpa using (hxb j).symm
    | cast i =>
      induction j using Fin.lastCases with
      | last => simpa using hya i
      | cast j => simpa using P.ne i j
  · intro i
    induction i using Fin.lastCases with
    | last => simpa using hx
    | cast i => simpa using P.mem_a i
  · intro i
    induction i using Fin.lastCases with
    | last => simpa using hy
    | cast i => simpa using P.mem_b i
  · have e : (fun i : Fin (m + 1) => v ((Fin.snoc a x : Fin (m + 1) → α) i) +
          v ((Fin.snoc b y : Fin (m + 1) → α) i)) =
        Fin.snoc (fun i => v (a i) + v (b i)) (v x + v y) := by
      funext i
      induction i using Fin.lastCases with
      | last => simp
      | cast i => simp
    rw [e]
    exact linearIndependent_finSnoc.2 ⟨P.indep, hind⟩

/-- Lemma A, the augmentation step. -/
theorem pairs_step {R : Finset α} {m : ℕ} {a b : Fin m → α} (P : Pairs v R m a b)
    (hm : m + 1 < rk (ZMod 2) v R) (hR : 2 * m + 3 ≤ R.card) :
    ∃ a' b' : Fin (m + 1) → α, Pairs v R (m + 1) a' b' := by
  let δ : Fin m → (Fin (d + 1) → ZMod 2) := fun i => v (a i) + v (b i)
  let D := Submodule.span (ZMod 2) (Set.range δ)
  let T := R \ (Finset.univ.image a ∪ Finset.univ.image b)
  have hT : ∀ x, x ∈ T ↔ x ∈ R ∧ (∀ i, a i ≠ x) ∧ ∀ i, b i ≠ x := by
    intro x
    simp [T]
  have hTc : 2 < T.card := by
    have h1 := Finset.le_card_sdiff (Finset.univ.image a ∪ Finset.univ.image b) R
    have h2 := Finset.card_union_le (Finset.univ.image a) (Finset.univ.image b)
    have h3 := Finset.card_image_le (s := Finset.univ) (f := a)
    have h4 := Finset.card_image_le (s := Finset.univ) (f := b)
    simp only [Finset.card_univ, Fintype.card_fin] at h3 h4
    show 2 < (R \ (Finset.univ.image a ∪ Finset.univ.image b)).card
    omega
  by_cases hnew : ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ v x + v y ∉ D
  · obtain ⟨x, hx, y, hy, hxy, hind⟩ := hnew
    rw [hT] at hx hy
    exact ⟨_, _, pairs_snoc v P hx.1 hy.1 hxy hx.2.1 hx.2.2 hy.2.1 hy.2.2 hind⟩
  have hold : ∀ x ∈ T, ∀ y ∈ T, v x + v y ∈ D := by
    intro x hx y hy
    by_cases hxy : x = y
    · subst hxy
      rw [vec_add_self]
      exact zero_mem _
    · by_contra hc
      exact hnew ⟨x, hx, y, hy, hxy, hc⟩
  obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card_iff.1 hTc
  let c := v x
  let E := Submodule.span (ZMod 2) {c} ⊔ D
  -- some point of `R` lies outside the span of `c` and `D`
  obtain ⟨w, hwR, hwE⟩ : ∃ w ∈ R, v w ∉ E := by
    by_contra hc
    have hle : Submodule.span (ZMod 2) (v '' (R : Set α)) ≤ E := by
      rw [Submodule.span_le]
      rintro _ ⟨w, hw, rfl⟩
      by_contra hn
      exact hc ⟨w, hw, hn⟩
    have h1 := Submodule.finrank_mono hle
    have h2 := Submodule.finrank_add_le_finrank_add_finrank (Submodule.span (ZMod 2) {c}) D
    have h3 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {c}) ≤ 1 := by
      have := finrank_span_le_card (R := ZMod 2) ({c} : Set (Fin (d + 1) → ZMod 2))
      simpa using this
    have h4 : Module.finrank (ZMod 2) D = m := by
      have := finrank_span_eq_card P.indep
      simpa [D, δ] using this
    change rk (ZMod 2) v R ≤ Module.finrank (ZMod 2) E at h1
    change Module.finrank (ZMod 2) E ≤ _ at h2
    omega
  have hcE : c ∈ E := Submodule.mem_sup_left (Submodule.mem_span_singleton_self c)
  have hDE : D ≤ E := le_sup_right
  have hwT : w ∉ T := by
    intro hw
    refine hwE ?_
    have h1 : v w + c ∈ E := hDE (hold w hw x hx)
    have h2 := add_mem h1 hcE
    rwa [add_assoc, vec_add_self, add_zero] at h2
  obtain ⟨i, hi⟩ : ∃ i, a i = w ∨ b i = w := by
    by_contra hc
    refine hwT ((hT w).2 ⟨hwR, fun i e => hc ⟨i, Or.inl e⟩, fun i e => hc ⟨i, Or.inr e⟩⟩)
  have hδD : ∀ j, δ j ∈ D := fun j => Submodule.subset_span ⟨j, rfl⟩
  -- so the first point of pair `i` is outside as well
  have haE : v (a i) ∉ E := by
    rcases hi with h | h
    · rwa [h]
    · intro ha
      refine hwE ?_
      have h2 := add_mem (hDE (hδD i)) ha
      have e : δ i + v (a i) = v w := by
        show v (a i) + v (b i) + v (a i) = v w
        rw [h, add_comm (v (a i)) (v w), add_assoc, vec_add_self, add_zero]
      rwa [e] at h2
  -- the span of the other differences
  let D' := Submodule.span (ZMod 2) (δ '' {j | j ≠ i})
  have hD'D : D' ≤ D := Submodule.span_mono (Set.image_subset_range _ _)
  have hδi : δ i ∉ D' := P.indep.notMem_span_image (by simp)
  have hsplit : ∀ u ∈ D, u ∉ D' → u + δ i ∈ D' := by
    intro u hu hu'
    have hr : Set.range δ = insert (δ i) (δ '' {j | j ≠ i}) := by
      ext t
      constructor
      · rintro ⟨j, rfl⟩
        by_cases hj : j = i
        · exact Or.inl (by rw [hj])
        · exact Or.inr ⟨j, hj, rfl⟩
      · rintro (rfl | ⟨j, _, rfl⟩)
        · exact ⟨i, rfl⟩
        · exact ⟨j, rfl⟩
    have hu2 : u ∈ Submodule.span (ZMod 2) (insert (δ i) (δ '' {j | j ≠ i})) := hr ▸ hu
    obtain ⟨k, z', hz', e⟩ := Submodule.mem_span_insert.1 hu2
    have hk : ∀ k : ZMod 2, k = 0 ∨ k = 1 := by decide
    rcases hk k with rfl | rfl
    · rw [zero_smul, zero_add] at e
      exact absurd (e ▸ hz') hu'
    · rw [one_smul] at e
      rw [e, add_comm (δ i) z', add_assoc, vec_add_self, add_zero]
      exact hz'
  -- two unused points whose difference lies in `D'`
  obtain ⟨s, t, hs, ht, hst, hstD⟩ : ∃ s t, s ∈ T ∧ t ∈ T ∧ s ≠ t ∧ v s + v t ∈ D' := by
    by_cases h1 : v x + v y ∈ D'
    · exact ⟨x, y, hx, hy, hxy, h1⟩
    by_cases h2 : v x + v z ∈ D'
    · exact ⟨x, z, hx, hz, hxz, h2⟩
    refine ⟨y, z, hy, hz, hyz, ?_⟩
    have h3 := add_mem (hsplit _ (hold x hx y hy) h1) (hsplit _ (hold x hx z hz) h2)
    have e : v x + v y + δ i + (v x + v z + δ i) =
        v y + v z + ((v x + v x) + (δ i + δ i)) := by abel
    rwa [e, vec_add_self, vec_add_self, add_zero, add_zero] at h3
  have hsT := (hT s).1 hs
  have htT := (hT t).1 ht
  have hsc : v s + c ∈ D := hold s hs x hx
  let b0 := Function.update b i s
  let a' : Fin (m + 1) → α := Fin.snoc a (b i)
  let b' : Fin (m + 1) → α := Fin.snoc b0 t
  have hb0 : ∀ j, b0 j = if j = i then s else b j := fun j => Function.update_apply b i s j
  refine ⟨a', b', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Fin.snoc_injective_of_injective P.inj_a (fun ⟨j, hj⟩ => P.ne j i hj)
  · refine Fin.snoc_injective_of_injective (fun j k e => ?_) ?_
    · rw [hb0, hb0] at e
      split_ifs at e with h1 h2 h2
      · rw [h1, h2]
      · exact absurd e.symm (hsT.2.2 k)
      · exact absurd e (hsT.2.2 j)
      · exact P.inj_b e
    · rintro ⟨j, hj⟩
      rw [hb0] at hj
      split_ifs at hj
      · exact hst hj
      · exact htT.2.2 j hj
  · intro j k
    induction j using Fin.lastCases with
    | last =>
      induction k using Fin.lastCases with
      | last => simpa [a', b'] using htT.2.2 i
      | cast k =>
        simp only [a', b', Fin.snoc_last, Fin.snoc_castSucc, hb0]
        split_ifs with h
        · exact hsT.2.2 i
        · exact fun e => h (P.inj_b e).symm
    | cast j =>
      induction k using Fin.lastCases with
      | last => simpa [a', b'] using htT.2.1 j
      | cast k =>
        simp only [a', b', Fin.snoc_castSucc, hb0]
        split_ifs with h
        · exact hsT.2.1 j
        · exact P.ne j k
  · intro j
    induction j using Fin.lastCases with
    | last => simpa [a'] using P.mem_b i
    | cast j => simpa [a'] using P.mem_a j
  · intro j
    induction j using Fin.lastCases with
    | last => simpa [b'] using htT.1
    | cast j =>
      simp only [b', Fin.snoc_castSucc, hb0]
      split_ifs
      · exact hsT.1
      · exact P.mem_b j
  · -- independence: the new differences span strictly more than `D`
    rw [linearIndependent_iff_card_le_finrank_span, Fintype.card_fin]
    let δ' : Fin (m + 1) → (Fin (d + 1) → ZMod 2) := fun j => v (a' j) + v (b' j)
    let G := Submodule.span (ZMod 2) (Set.range δ')
    have hG : ∀ j, δ' j ∈ G := fun j => Submodule.subset_span ⟨j, rfl⟩
    have hother : ∀ j, j ≠ i → δ' j.castSucc = δ j := by
      intro j hj
      simp [δ', δ, a', b', hb0, hj]
    have he1 : δ' i.castSucc = v (a i) + v s := by simp [δ', a', b', hb0]
    have he2 : δ' (Fin.last m) = v (b i) + v t := by simp [δ', a', b']
    have hD'G : D' ≤ G := by
      rw [Submodule.span_le]
      rintro _ ⟨j, hj, rfl⟩
      rw [← hother j hj]
      exact hG _
    have hδiG : δ i ∈ G := by
      have h1 := add_mem (add_mem (hG i.castSucc) (hG (Fin.last m))) (hD'G hstD)
      rw [he1, he2] at h1
      have e : v (a i) + v s + (v (b i) + v t) + (v s + v t) =
          v (a i) + v (b i) + ((v s + v s) + (v t + v t)) := by abel
      rwa [e, vec_add_self, vec_add_self, add_zero, add_zero] at h1
    have hDG : D ≤ G := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      by_cases hj : j = i
      · rw [hj]; exact hδiG
      · rw [← hother j hj]; exact hG _
    have he1D : v (a i) + v s ∉ D := by
      intro he
      refine haE ?_
      have h1 := add_mem (hDE he) (add_mem (hDE hsc) hcE)
      have e : v (a i) + v s + (v s + c + c) = v (a i) + ((v s + v s) + (c + c)) := by abel
      rwa [e, vec_add_self, vec_add_self, add_zero, add_zero] at h1
    have hlt : D < G := lt_of_le_of_ne hDG fun e => he1D (e ▸ he1 ▸ hG i.castSucc)
    have h1 := Submodule.finrank_lt_finrank_of_lt hlt
    have h4 : Module.finrank (ZMod 2) D = m := by
      have := finrank_span_eq_card P.indep
      simpa [D, δ] using this
    show m + 1 ≤ Module.finrank (ZMod 2) G
    omega

include hv in
/-- Lemma A. -/
theorem exists_pairs {R : Finset α} {u : ℕ} (hu : u + 1 = rk (ZMod 2) v R)
    (hR : 2 * u + 1 ≤ R.card) : ∃ a b : Fin u → α, Pairs v R u a b := by
  have key : ∀ m ≤ u, ∃ a b : Fin m → α, Pairs v R m a b := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
        fun i => i.elim0, fun i => i.elim0, linearIndependent_empty_type⟩
    | succ m ih =>
      intro hm
      obtain ⟨a, b, P⟩ := ih (by omega)
      exact pairs_step v P (by omega) (by omega)
  exact key u le_rfl

include hv in
/-- A `k`-subset of `R` with the same label sum as a given `k`-set. -/
theorem exists_target {R A : Finset α} {k : ℕ} (hA : A.card = k) (h1 : 1 ≤ rk (ZMod 2) v R)
    (hk : rk (ZMod 2) v R ≤ k) (hR : k + rk (ZMod 2) v R ≤ R.card + 1)
    (hAR : ∀ x ∈ A, v x ∈ Submodule.span (ZMod 2) (v '' (R : Set α))) :
    ∃ B ⊆ R, B.card = k ∧ ∑ x ∈ B, v x = ∑ x ∈ A, v x := by
  obtain ⟨u, hu⟩ : ∃ u, u + 1 = rk (ZMod 2) v R := ⟨rk (ZMod 2) v R - 1, by omega⟩
  obtain ⟨a, b, P⟩ := exists_pairs v hv hu (by omega)
  -- the points outside the pairs
  have himA : (Finset.univ.image a).card = u := by
    rw [Finset.card_image_of_injective _ P.inj_a, Finset.card_univ, Fintype.card_fin]
  have himB : (Finset.univ.image b).card = u := by
    rw [Finset.card_image_of_injective _ P.inj_b, Finset.card_univ, Fintype.card_fin]
  have hfree : k - u ≤ (R \ (Finset.univ.image a ∪ Finset.univ.image b)).card := by
    have h2 := Finset.le_card_sdiff (Finset.univ.image a ∪ Finset.univ.image b) R
    have h3 := Finset.card_union_le (Finset.univ.image a) (Finset.univ.image b)
    omega
  obtain ⟨W, hW, hWc⟩ := Finset.exists_subset_card_eq hfree
  have hWm : ∀ x ∈ W, x ∈ R ∧ (∀ i, a i ≠ x) ∧ ∀ i, b i ≠ x := by
    intro x hx
    have := hW hx
    simpa using this
  -- choosing one point of each pair gives a `k`-subset of `R`
  have hsel : ∀ I : Finset (Fin u), ∃ B ⊆ R, B.card = k ∧
      ∑ x ∈ B, v x = ∑ i, v (a i) + ∑ x ∈ W, v x + ∑ i ∈ I, (v (a i) + v (b i)) := by
    intro I
    let g : Fin u → α := fun i => if i ∈ I then b i else a i
    have hg : Function.Injective g := by
      intro i j e
      simp only [g] at e
      split_ifs at e with hi hj hj
      · exact P.inj_b e
      · exact absurd e.symm (P.ne j i)
      · exact absurd e (P.ne i j)
      · exact P.inj_a e
    have hdis : Disjoint (Finset.univ.image g) W := by
      rw [Finset.disjoint_left]
      intro x hx hxW
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
      have h := hWm _ hxW
      by_cases hi : i ∈ I
      · exact h.2.2 i (by simp [g, hi])
      · exact h.2.1 i (by simp [g, hi])
    refine ⟨Finset.univ.image g ∪ W, ?_, ?_, ?_⟩
    · refine Finset.union_subset (fun x hx => ?_) (fun x hx => (hWm x hx).1)
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
      simp only [g]
      split_ifs
      · exact P.mem_b i
      · exact P.mem_a i
    · rw [Finset.card_union_of_disjoint hdis, Finset.card_image_of_injective _ hg,
        Finset.card_univ, Fintype.card_fin, hWc]
      omega
    · rw [Finset.sum_union hdis, Finset.sum_image (fun i _ j _ e => hg e)]
      have hg' : ∀ i, v (g i) = v (a i) + (if i ∈ I then v (a i) + v (b i) else 0) := by
        intro i
        simp only [g]
        split_ifs
        · rw [← add_assoc, vec_add_self, zero_add]
        · rw [add_zero]
      rw [Finset.sum_congr rfl (fun i _ => hg' i), Finset.sum_add_distrib, Finset.sum_ite_mem,
        Finset.univ_inter]
      abel
  obtain ⟨B0, hB0, hB0c, hB0s⟩ := hsel ∅
  rw [Finset.sum_empty, add_zero] at hB0s
  -- the differences span the flat part
  have hspan : Submodule.span (ZMod 2) (Set.range fun i => v (a i) + v (b i)) = flatPart v R := by
    refine Submodule.eq_of_le_of_finrank_le ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact diff_mem_flatPart v hv (P.mem_a i) (P.mem_b i)
    · have h2 := finrank_flatPart_lt v hv (R := R) (Finset.card_pos.1 (by omega))
      rw [finrank_span_eq_card P.indep, Fintype.card_fin]
      omega
  have hmem : ∑ x ∈ B0, v x + ∑ x ∈ A, v x ∈ flatPart v R := by
    refine Submodule.mem_inf.2 ⟨add_mem (sum_mem fun x hx => mem_sp v (hB0 hx)) (sum_mem hAR), ?_⟩
    have h : ∀ z : ZMod 2, z + z = 0 := by decide
    show (∑ x ∈ B0, v x + ∑ x ∈ A, v x) 0 = 0
    rw [Pi.add_apply, Finset.sum_apply, Finset.sum_apply,
      Finset.sum_congr rfl (fun x _ => hv x), Finset.sum_congr rfl (fun x (_ : x ∈ A) => hv x),
      Finset.sum_const, Finset.sum_const, hB0c, hA]
    exact h _
  rw [← hspan, Submodule.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨co, hco⟩ := hmem
  have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  let I := Finset.univ.filter fun i => co i = 1
  have hI : ∑ i ∈ I, (v (a i) + v (b i)) = ∑ x ∈ B0, v x + ∑ x ∈ A, v x := by
    rw [← hco, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases h01 (co i) with h | h <;> simp [h]
  obtain ⟨B, hB, hBc, hBs⟩ := hsel I
  refine ⟨B, hB, hBc, ?_⟩
  rw [hBs, ← hB0s, hI, ← add_assoc, vec_add_self, zero_add]

end Rank

/-! ## The colouring -/

/-- Enlarge pairwise disjoint subsets of `Y` to pairwise disjoint sets of size `c`. -/
theorem exists_classes {m c : ℕ} (Y : Finset α) (B : Fin m → Finset α) (hBY : ∀ j, B j ⊆ Y)
    (hBd : ∀ i j, i ≠ j → Disjoint (B i) (B j)) (hBc : ∀ j, (B j).card ≤ c)
    (hY : m * c ≤ Y.card) :
    ∃ C : Fin m → Finset α, (∀ j, B j ⊆ C j) ∧ (∀ j, C j ⊆ Y) ∧
      (∀ i j, i ≠ j → Disjoint (C i) (C j)) ∧ ∀ j, (C j).card = c := by
  have key : ∀ s : Finset (Fin m), ∃ C : Fin m → Finset α, (∀ j, B j ⊆ C j) ∧ (∀ j, C j ⊆ Y) ∧
      (∀ i j, i ≠ j → Disjoint (C i) (C j)) ∧ (∀ j, (C j).card ≤ c) ∧
      ∀ j ∈ s, (C j).card = c := by
    intro s
    induction s using Finset.induction with
    | empty => exact ⟨B, fun _ => subset_rfl, hBY, hBd, hBc, by simp⟩
    | insert j s hj ih =>
      obtain ⟨C, h1, h2, h3, h4, h5⟩ := ih
      let U := Finset.univ.biUnion C
      have hU : U.card + (c - (C j).card) ≤ m * c := by
        have h6 : U.card ≤ ∑ i, (C i).card := Finset.card_biUnion_le
        have h7 : ∑ i, (C i).card + (c - (C j).card) ≤ ∑ _i : Fin m, c := by
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j),
            ← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
          have h8 : ∑ i ∈ Finset.univ.erase j, (C i).card ≤ ∑ _i ∈ Finset.univ.erase j, c :=
            Finset.sum_le_sum fun i _ => h4 i
          have := h4 j
          omega
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h7
        omega
      have hfree : c - (C j).card ≤ (Y \ U).card := by
        have := Finset.le_card_sdiff U Y
        omega
      obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq hfree
      have hTY : T ⊆ Y := fun x hx => (Finset.mem_sdiff.1 (hT hx)).1
      have hTC : ∀ i, Disjoint T (C i) := by
        intro i
        rw [Finset.disjoint_left]
        intro x hx hxi
        exact (Finset.mem_sdiff.1 (hT hx)).2
          (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hxi⟩)
      have hjc : (C j ∪ T).card = c := by
        rw [Finset.card_union_of_disjoint (hTC j).symm, hTc]
        have := h4 j
        omega
      let C' := Function.update C j (C j ∪ T)
      have hC' : ∀ i, C' i = if i = j then C j ∪ T else C i :=
        fun i => Function.update_apply C j (C j ∪ T) i
      refine ⟨C', ?_, ?_, ?_, ?_, ?_⟩
      · intro i
        rw [hC']
        split_ifs with h
        · rw [h]; exact (h1 j).trans Finset.subset_union_left
        · exact h1 i
      · intro i
        rw [hC']
        split_ifs
        · exact Finset.union_subset (h2 j) hTY
        · exact h2 i
      · intro i l hil
        rw [hC', hC']
        split_ifs with hi hl hl
        · exact absurd (hi.trans hl.symm) hil
        · rw [Finset.disjoint_union_left]
          exact ⟨h3 j l (fun e => hl e.symm), hTC l⟩
        · rw [Finset.disjoint_union_right]
          exact ⟨h3 i j hi, (hTC i).symm⟩
        · exact h3 i l hil
      · intro i
        rw [hC']
        split_ifs
        · exact hjc.le
        · exact h4 i
      · intro i hi
        rw [hC']
        split_ifs with h
        · exact hjc
        · exact h5 i ((Finset.mem_insert.1 hi).resolve_left h)
  obtain ⟨C, h1, h2, h3, _, h5⟩ := key Finset.univ
  exact ⟨C, h1, h2, h3, fun j => h5 j (Finset.mem_univ j)⟩

/-- Incidence in the Fano plane: the lines are the translates of `{0, 1, 3}` mod `7`. -/
def onLine (p l : Fin 7) : Prop := p - l = 0 ∨ p - l = 1 ∨ p - l = 3

instance : DecidableRel onLine := fun p l => by unfold onLine; infer_instance

theorem fano_meet : ∀ l l' : Fin 7, ∃ p, onLine p l ∧ onLine p l' := by decide

theorem fano_basis : ∀ p : Fin 7, ¬ onLine p 0 ∨ ¬ onLine p 1 ∨ ¬ onLine p 2 := by decide

theorem fano_four : ∀ p : Fin 7, (Finset.univ.filter fun l => ¬ onLine p l).card = 4 := by decide

/-! ## The theorem -/

/-- The colouring argument: if some member lies in a good set of at least `7c` points,
the family does not have property (7,2). -/
theorem no_large [Fintype α] {d k c : ℕ} (v : α → (Fin (d + 1) → ZMod 2)) (hv : ∀ x, v x 0 = 1)
    (H : Set (Finset α)) {Y A : Finset α}
    (hH : ∀ B : Finset α, B.card = k → ∑ x ∈ B, v x = ∑ x ∈ A, v x → B ∈ H)
    (h72 : Nine.HasProp H 7 2) (hA : A.card = k) (hAY : A ⊆ Y) (h1 : 1 ≤ rk (ZMod 2) v Y)
    (hk : rk (ZMod 2) v Y ≤ k) (hc : rk (ZMod 2) v Y ≤ c)
    (hkc : k + rk (ZMod 2) v Y ≤ 4 * c + 1) (hY : 7 * c ≤ Y.card)
    (B : Fin 3 → Finset α) (hBY : ∀ i, B i ⊆ Y) (hBd : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (hB : ∀ i, (B i).card = rk (ZMod 2) v Y ∧ rk (ZMod 2) v (B i) = rk (ZMod 2) v Y) :
    False := by
  -- seven colour classes; the first three contain the three bases
  let B7 : Fin 7 → Finset α := ![B 0, B 1, B 2, ∅, ∅, ∅, ∅]
  have hB7Y : ∀ j, B7 j ⊆ Y := by
    intro j
    fin_cases j <;> first | exact hBY _ | exact Finset.empty_subset _
  have hB7d : ∀ i j, i ≠ j → Disjoint (B7 i) (B7 j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | exact Finset.disjoint_empty_left _
      | exact Finset.disjoint_empty_right _
      | exact hBd _ _ (by decide)
  have hB7c : ∀ j, (B7 j).card ≤ c := by
    intro j
    fin_cases j <;> first | exact (hB _).1.le.trans hc | exact Nat.zero_le _
  obtain ⟨C, hBC, hCY, hCd, hCc⟩ := exists_classes Y B7 hB7Y hB7d hB7c hY
  let R : Fin 7 → Finset α := fun p => (Finset.univ.filter fun l => ¬ onLine p l).biUnion C
  have hRY : ∀ p, R p ⊆ Y := fun p => Finset.biUnion_subset.2 fun l _ => hCY l
  have hRc : ∀ p, (R p).card = 4 * c := by
    intro p
    show ((Finset.univ.filter fun l => ¬ onLine p l).biUnion C).card = 4 * c
    rw [Finset.card_biUnion (fun i _ j _ hij => hCd i j hij),
      Finset.sum_congr rfl (fun i _ => hCc i), Finset.sum_const, fano_four, smul_eq_mul]
  have hsub : ∀ p l, ¬ onLine p l → C l ⊆ R p := by
    intro p l hl x hx
    exact Finset.mem_biUnion.2 ⟨l, Finset.mem_filter.2 ⟨Finset.mem_univ _, hl⟩, hx⟩
  have hRrk : ∀ p, rk (ZMod 2) v (R p) = rk (ZMod 2) v Y := by
    intro p
    refine le_antisymm (rk_mono v (hRY p)) ?_
    obtain ⟨i, hi⟩ : ∃ i : Fin 3, B i ⊆ R p := by
      rcases fano_basis p with h | h | h
      · exact ⟨0, (hBC 0).trans (hsub p 0 h)⟩
      · exact ⟨1, (hBC 1).trans (hsub p 1 h)⟩
      · exact ⟨2, (hBC 2).trans (hsub p 2 h)⟩
    rw [← (hB i).2]
    exact rk_mono v hi
  have hspan : ∀ p, Submodule.span (ZMod 2) (v '' (R p : Set α)) =
      Submodule.span (ZMod 2) (v '' (Y : Set α)) := by
    intro p
    refine Submodule.eq_of_le_of_finrank_le
      (Submodule.span_mono (Set.image_mono (Finset.coe_subset.2 (hRY p)))) ?_
    exact (hRrk p).ge
  have hex : ∀ p, ∃ Bp ⊆ R p, Bp.card = k ∧ ∑ x ∈ Bp, v x = ∑ x ∈ A, v x := by
    intro p
    refine exists_target v hv hA ?_ ?_ ?_ ?_
    · rw [hRrk]; exact h1
    · rw [hRrk]; exact hk
    · rw [hRrk, hRc]; exact hkc
    · intro x hx
      rw [hspan]
      exact mem_sp v (hAY hx)
  let E : Fin 7 → Finset α := fun p => Classical.choose (hex p)
  have hE : ∀ p, E p ⊆ R p ∧ (E p).card = k ∧ ∑ x ∈ E p, v x = ∑ x ∈ A, v x :=
    fun p => Classical.choose_spec (hex p)
  obtain ⟨S, hS, hhit⟩ := h72 E (fun p => hH _ (hE p).2.1 (hE p).2.2)
  -- each point has at most one colour, so two points are avoided by some `R p`
  have hline : ∀ s : α, ∃ l : Fin 7, ∀ p, s ∈ R p → ¬ onLine p l := by
    intro s
    by_cases h : ∃ l, s ∈ C l
    · obtain ⟨l, hl⟩ := h
      refine ⟨l, fun p hp => ?_⟩
      obtain ⟨l', hl', hs⟩ := Finset.mem_biUnion.1 hp
      have e : l' = l := by
        by_contra hne
        exact Finset.disjoint_left.1 (hCd l' l hne) hs hl
      exact e ▸ (Finset.mem_filter.1 hl').2
    · refine ⟨0, fun p hp => ?_⟩
      obtain ⟨l', _, hs⟩ := Finset.mem_biUnion.1 hp
      exact absurd ⟨l', hs⟩ h
  have havoid : ∃ p, ∀ s ∈ S, s ∉ R p := by
    have h012 : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
    rcases h012 with h | h | h
    · rw [Finset.card_eq_zero] at h
      exact ⟨0, by simp [h]⟩
    · obtain ⟨s, rfl⟩ := Finset.card_eq_one.1 h
      obtain ⟨l, hl⟩ := hline s
      obtain ⟨p, hp, _⟩ := fano_meet l l
      refine ⟨p, fun x hx hxR => ?_⟩
      rw [Finset.mem_singleton] at hx
      exact hl p (hx ▸ hxR) hp
    · obtain ⟨s, t, _, rfl⟩ := Finset.card_eq_two.1 h
      obtain ⟨l, hl⟩ := hline s
      obtain ⟨l', hl'⟩ := hline t
      obtain ⟨p, hp, hp'⟩ := fano_meet l l'
      refine ⟨p, fun x hx hxR => ?_⟩
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hl p hxR hp
      · exact hl' p hxR hp'
  obtain ⟨p, hp⟩ := havoid
  obtain ⟨x, hx⟩ := hhit (E p) ⟨p, rfl⟩
  rw [Finset.mem_inter] at hx
  exact hp x hx.2 ((hE p).1 hx.1)

end Bound

open Parity.Bound

theorem parity_bound_of {α : Type*} [Fintype α] [DecidableEq α]
    (hpack : ∀ (n : ℕ) (v : α → (Fin n → ZMod 2)), Parity.ThreeBases (ZMod 2) v) :
    Parity.ParityBound α := by
  intro d k σ S h72
  by_cases hsmall : k ≤ 3 * d + 3
  · refine ⟨k + 1, by omega, cover_succ (fun E hE => ?_) h72⟩
    exact hE.1
  -- lifted labels
  let v : α → (Fin (d + 1) → ZMod 2) := fun x => Fin.cons 1 (σ x)
  have hv : ∀ x, v x 0 = 1 := fun x => rfl
  obtain ⟨Y, _, hZ, hgood⟩ := exists_good v Finset.univ
  let Z := Finset.univ \ Y
  change Z.card + 3 * rk (ZMod 2) v Y ≤ 3 * rk (ZMod 2) v Finset.univ at hZ
  have huniv := rk_le v Finset.univ
  by_cases hmeet : ∀ A ∈ quotientFamily σ S k, (A ∩ Z).Nonempty
  · exact ⟨Z.card, by omega, Z, le_rfl, hmeet⟩
  obtain ⟨A, hA, hAZ⟩ : ∃ A ∈ quotientFamily σ S k, ¬ (A ∩ Z).Nonempty := by
    by_contra hc
    refine hmeet fun A hA => ?_
    by_contra hAZ
    exact hc ⟨A, hA, hAZ⟩
  have hAY : A ⊆ Y := by
    intro x hx
    by_contra hxY
    exact hAZ ⟨x, Finset.mem_inter.2 ⟨hx, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hxY⟩⟩⟩
  have hAc : A.card = k := hA.1
  have h1 : 1 ≤ rk (ZMod 2) v Y := by
    obtain ⟨x, hx⟩ : A.Nonempty := Finset.card_pos.1 (by omega)
    have hne : Submodule.span (ZMod 2) (v '' (Y : Set α)) ≠ ⊥ := by
      intro e
      have h2 : v x ∈ (⊥ : Submodule (ZMod 2) (Fin (d + 1) → ZMod 2)) := e ▸ mem_sp v (hAY hx)
      rw [Submodule.mem_bot] at h2
      have h3 := congrFun h2 0
      rw [hv] at h3
      exact one_ne_zero h3
    exact Nat.one_le_iff_ne_zero.2 fun h => hne (Submodule.finrank_eq_zero.1 h)
  have hYd := rk_le v Y
  -- size of the colour classes
  obtain ⟨c, hc1, hc2⟩ : ∃ c, k + rk (ZMod 2) v Y ≤ 4 * c + 1 ∧
      4 * c ≤ k + rk (ZMod 2) v Y + 2 :=
    ⟨(k + rk (ZMod 2) v Y + 2) / 4, by omega, by omega⟩
  obtain ⟨B, hBY, hBd, hB⟩ := hpack (d + 1) v Y hgood
  have hsize : Y.card < 7 * c := by
    by_contra hlarge
    refine no_large v hv (quotientFamily σ S k) (fun B' hB'c hB's => ⟨hB'c, ?_⟩) h72 hAc hAY h1
      (by omega) (by omega) hc1 (by omega) B hBY hBd hB
    have e : ∑ x ∈ B', σ x = ∑ x ∈ A, σ x := by
      funext i
      have := congrFun hB's i.succ
      simpa [v, Finset.sum_apply] using this
    rw [e]
    exact hA.2
  -- few points: every large enough set is a cover
  have hn := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Y)
  change Z.card + Y.card = Finset.univ.card at hn
  have hkn := Finset.card_le_univ A
  rw [← Finset.card_univ] at hkn
  obtain ⟨T, _, hTc⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset α))
    (n := Finset.univ.card - k + 1) (by omega)
  refine ⟨Finset.univ.card - k + 1, by omega, T, hTc.le, fun E hE => ?_⟩
  by_contra hET
  have hdis : Disjoint E T := by
    rw [Finset.disjoint_iff_inter_eq_empty]
    exact Finset.not_nonempty_iff_eq_empty.1 hET
  have h2 := Finset.card_le_univ (E ∪ T)
  rw [Finset.card_union_of_disjoint hdis, hE.1, hTc, ← Finset.card_univ] at h2
  omega

end Parity
