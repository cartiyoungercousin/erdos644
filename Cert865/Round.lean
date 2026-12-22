import Cert087.Split
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Rounding a fractional splitting with loss less than the number of requests

`fractional` (in `Cert087.Split`) splits the masses of the classes over the labels.  Cert087 rounds
every positive part up and loses up to one point per class and label.  Here the splitting is first
replaced by one with few nonzero parts (`sparse`): if there are more nonzero parts than classes plus
requests, some direction keeps all masses and loads, and moving along it removes a part.  Then
`round_all` rounds inside each class; every load grows by less than `r`, the number of requests.
Nothing here depends on the constant of the theorem.
-/

namespace Cert865
open Cert087

/-- fewer equations than unknowns: a homogeneous system over `ℚ` has a nonzero solution -/
lemma kernel {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (K : Finset κ) :
    ∀ (S : Finset ι) (a : κ → ι → ℚ), K.card < S.card →
      ∃ z : ι → ℚ, (∀ i, i ∉ S → z i = 0) ∧ (∃ i ∈ S, z i ≠ 0) ∧ ∀ k ∈ K, ∑ i ∈ S, a k i * z i = 0 := by
  classical
  induction K using Finset.induction_on with
  | empty =>
    intro S a h
    obtain ⟨p, hp⟩ := Finset.card_pos.1 (lt_of_le_of_lt (Nat.zero_le _) h)
    exact ⟨fun i => if i = p then 1 else 0, fun i hi => ite_eq_right (fun e => hi (by rw [e]; exact hp)), ⟨p, hp, by simp⟩,
      by simp⟩
  | insert k₀ K hk ih =>
    intro S a h
    rw [Finset.card_insert_of_notMem hk] at h
    by_cases h0 : ∀ i ∈ S, a k₀ i = 0
    · obtain ⟨z, z1, z2, z3⟩ := ih S a (by omega)
      refine ⟨z, z1, z2, fun k hk' => ?_⟩
      rcases Finset.mem_insert.1 hk' with rfl | hk'
      · exact Finset.sum_eq_zero (fun i hi => by rw [h0 i hi, zero_mul])
      · exact z3 k hk'
    · push Not at h0
      obtain ⟨p, hp, hap⟩ := h0
      have hc := Finset.card_erase_of_mem hp
      obtain ⟨z, z1, ⟨i₁, hi₁, z2⟩, z3⟩ := ih (S.erase p) (fun k i => a k i - a k p / a k₀ p * a k₀ i) (by omega)
      have zp : z p = 0 := z1 p (by simp)
      set c : ℚ := -(∑ i ∈ S.erase p, a k₀ i * z i) / a k₀ p with hcdef
      set z' : ι → ℚ := fun i => if i = p then c else z i with hz'
      have z'p : z' p = c := by simp [hz']
      have z'o : ∀ i, i ≠ p → z' i = z i := fun i h => by simp only [hz']; exact ite_eq_right h
      have sum : ∀ k, ∑ i ∈ S, a k i * z' i = a k p * c + ∑ i ∈ S.erase p, a k i * z i := by
        intro k
        rw [← Finset.add_sum_erase _ _ hp, z'p]
        congr 1
        exact Finset.sum_congr rfl (fun i hi => by rw [z'o i (Finset.mem_erase.1 hi).1])
      refine ⟨z', fun i hi => ?_, ⟨i₁, (Finset.mem_erase.1 hi₁).2, ?_⟩, fun k hk' => ?_⟩
      · rw [z'o i (fun e => hi (by rw [e]; exact hp))]
        exact z1 i (fun h => hi (Finset.mem_erase.1 h).2)
      · rw [z'o i₁ (Finset.mem_erase.1 hi₁).1]; exact z2
      · rw [sum]
        rcases Finset.mem_insert.1 hk' with rfl | hk'
        · rw [hcdef]; field_simp; ring
        · have := z3 k hk'
          have e : ∑ i ∈ S.erase p, (a k i - a k p / a k₀ p * a k₀ i) * z i =
              ∑ i ∈ S.erase p, a k i * z i - a k p / a k₀ p * ∑ i ∈ S.erase p, a k₀ i * z i := by
            rw [mul_sumF, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl (fun i _ => by ring)
          rw [e] at this
          have e2 : a k p * c = - (a k p / a k₀ p * ∑ i ∈ S.erase p, a k₀ i * z i) := by
            rw [hcdef]; ring
          rw [e2]; linarith

lemma cast_sumF {ι : Type*} (s : Finset ι) (f : ι → ℕ) : ((∑ i ∈ s, f i : ℕ) : ℚ) = ∑ i ∈ s, (f i : ℚ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Nat.cast_add, ih]

/-- the nonzero parts of a class -/
def supp (w : Fin 16 → ℚ) : Finset (Fin 16) := Finset.univ.filter (fun L => w L ≠ 0)

lemma mem_supp {w : Fin 16 → ℚ} {L : Fin 16} : L ∈ supp w ↔ w L ≠ 0 := by simp [supp]

/-- a direction that keeps masses and loads -/
lemma direction {n r : ℕ} (w : Fin n → Fin 16 → ℚ) (h : r < ∑ i, ((supp (w i)).card - 1)) :
    ∃ z : Fin n → Fin 16 → ℚ, (∀ i L, w i L = 0 → z i L = 0) ∧ (∀ i, ∑ L, z i L = 0) ∧
      (∀ j : Fin r, loadOf z j = 0) ∧ ∃ i L, z i L ≠ 0 := by
  classical
  set S : Finset ((_ : Fin n) × Fin 16) := Finset.univ.sigma (fun i => supp (w i)) with hS
  set I : Finset (Fin n) := Finset.univ.filter (fun i => (supp (w i)).Nonempty) with hI
  set K : Finset (Fin n ⊕ Fin r) := I.image Sum.inl ∪ (Finset.univ : Finset (Fin r)).image Sum.inr with hK
  have cK : K.card ≤ I.card + r := by
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le ?_)
    simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin r))) (f := (Sum.inr : Fin r → Fin n ⊕ Fin r))
  have cS : S.card = ∑ i, ((supp (w i)).card - 1) + I.card := by
    rw [hS, Finset.card_sigma, hI, Finset.card_eq_sum_ones (Finset.filter _ _), Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    split_ifs with hi
    · have := Finset.card_pos.2 hi; omega
    · rw [Finset.not_nonempty_iff_eq_empty.1 hi]; rfl
  obtain ⟨z, z1, ⟨p, -, z2⟩, z3⟩ := kernel K S (fun k p => match k with
    | Sum.inl i => if p.1 = i then 1 else 0
    | Sum.inr j => if (p.2 : ℕ).testBit j then 1 else 0) (by omega)
  have off : ∀ i L, w i L = 0 → z ⟨i, L⟩ = 0 := by
    intro i L h0
    apply z1
    rw [hS, Finset.mem_sigma]
    exact fun hc => mem_supp.1 hc.2 h0
  -- a sum over the nonzero parts is a sum over all labels
  have full : ∀ (f : Fin n → Fin 16 → ℚ), (∀ i L, w i L = 0 → f i L = 0) →
      ∑ p ∈ S, f p.1 p.2 = ∑ i, ∑ L, f i L := by
    intro f hf
    rw [hS, Finset.sum_sigma]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    refine Finset.sum_subset (Finset.subset_univ _) (fun L _ hL => hf i L ?_)
    by_contra h0
    exact hL (mem_supp.2 h0)
  refine ⟨fun i L => z ⟨i, L⟩, off, fun i => ?_, fun j => ?_, p.1, p.2, z2⟩
  · by_cases hi : (supp (w i)).Nonempty
    · have h1 := z3 (Sum.inl i) (Finset.mem_union_left _ (Finset.mem_image_of_mem _
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)))
      have h2 := full (fun i' L => (if i' = i then 1 else 0) * z ⟨i', L⟩) (fun i' L h => by
        show _ * z ⟨i', L⟩ = 0; rw [off i' L h, mul_zero])
      have h3 : ∑ i', ∑ L, (if i' = i then (1:ℚ) else 0) * z ⟨i', L⟩ = ∑ L, z ⟨i, L⟩ := by
        rw [Finset.sum_eq_single i]
        · exact Finset.sum_congr rfl (fun L _ => by simp)
        · intro i' _ hne
          exact Finset.sum_eq_zero (fun L _ => by rw [ite_eq_right hne, zero_mul])
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [← h3, ← h2]; exact h1
    · refine Finset.sum_eq_zero (fun L _ => off i L ?_)
      by_contra h0
      exact hi ⟨L, mem_supp.2 h0⟩
  · have h1 := z3 (Sum.inr j) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    have h2 := full (fun i L => (if (L : ℕ).testBit j then 1 else 0) * z ⟨i, L⟩) (fun i L h => by
      show _ * z ⟨i, L⟩ = 0; rw [off i L h, mul_zero])
    have h3 : loadOf (fun i L => z ⟨i, L⟩) j = ∑ i, ∑ L : Fin 16, (if (L : ℕ).testBit j then (1:ℚ) else 0) * z ⟨i, L⟩ := by
      unfold loadOf
      exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun L _ => by split_ifs <;> simp))
    rw [h3, ← h2]; exact h1

lemma loadOf_line {n : ℕ} (w z : Fin n → Fin 16 → ℚ) (s : ℚ) (j : ℕ) :
    loadOf (fun i L => w i L + s * z i L) j = loadOf w j + s * loadOf z j := by
  unfold loadOf
  rw [mul_sumF, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [mul_sumF, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun L _ => ?_)
  split_ifs <;> simp

/-- a splitting with the same masses and loads and few nonzero parts -/
theorem sparse {n r : ℕ} : ∀ (N : ℕ) (w : Fin n → Fin 16 → ℚ), ∑ i, (supp (w i)).card ≤ N → (∀ i L, 0 ≤ w i L) →
    ∃ w' : Fin n → Fin 16 → ℚ, (∀ i L, 0 ≤ w' i L) ∧ (∀ i L, w i L = 0 → w' i L = 0) ∧
      (∀ i, ∑ L, w' i L = ∑ L, w i L) ∧ (∀ j : Fin r, loadOf w' j = loadOf w j) ∧
      ∑ i, ((supp (w' i)).card - 1) ≤ r := by
  classical
  intro N
  induction N with
  | zero =>
    intro w hN w0
    refine ⟨w, w0, fun _ _ h => h, fun _ => rfl, fun _ => rfl, ?_⟩
    have h2 : ∑ i, ((supp (w i)).card - 1) ≤ ∑ i, (supp (w i)).card :=
      Finset.sum_le_sum (fun i _ => Nat.sub_le _ _)
    omega
  | succ N ih =>
    intro w hN w0
    by_cases hr : ∑ i, ((supp (w i)).card - 1) ≤ r
    · exact ⟨w, w0, fun _ _ h => h, fun _ => rfl, fun _ => rfl, hr⟩
    obtain ⟨z, z0, zm, zl, i₀, L₀, hne⟩ := direction w (not_le.1 hr)
    -- some coordinate decreases
    have neg : (((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin 16))).filter (fun p => z p.1 p.2 < 0)).Nonempty := by
      by_contra hc
      have all : ∀ L, 0 ≤ z i₀ L := by
        intro L
        by_contra hl
        exact hc ⟨(i₀, L), by simpa using hl⟩
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun L _ => all L)).1 (zm i₀) L₀ (Finset.mem_univ _)
      exact hne this
    obtain ⟨p, hp, hmin⟩ := exists_min_on _ (fun p : Fin n × Fin 16 => w p.1 p.2 / (-z p.1 p.2)) neg
    have hp' : z p.1 p.2 < 0 := by simpa using hp
    set s := w p.1 p.2 / (-z p.1 p.2) with hs
    have s0 : 0 ≤ s := div_nonneg (w0 _ _) (by linarith)
    set w1 : Fin n → Fin 16 → ℚ := fun i L => w i L + s * z i L with hw1
    have w1p : w1 p.1 p.2 = 0 := by
      simp only [hw1, hs]
      have h1 : -z p.1 p.2 ≠ 0 := by linarith
      have h2 := div_mul_cancel₀ (w p.1 p.2) h1
      linarith
    have w10 : ∀ i L, 0 ≤ w1 i L := by
      intro i L
      by_cases hz : z i L < 0
      · have h1 := hmin (i, L) (by simpa using hz)
        have h2 : 0 < -z i L := by linarith
        have h3 := (le_div_iff₀ h2).1 h1
        simp only [hw1]; linarith
      · have := mul_nonneg s0 (not_lt.1 hz)
        have := w0 i L
        simp only [hw1]; linarith
    have off : ∀ i L, w i L = 0 → w1 i L = 0 := by
      intro i L h; simp [hw1, h, z0 i L h]
    have wp : w p.1 p.2 ≠ 0 := fun h => by have := z0 _ _ h; linarith
    have sub : ∀ i, supp (w1 i) ⊆ supp (w i) := fun i L hL =>
      mem_supp.2 (fun h => mem_supp.1 hL (off _ _ h))
    have lt : ∑ i, (supp (w1 i)).card < ∑ i, (supp (w i)).card := by
      refine Finset.sum_lt_sum (fun i _ => Finset.card_le_card (sub i)) ⟨p.1, Finset.mem_univ _, ?_⟩
      apply Finset.card_lt_card
      refine Finset.ssubset_iff_subset_ne.2 ⟨sub _, fun e => ?_⟩
      have h1 : p.2 ∈ supp (w p.1) := mem_supp.2 wp
      rw [← e] at h1
      exact mem_supp.1 h1 w1p
    obtain ⟨w', a1, a2, a3, a4, a5⟩ := ih w1 (by omega) w10
    refine ⟨w', a1, fun i L h => a2 i L (off i L h), fun i => ?_, fun j => ?_, a5⟩
    · rw [a3]
      simp only [hw1]
      rw [Finset.sum_add_distrib, ← mul_sumF, zm]; ring
    · rw [a4, loadOf_line, zl]; ring

/-- rounding inside one class: all parts down, one part takes the rest -/
lemma round_class (w : Fin 16 → ℚ) (w0 : ∀ L, 0 ≤ w L) (M : ℕ) (hM : ∑ L, w L = M) :
    ∃ (q : Fin 16 → ℕ) (e : ℚ), (∀ L, w L = 0 → q L = 0) ∧ ∑ L, q L = M ∧
      (∀ j : ℕ, (∑ L : Fin 16, if (L : ℕ).testBit j then (q L : ℚ) else 0) ≤
        (∑ L : Fin 16, if (L : ℕ).testBit j then w L else 0) + e) ∧
      e ≤ ((supp w).card - 1 : ℕ) ∧ (0 < (supp w).card - 1 → e < ((supp w).card - 1 : ℕ)) := by
  classical
  by_cases hne : (supp w).Nonempty
  swap
  · have z : ∀ L, w L = 0 := by
      intro L; by_contra h; exact hne ⟨L, mem_supp.2 h⟩
    have M0 : M = 0 := by
      have : (M : ℚ) = 0 := by rw [← hM]; exact Finset.sum_eq_zero (fun L _ => z L)
      exact_mod_cast this
    refine ⟨fun _ => 0, 0, fun _ _ => rfl, by simp [M0], fun j => by simp [z], by positivity, fun h => ?_⟩
    exact_mod_cast h
  obtain ⟨L₀, h₀⟩ := hne
  have er : ∀ f : Fin 16 → ℚ, ∑ L, f L = f L₀ + ∑ L ∈ Finset.univ.erase L₀, f L := fun f =>
    (Finset.add_sum_erase _ f (Finset.mem_univ L₀)).symm
  set A : ℕ := ∑ L ∈ Finset.univ.erase L₀, ⌊w L⌋₊ with hA
  have fl : ∀ L, ((⌊w L⌋₊ : ℕ) : ℚ) ≤ w L := fun L => Nat.floor_le (w0 L)
  have fu : ∀ L, w L < (⌊w L⌋₊ : ℕ) + 1 := fun L => Nat.lt_floor_add_one _
  have Aq : (A : ℚ) = ∑ L ∈ Finset.univ.erase L₀, ((⌊w L⌋₊ : ℕ) : ℚ) := by rw [hA, cast_sumF]
  have hAw : (A : ℚ) ≤ ∑ L ∈ Finset.univ.erase L₀, w L := by
    rw [Aq]; exact Finset.sum_le_sum (fun L _ => fl L)
  have hAM : A ≤ M := by
    have := er w
    have h1 := w0 L₀
    have : (A : ℚ) ≤ M := by linarith
    exact_mod_cast this
  set q : Fin 16 → ℕ := fun L => if L = L₀ then M - A else ⌊w L⌋₊ with hq
  set e : ℚ := ∑ L ∈ Finset.univ.erase L₀, (w L - (⌊w L⌋₊ : ℕ)) with he
  have qL₀ : (q L₀ : ℚ) = w L₀ + e := by
    simp only [hq, ite_true]
    rw [Nat.cast_sub hAM, he, Finset.sum_sub_distrib, ← Aq]
    have := er w
    linarith
  have qo : ∀ L, L ≠ L₀ → q L = ⌊w L⌋₊ := fun L h => by simp only [hq]; exact ite_eq_right h
  have e0 : 0 ≤ e := Finset.sum_nonneg (fun L _ => by linarith [fl L])
  -- only the nonzero parts contribute to `e`
  have es : e = ∑ L ∈ (supp w).erase L₀, (w L - (⌊w L⌋₊ : ℕ)) := by
    rw [he]
    symm
    apply Finset.sum_subset (Finset.erase_subset_erase _ (Finset.subset_univ _))
    intro L h1 h2
    have : w L = 0 := by
      by_contra h
      exact h2 (Finset.mem_erase.2 ⟨(Finset.mem_erase.1 h1).1, mem_supp.2 h⟩)
    rw [this]; simp
  have ce : ((supp w).erase L₀).card = (supp w).card - 1 := Finset.card_erase_of_mem h₀
  refine ⟨q, e, fun L h => ?_, ?_, fun j => ?_, ?_, fun hpos => ?_⟩
  · have : L ≠ L₀ := fun h' => mem_supp.1 h₀ (h' ▸ h)
    rw [qo L this, h]; simp
  · rw [← Finset.add_sum_erase _ q (Finset.mem_univ L₀)]
    have : ∑ L ∈ Finset.univ.erase L₀, q L = A :=
      Finset.sum_congr rfl (fun L hL => qo L (Finset.mem_erase.1 hL).1)
    rw [this]; simp only [hq, ite_true]; omega
  · rw [er (fun L => if (L : ℕ).testBit j then (q L : ℚ) else 0),
      er (fun L => if (L : ℕ).testBit j then w L else 0)]
    have h1 : (∑ L ∈ Finset.univ.erase L₀, if (L : ℕ).testBit j then (q L : ℚ) else 0) ≤
        ∑ L ∈ Finset.univ.erase L₀, if (L : ℕ).testBit j then w L else 0 := by
      refine Finset.sum_le_sum (fun L hL => ?_)
      rw [qo L (Finset.mem_erase.1 hL).1]
      split_ifs
      · exact fl L
      · exact le_rfl
    have h2 : (if (L₀ : ℕ).testBit j then (q L₀ : ℚ) else 0) ≤
        (if (L₀ : ℕ).testBit j then w L₀ else 0) + e := by
      split_ifs
      · exact qL₀.le
      · linarith
    linarith
  · rw [es, ← ce, Finset.card_eq_sum_ones, cast_sumF]
    exact Finset.sum_le_sum (fun L _ => by have := fu L; push_cast; linarith)
  · rw [es, ← ce, Finset.card_eq_sum_ones, cast_sumF]
    exact Finset.sum_lt_sum_of_nonempty (Finset.card_pos.1 (by rw [ce]; exact hpos)) (fun L _ => by have := fu L; push_cast; linarith)

/-- **Rounding.** Integer masses split with loads at most `B` can be split into integer parts, on the
same labels, with loads less than `B + r`. -/
theorem round_all {n r : ℕ} (hr : 0 < r) (w : Fin n → Fin 16 → ℚ) (w0 : ∀ i L, 0 ≤ w i L)
    (M : Fin n → ℕ) (hM : ∀ i, ∑ L, w i L = M i) (B : ℚ) (hB : ∀ j : Fin r, loadOf w j ≤ B) :
    ∃ q : Fin n → Fin 16 → ℕ, (∀ i L, w i L = 0 → q i L = 0) ∧ (∀ i, ∑ L, q i L = M i) ∧
      ∀ j : Fin r, loadOf (fun i L => (q i L : ℚ)) j < B + r := by
  obtain ⟨w', a1, a2, a3, a4, a5⟩ := sparse (r := r) _ w le_rfl w0
  choose q e b1 b2 b3 b4 b5 using fun i => round_class (w' i) (a1 i) (M i) (by rw [a3, hM])
  refine ⟨q, fun i L h => b1 i L (a2 i L h), b2, fun j => ?_⟩
  have h1 : loadOf (fun i L => (q i L : ℚ)) j ≤ loadOf w' j + ∑ i, e i := by
    unfold loadOf
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun i _ => b3 i j)
  have h2 : ∑ i, e i < r := by
    by_cases h : ∃ i, 0 < (supp (w' i)).card - 1
    · obtain ⟨i, hi⟩ := h
      have : ∑ i, e i < ∑ i, (((supp (w' i)).card - 1 : ℕ) : ℚ) :=
        Finset.sum_lt_sum (fun i _ => b4 i) ⟨i, Finset.mem_univ _, b5 i hi⟩
      have h3 : (∑ i, (((supp (w' i)).card - 1 : ℕ) : ℚ)) ≤ r := by
        rw [← cast_sumF]; exact_mod_cast a5
      linarith
    · push Not at h
      have : ∑ i, e i ≤ 0 := Finset.sum_nonpos (fun i _ => by
        have h1 := b4 i
        have h2 : (supp (w' i)).card - 1 = 0 := Nat.le_zero.1 (h i)
        rw [h2] at h1; simpa using h1)
      have : (0:ℚ) < r := by exact_mod_cast hr
      linarith
  have h3 := hB j
  rw [← a4 j] at h3
  linarith

end Cert865
