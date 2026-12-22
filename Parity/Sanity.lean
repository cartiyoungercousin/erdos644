import Parity.Final
import Mathlib.Data.Finset.Powerset

/-!
# Checks on the statement

* `hasProp_iff`       : `Nine.HasProp H p t` (repetition allowed) says every subfamily of at most
                        `p` members has a transversal of size `≤ t`.
* `sanity_hasProp`    : whenever `7 * C(n-k, 2) < C(n, 2)`, every quotient family of `k`-sets on
                        `n` points has property (7,2), so the hypothesis is satisfiable.
* `sanity_instance`   : a nonempty parity family with `d = 1`, `k = 40`, in the range where the
                        conclusion beats `k + 1`, and whose covering number is at least 11.
* `sanity_needed`     : without (7,2) the conclusion can fail.
-/

namespace Parity

theorem hasProp_iff {α : Type*} [DecidableEq α] (H : Set (Finset α)) (p t : ℕ) :
    Nine.HasProp H p t ↔
      ∀ G : Finset (Finset α), (G : Set (Finset α)) ⊆ H → G.card ≤ p →
        Nine.Coverable (G : Set (Finset α)) t := by
  classical
  constructor
  · intro h G hG hGp
    rcases G.eq_empty_or_nonempty with rfl | ⟨E₀, hE₀⟩
    · exact ⟨∅, by simp, by simp⟩
    let E : Fin p → Finset α := fun i => G.toList.getD i E₀
    have hmem : ∀ i, E i ∈ G := by
      intro i
      show G.toList.getD i E₀ ∈ G
      by_cases hi : (i : ℕ) < G.toList.length
      · rw [Nine.getD_lt _ _ hi]
        exact Finset.mem_toList.1 (List.getElem_mem hi)
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
        exact hE₀
    obtain ⟨T, hT, hh⟩ := h E fun i => hG (hmem i)
    refine ⟨T, hT, fun A hA => hh A ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (Finset.mem_toList.2 (Finset.mem_coe.1 hA))
    have hip : i < p := by rw [Finset.length_toList] at hi; omega
    exact ⟨⟨i, hip⟩, Nine.getD_lt _ _ hi⟩
  · intro h E hE
    obtain ⟨T, hT, hh⟩ := h (Finset.univ.image E)
      (by
        intro A hA
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hA)
        exact hE i)
      (Finset.card_image_le.trans (by simp))
    refine ⟨T, hT, fun A hA => hh A ?_⟩
    obtain ⟨i, rfl⟩ := hA
    exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ i))

theorem sanity_hasProp {n k d : ℕ} (σ : Fin n → (Fin d → ZMod 2)) (S : Set (Fin d → ZMod 2))
    (h : 7 * (n - k).choose 2 < n.choose 2) : Nine.HasProp (quotientFamily σ S k) 7 2 := by
  intro E hE
  let bad : Finset (Finset (Fin n)) :=
    Finset.univ.biUnion fun i => ((Finset.univ : Finset (Fin n)) \ E i).powersetCard 2
  have hbad : bad.card < ((Finset.univ : Finset (Fin n)).powersetCard 2).card := by
    have h1 : bad.card ≤ ∑ i : Fin 7, (((Finset.univ : Finset (Fin n)) \ E i).powersetCard 2).card :=
      Finset.card_biUnion_le
    have h2 : ∀ i, (((Finset.univ : Finset (Fin n)) \ E i).powersetCard 2).card
        = (n - k).choose 2 := by
      intro i
      rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin, (hE i).1]
    rw [Finset.sum_congr rfl (fun i _ => h2 i), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul] at h1
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨P, hP, hPb⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad
  rw [Finset.mem_powersetCard] at hP
  refine ⟨P, hP.2.le, ?_⟩
  rintro A ⟨i, rfl⟩
  by_contra hne
  refine hPb (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, Finset.mem_powersetCard.2
    ⟨fun x hx => Finset.mem_sdiff.2 ⟨Finset.mem_univ _, fun hxE => ?_⟩, hP.2⟩⟩)
  exact hne ⟨x, Finset.mem_inter.2 ⟨hxE, hx⟩⟩

/-- A `k`-uniform family containing every `k`-set of `Fin n` disjoint from a fixed set is not
coverable by few points. -/
theorem sanity_not_coverable {n k t : ℕ} (H : Set (Finset (Fin n)))
    (hH : ∀ A : Finset (Fin n), A.card = k → A ∈ H) (ht : k + t ≤ n) : ¬ Nine.Coverable H t := by
  rintro ⟨T, hT, hh⟩
  have hc : k ≤ ((Finset.univ : Finset (Fin n)) \ T).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨A, hA, hAc⟩ := Finset.exists_subset_card_eq hc
  obtain ⟨x, hx⟩ := hh A (hH A hAc)
  rw [Finset.mem_inter] at hx
  exact (Finset.mem_sdiff.1 (hA hx.1)).2 hx.2

/-- `d = 1`: the label marks the first 30 of 60 points; members are the 40-sets with an odd number
of marked points. -/
theorem sanity_instance :
    let σ : Fin 60 → (Fin 1 → ZMod 2) := fun x _ => if x.val < 30 then 1 else 0
    let H := quotientFamily σ {fun _ => 1} 40
    H.Nonempty ∧ Nine.HasProp H 7 2 ∧ ¬ Nine.Coverable H 10 ∧
      ∃ t, t ≤ 39 ∧ Nine.Coverable H t := by
  intro σ H
  have h72 : Nine.HasProp H 7 2 := sanity_hasProp σ _ (by decide)
  have hmemH : ∀ A : Finset (Fin 60), A.card = 40 →
      (A.filter fun x => x.val < 30).card % 2 = 1 → A ∈ H := by
    intro A hA hodd
    refine ⟨hA, ?_⟩
    rw [Set.mem_singleton_iff]
    funext j
    rw [Finset.sum_apply]
    show ∑ x ∈ A, (if x.val < 30 then (1 : ZMod 2) else 0) = 1
    rw [Finset.sum_boole]
    have h2 : ∀ m : ℕ, m % 2 = 1 → (m : ZMod 2) = 1 := by
      intro m hm
      rw [← ZMod.natCast_mod, hm, Nat.cast_one]
    exact h2 _ hodd
  have hne : H.Nonempty :=
    ⟨Finset.univ.filter fun x : Fin 60 => x.val < 19 ∨ (30 ≤ x.val ∧ x.val < 51),
      hmemH _ (by decide) (by decide)⟩
  refine ⟨hne, h72, ?_, ?_⟩
  · -- after removing any 10 points there is still a member
    rintro ⟨T, hT, hh⟩
    let L : Finset (Fin 60) := (Finset.univ.filter fun x => x.val < 30) \ T
    let R : Finset (Fin 60) := (Finset.univ.filter fun x => ¬ x.val < 30) \ T
    have hL : 19 ≤ L.card := by
      have := Finset.le_card_sdiff T (Finset.univ.filter fun x : Fin 60 => x.val < 30)
      have h30 : (Finset.univ.filter fun x : Fin 60 => x.val < 30).card = 30 := by decide
      show 19 ≤ ((Finset.univ.filter fun x : Fin 60 => x.val < 30) \ T).card
      omega
    have hR : 20 ≤ R.card := by
      have := Finset.le_card_sdiff T (Finset.univ.filter fun x : Fin 60 => ¬ x.val < 30)
      have h30 : (Finset.univ.filter fun x : Fin 60 => ¬ x.val < 30).card = 30 := by decide
      show 20 ≤ ((Finset.univ.filter fun x : Fin 60 => ¬ x.val < 30) \ T).card
      omega
    have hLR : 50 ≤ L.card + R.card := by
      have h1 : L ∪ R = Finset.univ \ T := by
        ext x
        simp only [L, R, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
          true_and]
        tauto
      have h2 : Disjoint L R := by
        rw [Finset.disjoint_left]
        intro x hx hx'
        exact (Finset.mem_filter.1 (Finset.mem_sdiff.1 hx').1).2
          (Finset.mem_filter.1 (Finset.mem_sdiff.1 hx).1).2
      rw [← Finset.card_union_of_disjoint h2, h1,
        Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    have hL30 : L.card ≤ 30 := by
      have h30 : (Finset.univ.filter fun x : Fin 60 => x.val < 30).card = 30 := by decide
      exact h30 ▸ Finset.card_le_card Finset.sdiff_subset
    have hR30 : R.card ≤ 30 := by
      have h30 : (Finset.univ.filter fun x : Fin 60 => ¬ x.val < 30).card = 30 := by decide
      exact h30 ▸ Finset.card_le_card Finset.sdiff_subset
    -- an odd number `a` of marked points and `40 - a` unmarked ones
    obtain ⟨a, haodd, haL, haR⟩ : ∃ a, a % 2 = 1 ∧ a ≤ L.card ∧ 40 - a ≤ R.card ∧ a ≤ 40 := by
      by_cases h : L.card % 2 = 1
      · exact ⟨L.card, h, le_rfl, by omega, by omega⟩
      · exact ⟨L.card - 1, by omega, by omega, by omega, by omega⟩
    obtain ⟨A, hA, hAc⟩ := Finset.exists_subset_card_eq haL
    obtain ⟨B, hB, hBc⟩ := Finset.exists_subset_card_eq haR.1
    have hAm : ∀ x ∈ A, x.val < 30 ∧ x ∉ T := by
      intro x hx
      have := Finset.mem_sdiff.1 (hA hx)
      exact ⟨(Finset.mem_filter.1 this.1).2, this.2⟩
    have hBm : ∀ x ∈ B, ¬ x.val < 30 ∧ x ∉ T := by
      intro x hx
      have := Finset.mem_sdiff.1 (hB hx)
      exact ⟨(Finset.mem_filter.1 this.1).2, this.2⟩
    have hAB : Disjoint A B := by
      rw [Finset.disjoint_left]
      exact fun x hx hx' => (hBm x hx').1 (hAm x hx).1
    have hfil : (A ∪ B).filter (fun x => x.val < 30) = A := by
      rw [Finset.filter_union, Finset.filter_true_of_mem (fun x hx => (hAm x hx).1),
        Finset.filter_false_of_mem (fun x hx => (hBm x hx).1), Finset.union_empty]
    have hmem : A ∪ B ∈ H := by
      refine hmemH _ ?_ (by rw [hfil, hAc]; exact haodd)
      rw [Finset.card_union_of_disjoint hAB, hAc, hBc]
      have := haR.2
      omega
    obtain ⟨x, hx⟩ := hh _ hmem
    rw [Finset.mem_inter, Finset.mem_union] at hx
    rcases hx.1 with h | h
    · exact (hAm x h).2 hx.2
    · exact (hBm x h).2 hx.2
  · obtain ⟨t, ht, hc⟩ := parity_bound (α := Fin 60) 1 40 σ {fun _ => 1} h72
    exact ⟨t, by omega, hc⟩

/-- All 40-subsets of 80 points (`d = 0`): the conclusion fails, so (7,2) is really used. -/
theorem sanity_needed :
    ¬ ∃ t, 4 * t ≤ 3 * 40 + 12 * 0 + 27 ∧
      Nine.Coverable (quotientFamily (α := Fin 80) (d := 0) (fun _ => 0) Set.univ 40) t := by
  rintro ⟨t, ht, hc⟩
  refine sanity_not_coverable (k := 40) _ ?_ (by omega : 40 + t ≤ 80) hc
  intro A hA
  exact ⟨hA, Set.mem_univ _⟩

end Parity
