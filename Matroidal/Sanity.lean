import Matroidal.Main

/-!
# Sanity checks for `MatroidBound`

The hypotheses of `MatroidBound` are satisfiable in every rank: the uniform matroid of rank `k` on
`k + b` points has the (7,2) property whenever `4 * b < 3 * k`, and its bases need exactly `b + 1`
points to be met. So the statement is not vacuous, and `3k/4` cannot be replaced by less.
-/

namespace Matroidal

open Finset

/-- On a finite ground type the base family is nonempty and all its members have the same size,
so the size hypothesis in `MatroidBound` only says that `k` is the rank of `M`. -/
theorem baseFamily_rank {α : Type*} [Fintype α] [DecidableEq α] (M : Matroid α) :
    (baseFamily M).Nonempty ∧ ∃ k, ∀ B ∈ baseFamily M, B.card = k := by
  classical
  obtain ⟨B, hB⟩ := M.exists_isBase
  have hBf : B.Finite := Set.toFinite B
  have hfam : hBf.toFinset ∈ baseFamily M := by
    show M.IsBase (hBf.toFinset : Set α)
    rwa [hBf.coe_toFinset]
  refine ⟨⟨_, hfam⟩, hBf.toFinset.card, fun B' hB' => ?_⟩
  have h := Matroid.IsBase.ncard_eq_ncard_of_isBase (M := M) hB' hfam
  rwa [Set.ncard_coe_finset, Set.ncard_coe_finset] at h

/-- The uniform matroid of rank `k` on `n` points. -/
def unif (n k : ℕ) (h : k ≤ n) : Matroid (Fin n) :=
  Matroid.ofIsBaseOfFinite (E := Set.univ) Set.finite_univ (fun B => B.ncard = k)
    (by
      obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := k)
        (by simpa using h)
      exact ⟨(S : Set (Fin n)), by rw [Set.ncard_coe_finset]; exact hS⟩)
    (by
      intro X Y hX hY a ha
      have hne : ¬ Y ⊆ X := by
        intro hYX
        have : Y = X := Set.eq_of_subset_of_ncard_le hYX (by rw [hX, hY])
        exact ha.2 (this ▸ ha.1)
      obtain ⟨b, hbY, hbX⟩ := Set.not_subset.1 hne
      refine ⟨b, ⟨hbY, hbX⟩, ?_⟩
      show (insert b (X \ {a})).ncard = k
      rw [Set.ncard_exchange hbX ha.1]
      exact hX)
    (fun _ _ => Set.subset_univ _)

theorem mem_baseFamily_unif {n k : ℕ} (h : k ≤ n) (B : Finset (Fin n)) :
    B ∈ baseFamily (unif n k h) ↔ B.card = k := by
  show (B : Set (Fin n)).ncard = k ↔ B.card = k
  rw [Set.ncard_coe_finset]

/-- The uniform matroid has the (7,2) property when `4 * b < 3 * k`. -/
theorem unif_hasProp (k b : ℕ) (hb : 4 * b < 3 * k) :
    Nine.HasProp (baseFamily (unif (k + b) k (Nat.le_add_right k b))) 7 2 := by
  intro E hE
  have hcard : ∀ i, (E i).card = k := fun i => (mem_baseFamily_unif _ _).1 (hE i)
  have hco : ∀ i, (E i)ᶜ.card = b := by
    intro i
    rw [card_compl, Fintype.card_fin, hcard i]; omega
  have key : ∃ x y : Fin (k + b), ∀ i, x ∈ E i ∨ y ∈ E i := by
    by_contra hcon
    have hpair : ∀ x y : Fin (k + b), ∃ i, x ∉ E i ∧ y ∉ E i := by
      intro x y
      by_contra h
      refine hcon ⟨x, y, fun i => ?_⟩
      by_contra hi
      exact h ⟨i, fun hx => hi (Or.inl hx), fun hy => hi (Or.inr hy)⟩
    -- every point lies in at least three of the seven complements
    have hdeg : ∀ x : Fin (k + b), 3 ≤ (univ.filter (fun i => x ∈ (E i)ᶜ)).card := by
      intro x
      by_contra hlt
      set T := univ.filter (fun i => x ∈ (E i)ᶜ) with hT
      have hsub : (univ : Finset (Fin (k + b))).erase x ⊆ T.biUnion (fun i => (E i)ᶜ.erase x) := by
        intro y hy
        obtain ⟨i, hx, hy'⟩ := hpair x y
        refine mem_biUnion.2 ⟨i, ?_, mem_erase.2 ⟨(mem_erase.1 hy).1, mem_compl.2 hy'⟩⟩
        simp [hT, hx]
      have h1 : (T.biUnion (fun i => (E i)ᶜ.erase x)).card ≤ T.card * (b - 1) := by
        refine card_biUnion_le_card_mul _ _ _ fun i hi => ?_
        have hxi : x ∈ (E i)ᶜ := (mem_filter.1 hi).2
        rw [card_erase_of_mem hxi, hco i]
      have h2 := (card_le_card hsub).trans h1
      rw [card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin] at h2
      have h3 : T.card * (b - 1) ≤ 2 * (b - 1) := Nat.mul_le_mul_right _ (by omega)
      have hb0 : 0 < b := by
        obtain ⟨i, hx, -⟩ := hpair x x
        have : x ∈ (E i)ᶜ := mem_compl.2 hx
        have := card_pos.2 ⟨x, this⟩
        rwa [hco i] at this
      omega
    -- double counting
    have hsum : ∑ x : Fin (k + b), (univ.filter (fun i => x ∈ (E i)ᶜ)).card = 7 * b := by
      calc ∑ x : Fin (k + b), (univ.filter (fun i => x ∈ (E i)ᶜ)).card
          = ∑ x : Fin (k + b), ∑ i : Fin 7, (if x ∈ (E i)ᶜ then 1 else 0) := by
            simp only [card_filter]
        _ = ∑ i : Fin 7, ∑ x : Fin (k + b), (if x ∈ (E i)ᶜ then 1 else 0) := sum_comm
        _ = ∑ _i : Fin 7, b := by
            refine sum_congr rfl fun i _ => ?_
            rw [← card_filter, filter_univ_mem, hco i]
        _ = 7 * b := by simp
    have hlow : ∑ _x : Fin (k + b), 3 ≤
        ∑ x : Fin (k + b), (univ.filter (fun i => x ∈ (E i)ᶜ)).card :=
      sum_le_sum fun x _ => hdeg x
    rw [hsum, sum_const_nat (fun _ _ => rfl), card_univ, Fintype.card_fin] at hlow
    omega
  obtain ⟨x, y, hxy⟩ := key
  refine ⟨{x, y}, card_le_two, ?_⟩
  rintro F ⟨i, rfl⟩
  rcases hxy i with h | h
  · exact ⟨x, mem_inter.2 ⟨h, by simp⟩⟩
  · exact ⟨y, mem_inter.2 ⟨h, by simp⟩⟩

/-- `b` points never meet every base of the uniform matroid (for every `b`). -/
theorem unif_not_coverable (k b : ℕ) :
    ¬ Nine.Coverable (baseFamily (unif (k + b) k (Nat.le_add_right k b))) b := by
  rintro ⟨S, hS, hhit⟩
  obtain ⟨B, hBS, hB⟩ := exists_subset_card_eq (s := Sᶜ) (n := k)
    (by rw [card_compl, Fintype.card_fin]; omega)
  obtain ⟨x, hx⟩ := hhit B ((mem_baseFamily_unif _ _).2 hB)
  obtain ⟨hxB, hxS⟩ := mem_inter.1 hx
  exact mem_compl.1 (hBS hxB) hxS

/-- `b + 1` points suffice, so `τ = b + 1` for this matroid. -/
theorem unif_coverable (k b : ℕ) (hk : 1 ≤ k) :
    Nine.Coverable (baseFamily (unif (k + b) k (Nat.le_add_right k b))) (b + 1) := by
  obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset (Fin (k + b)))) (n := b + 1)
    (by rw [card_univ, Fintype.card_fin]; omega)
  refine ⟨S, hS.le, fun B hB => ?_⟩
  have hBk := (mem_baseFamily_unif _ _).1 hB
  by_contra hne
  have hd : Disjoint B S := disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 hne)
  have h := card_le_univ (B ∪ S)
  rw [card_union_of_disjoint hd, hBk, hS, Fintype.card_fin] at h
  omega

/-- In every rank `k ≥ 1` there is a matroid meeting all hypotheses of `MatroidBound`, with
`τ = b + 1` where `4 * (b + 1) ≥ 3 * k`. -/
theorem hypotheses_satisfiable (k : ℕ) (hk : 1 ≤ k) :
    ∃ (n b : ℕ) (M : Matroid (Fin n)),
      (baseFamily M).Nonempty ∧ (∀ B ∈ baseFamily M, B.card = k) ∧
      Nine.HasProp (baseFamily M) 7 2 ∧ ¬ Nine.Coverable (baseFamily M) b ∧
      Nine.Coverable (baseFamily M) (b + 1) ∧ 3 * k ≤ 4 * (b + 1) := by
  refine ⟨k + (3 * k - 1) / 4, (3 * k - 1) / 4, unif _ k (Nat.le_add_right _ _),
    (baseFamily_rank _).1, fun B hB => (mem_baseFamily_unif _ _).1 hB,
    unif_hasProp _ _ (by omega), unif_not_coverable _ _, unif_coverable _ _ hk, by omega⟩

/-- A rank where the bound `3k/4 + 144` is smaller than `k`: here `τ = 750` and the bound is
`894`. -/
theorem example_rank_1000 :
    ∃ M : Matroid (Fin 1749),
      (∀ B ∈ baseFamily M, B.card = 1000) ∧ Nine.HasProp (baseFamily M) 7 2 ∧
      ¬ Nine.Coverable (baseFamily M) 749 ∧ ∃ t ≤ 894, Nine.Coverable (baseFamily M) t := by
  have hcard : ∀ B ∈ baseFamily (unif (1000 + 749) 1000 (Nat.le_add_right _ _)), B.card = 1000 :=
    fun B hB => (mem_baseFamily_unif _ _).1 hB
  have h72 := unif_hasProp 1000 749 (by omega)
  obtain ⟨t, ht, hc⟩ := matroid_bound _ _ 1000 hcard h72
  exact ⟨_, hcard, h72, unif_not_coverable 1000 749, t, by omega, hc⟩

/-- In every rank `k ≥ 1` some such matroid needs at least `3k/4` points, so the slope `3/4` in
`MatroidBound` cannot be lowered. -/
theorem slope_sharp (k : ℕ) (hk : 1 ≤ k) :
    ∃ (n : ℕ) (M : Matroid (Fin n)),
      (∀ B ∈ baseFamily M, B.card = k) ∧ Nine.HasProp (baseFamily M) 7 2 ∧
      ∀ t, Nine.Coverable (baseFamily M) t → 3 * k ≤ 4 * t := by
  obtain ⟨n, b, M, -, h1, h2, h3, -, h5⟩ := hypotheses_satisfiable k hk
  refine ⟨n, M, h1, h2, fun t ⟨S, hS, hhit⟩ => ?_⟩
  by_contra hlt
  exact h3 ⟨S, by omega, hhit⟩

end Matroidal
