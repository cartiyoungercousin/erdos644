import Six.Final
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Card
/-! Auditor's file.  No definition of the development occurs in the statements marked [plain]. -/
universe u
open Finset

/-- [plain] the bound, `⌈5k/6⌉` written as `(5k+5)/6` in natural numbers; no decidability assumption -/
theorem Own.unfolded {α : Type u} (H : Set (Finset α)) (k : ℕ) (hu : ∀ A ∈ H, A.card = k)
    (h7 : ∀ f : Fin 7 → Finset α, (∀ i, f i ∈ H) → ∃ x y : α, ∀ i, x ∈ f i ∨ y ∈ f i) :
    ∃ T : Finset α, T.card ≤ (5 * k + 5) / 6 + 1 ∧ ∀ A ∈ H, ∃ x ∈ A, x ∈ T := by
  classical
  obtain ⟨T, hT, hh⟩ := Six.bound_5_6 H k hu (by
    intro f hf
    obtain ⟨x, y, hxy⟩ := h7 f hf
    refine ⟨{x, y}, card_le_two, ?_⟩
    rintro F ⟨i, rfl⟩
    rcases hxy i with h | h
    · exact ⟨x, mem_inter.2 ⟨h, by simp⟩⟩
    · exact ⟨y, mem_inter.2 ⟨h, by simp⟩⟩)
  refine ⟨T, hT.trans (Nat.add_le_add_right ?_ 1), fun A hA => ?_⟩
  · rw [Nat.ceil_le, div_le_iff₀ (by norm_num)]
    have : 5 * k ≤ (5 * k + 5) / 6 * 6 := by omega
    exact_mod_cast this
  · obtain ⟨x, hx⟩ := hh A hA
    exact ⟨x, (mem_inter.1 hx).1, (mem_inter.1 hx).2⟩

/-- all `k`-subsets of `n` points -/
def complete (n k : ℕ) : Set (Finset (Fin n)) := {A | A.card = k}

theorem complete_uniform (n k : ℕ) : (∀ A ∈ complete n k, A.card = k) := fun _ h => h

/-- seven `k`-sets in `n < 7k/4` points: some point is in five of them -/
theorem exists_five {n k : ℕ} (hn : 4 * n < 7 * k) (f : Fin 7 → Finset (Fin n))
    (hf : ∀ i, (f i).card = k) : ∃ x : Fin n, 5 ≤ (univ.filter fun i => x ∈ f i).card := by
  by_contra hc
  push Not at hc
  have hs : ∑ x : Fin n, (univ.filter fun i => x ∈ f i).card = ∑ i : Fin 7, (f i).card := by
    have e1 : ∀ x : Fin n, (univ.filter fun i => x ∈ f i).card = ∑ i : Fin 7, if x ∈ f i then 1 else 0 :=
      fun x => by rw [card_filter]
    have e2 : ∀ i : Fin 7, (f i).card = ∑ x : Fin n, if x ∈ f i then 1 else 0 := fun i => by
      rw [← card_filter]; congr 1; ext x; simp
    simp only [e1]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => (e2 i).symm
  have h1 : ∑ x : Fin n, (univ.filter fun i => x ∈ f i).card ≤ ∑ _x : Fin n, 4 :=
    sum_le_sum fun x _ => by have := hc x; omega
  rw [hs] at h1
  simp only [hf, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h1
  omega

theorem complete_sevenTwo {n k : ℕ} (hk : 1 ≤ k) (hn : 4 * n < 7 * k) (hkn : k ≤ n) :
    ∀ f : Fin 7 → Finset (Fin n), (∀ i, f i ∈ complete n k) → ∃ x y, ∀ i, x ∈ f i ∨ y ∈ f i := by
  intro f hf
  obtain ⟨x, hx⟩ := exists_five hn f hf
  set R := univ.filter fun i => x ∉ f i with hR
  have hR2 : R.card ≤ 2 := by
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin 7))) (p := fun i => x ∈ f i)
    simp only [card_univ, Fintype.card_fin] at this
    rw [hR]
    omega
  -- two members of the family meet, since `2 k > n`
  have meet : ∀ i j, ∃ y, y ∈ f i ∧ y ∈ f j := by
    intro i j
    have h1 := card_union_add_card_inter (f i) (f j)
    have h2 : (f i ∪ f j).card ≤ n := le_trans (card_le_univ _) (by simp)
    rw [hf i, hf j] at h1
    have h3 : 0 < (f i ∩ f j).card := by omega
    obtain ⟨y, hy⟩ := card_pos.1 h3
    exact ⟨y, (mem_inter.1 hy).1, (mem_inter.1 hy).2⟩
  have key : ∃ y, ∀ i ∈ R, y ∈ f i := by
    rcases R.eq_empty_or_nonempty with h0 | ⟨i, hi⟩
    · exact ⟨x, fun i hi => by rw [h0] at hi; simp at hi⟩
    have h1 : (R.erase i).card ≤ 1 := by rw [card_erase_of_mem hi]; omega
    rcases (R.erase i).eq_empty_or_nonempty with h2 | ⟨j, hj⟩
    · obtain ⟨y, hy, -⟩ := meet i i
      refine ⟨y, fun l hl => ?_⟩
      by_cases e : l = i
      · rw [e]; exact hy
      · have : l ∈ R.erase i := mem_erase.2 ⟨e, hl⟩
        rw [h2] at this; simp at this
    · obtain ⟨y, hyi, hyj⟩ := meet i j
      refine ⟨y, fun l hl => ?_⟩
      by_cases e : l = i
      · rw [e]; exact hyi
      · have : l = j := card_le_one.1 h1 l (mem_erase.2 ⟨e, hl⟩) j hj
        rw [this]; exact hyj
  obtain ⟨y, hy⟩ := key
  refine ⟨x, y, fun i => ?_⟩
  by_cases h : x ∈ f i
  · exact Or.inl h
  · exact Or.inr (hy i (by rw [hR]; exact mem_filter.2 ⟨mem_univ _, h⟩))

theorem complete_not_tauLe {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) : ¬ ∃ T : Finset (Fin n), T.card ≤ n - k ∧ ∀ A ∈ complete n k, ∃ x ∈ A, x ∈ T := by
  rintro ⟨T, hT, hh⟩
  have h1 : k ≤ (univ \ T).card := by
    rw [card_sdiff_of_subset (subset_univ T), card_univ, Fintype.card_fin]
    omega
  obtain ⟨A, hA, hAk⟩ := exists_subset_card_eq h1
  obtain ⟨x, hxA, hxT⟩ := hh A hAk
  exact (mem_sdiff.1 (hA hxA)).2 hxT

/-- [plain] for EVERY `k ≥ 1` the hypotheses hold for a nonempty family with `τ > ⌊(7k-1)/4⌋ - k` (about `3k/4`) -/
theorem Own.sat (k : ℕ) (hk : 1 ≤ k) : ∃ (n : ℕ) (H : Set (Finset (Fin n))), H.Nonempty ∧ (∀ A ∈ H, A.card = k) ∧
    (∀ f : Fin 7 → Finset (Fin n), (∀ i, f i ∈ H) → ∃ x y, ∀ i, x ∈ f i ∨ y ∈ f i) ∧
    ¬ ∃ T : Finset (Fin n), T.card ≤ (7 * k - 1) / 4 - k ∧ ∀ A ∈ H, ∃ x ∈ A, x ∈ T := by
  have hkn : k ≤ (7 * k - 1) / 4 := by omega
  have h1 : k ≤ (univ : Finset (Fin ((7 * k - 1) / 4))).card := by simpa using hkn
  obtain ⟨A, -, hA⟩ := exists_subset_card_eq h1
  exact ⟨_, complete _ k, ⟨A, hA⟩, complete_uniform _ _, complete_sevenTwo hk (by omega) hkn, complete_not_tauLe hk hkn⟩

/-- the project's hypotheses themselves are satisfiable for every `k ≥ 1` -/
theorem Own.sat' (k : ℕ) (hk : 1 ≤ k) : ∃ (n : ℕ) (H : Set (Finset (Fin n))), H.Nonempty ∧ Nine.IsUniform H k ∧
    Nine.HasProp H 7 2 := by
  obtain ⟨n, H, a, b, c, -⟩ := Own.sat k hk
  refine ⟨n, H, a, b, fun f hf => ?_⟩
  obtain ⟨x, y, hxy⟩ := c f hf
  refine ⟨{x, y}, card_le_two, ?_⟩
  rintro F ⟨i, rfl⟩
  rcases hxy i with h | h
  · exact ⟨x, mem_inter.2 ⟨h, by simp⟩⟩
  · exact ⟨y, mem_inter.2 ⟨h, by simp⟩⟩

/-- repetition matters for small `k`: six disjoint singletons have no seven DISTINCT members, and `τ = 6 > 2` -/
theorem Own.distinct_fails : ∃ H : Set (Finset (Fin 6)), (∀ A ∈ H, A.card = 1) ∧
    (∀ f : Fin 7 → Finset (Fin 6), Function.Injective f → (∀ i, f i ∈ H) → False) ∧
    ¬ ∃ T : Finset (Fin 6), T.card ≤ (5 * 1 + 5) / 6 + 1 ∧ ∀ A ∈ H, ∃ x ∈ A, x ∈ T := by
  refine ⟨{A | ∃ i, A = {i}}, ?_, ?_, ?_⟩
  · rintro A ⟨i, rfl⟩; simp
  · intro f hf h
    choose g hg using h
    have : Function.Injective g := fun a b e => hf (by rw [hg a, hg b, e])
    simpa using Fintype.card_le_of_injective g this
  · rintro ⟨T, hT, h⟩
    have : (univ : Finset (Fin 6)) ⊆ T := fun i _ => by
      obtain ⟨x, hx, hxT⟩ := h {i} ⟨i, rfl⟩
      rw [mem_singleton] at hx; rwa [← hx]
    have := card_le_card this
    simp at this hT
    omega

#print axioms Own.unfolded
#print axioms Own.sat
#print axioms Own.sat'
#print axioms Own.distinct_fails
#print axioms Six.bound_5_6
set_option pp.universes true in
#check @Six.bound_5_6
#print Nine.IsUniform
#print Nine.HasProp
#print Nine.Coverable
