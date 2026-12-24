/-
The auditor's statements (AuditSpec.lean, Mathlib only) proved from the audited theorems,
and a witness that the hypotheses are satisfiable.
-/
import AuditSpec
import Cand.Bound1569
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Fin

universe u

namespace AuditProof

open AuditSpec Finset

/-! ## the two notions of the hypotheses and of the conclusion agree -/

theorem sevenTwo_iff {α : Type u} [DecidableEq α] (H : Set (Finset α)) :
    SevenTwo H ↔ Nine.HasProp H 7 2 := by
  constructor
  · intro h E hE
    obtain ⟨x, y, hxy⟩ := h E hE
    refine ⟨{x, y}, Finset.card_le_two, ?_⟩
    rintro F ⟨i, rfl⟩
    rcases hxy i with h | h
    · exact ⟨x, mem_inter.2 ⟨h, by simp⟩⟩
    · exact ⟨y, mem_inter.2 ⟨h, by simp⟩⟩
  · intro h f hf
    obtain ⟨S, hS, hh⟩ := h f hf
    have hne : ∀ i, (f i ∩ S).Nonempty := fun i => hh _ ⟨i, rfl⟩
    obtain ⟨z, hz⟩ := hne 0
    have hzS := (mem_inter.1 hz).2
    have h1 : (S.erase z).card ≤ 1 := by rw [card_erase_of_mem hzS]; omega
    have hpair : ∃ y : α, ∀ w ∈ S, w = z ∨ w = y := by
      rcases (S.erase z).eq_empty_or_nonempty with h2 | ⟨y, hy⟩
      · refine ⟨z, fun w hw => ?_⟩
        by_cases e : w = z
        · exact Or.inl e
        · have : w ∈ S.erase z := mem_erase.2 ⟨e, hw⟩
          rw [h2] at this; simp at this
      · refine ⟨y, fun w hw => ?_⟩
        by_cases e : w = z
        · exact Or.inl e
        · exact Or.inr (card_le_one.1 h1 w (mem_erase.2 ⟨e, hw⟩) y hy)
    obtain ⟨y, hy⟩ := hpair
    refine ⟨z, y, fun i => ?_⟩
    obtain ⟨w, hw⟩ := hne i
    obtain ⟨hwf, hwS⟩ := mem_inter.1 hw
    rcases hy w hwS with rfl | rfl
    · exact Or.inl hwf
    · exact Or.inr hwf

theorem tauLe_iff {α : Type u} [DecidableEq α] (H : Set (Finset α)) (t : ℕ) :
    TauLe H t ↔ Nine.Coverable H t := by
  unfold TauLe Nine.Coverable
  refine exists_congr fun T => and_congr_right fun _ => ?_
  refine forall₂_congr fun E _ => ?_
  simp only [Finset.Nonempty, mem_inter]

/-! ## the rounded-up quotient -/

theorem ceil_eq (k : ℕ) : ⌈(156900 * k : ℚ) / 187000⌉₊ = (156900 * k + 186999) / 187000 := by
  obtain ⟨q, hq⟩ : ∃ q, q = (156900 * k + 186999) / 187000 := ⟨_, rfl⟩
  have h1 : 156900 * k ≤ 187000 * q := by omega
  have h2 : 187000 * q < 156900 * k + 187000 := by omega
  rw [← hq]
  apply le_antisymm
  · rw [Nat.ceil_le, div_le_iff₀ (by norm_num)]
    have : (156900 : ℚ) * k ≤ 187000 * q := by exact_mod_cast h1
    linarith
  · rcases Nat.eq_zero_or_pos q with h0 | h0
    · omega
    have : q - 1 < ⌈(156900 * k : ℚ) / 187000⌉₊ := by
      rw [Nat.lt_ceil, lt_div_iff₀ (by norm_num)]
      have h3 : 187000 * (q - 1) < 156900 * k := by omega
      have : (187000 : ℚ) * ((q - 1 : ℕ) : ℚ) < 156900 * k := by exact_mod_cast h3
      linarith
    omega

/-! ## the claims -/

theorem large : ClaimLarge.{u} := by
  intro α H k hk hu h72
  classical
  rw [tauLe_iff, ← ceil_eq]
  exact Cand.bound_1569_large H k hk hu ((sevenTwo_iff H).1 h72)

theorem all : ClaimAll.{u} := by
  intro α H k hu h72
  classical
  rw [tauLe_iff, ← ceil_eq]
  exact Cand.bound_1569 H k hu ((sevenTwo_iff H).1 h72)

theorem TauLe.mono {α : Type u} {H : Set (Finset α)} {s t : ℕ} (h : TauLe H s) (hst : s ≤ t) :
    TauLe H t := by
  obtain ⟨T, hT, hh⟩ := h
  exact ⟨T, le_trans hT hst, hh⟩

theorem asymp : ClaimAsymp.{u} := by
  intro ε hε
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (1000004 : ℚ) / ε ≤ N := ⟨_, Nat.le_ceil _⟩
  refine ⟨max N 1000000000000, fun k hk α H hu h72 => ?_⟩
  have hk1 : 1000000000000 ≤ k := le_trans (le_max_right _ _) hk
  have hk2 : N ≤ k := le_trans (le_max_left _ _) hk
  refine TauLe.mono (large α H k hk1 hu h72) ?_
  rw [Nat.le_floor_iff (by positivity)]
  have h1 : (1000004 : ℚ) / ε ≤ k := le_trans hN (by exact_mod_cast hk2)
  have h2 : (1000004 : ℚ) ≤ ε * k := by
    rw [div_le_iff₀ hε] at h1; linarith
  obtain ⟨q, hq⟩ : ∃ q, q = (156900 * k + 186999) / 187000 := ⟨_, rfl⟩
  have h3 : 187000 * q < 156900 * k + 187000 := by omega
  have h4 : (187000 : ℚ) * q < 156900 * k + 187000 := by exact_mod_cast h3
  rw [← hq]
  push_cast
  rw [add_mul]
  linarith

/-! ## non-vacuity: the complete family -/

/-- all `k`-subsets of `n` points -/
def complete (n k : ℕ) : Set (Finset (Fin n)) := {A | A.card = k}

theorem complete_uniform (n k : ℕ) : Uniform (complete n k) k := fun _ h => h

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
    SevenTwo (complete n k) := by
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

theorem complete_not_tauLe {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) : ¬ TauLe (complete n k) (n - k) := by
  rintro ⟨T, hT, hh⟩
  have h1 : k ≤ (univ \ T).card := by
    rw [card_sdiff_of_subset (subset_univ T), card_univ, Fintype.card_fin]
    omega
  obtain ⟨A, hA, hAk⟩ := exists_subset_card_eq h1
  obtain ⟨x, hxA, hxT⟩ := hh A hAk
  exact (mem_sdiff.1 (hA hxA)).2 hxT

theorem nonVacuous : ClaimNonVacuous := by
  intro k hk
  have hkn : k ≤ (7 * k - 1) / 4 := by omega
  have hn : 4 * ((7 * k - 1) / 4) < 7 * k := by omega
  refine ⟨complete _ k, complete_uniform _ _, complete_sevenTwo hk hn hkn, ?_,
    complete_not_tauLe hk hkn⟩
  have h1 : k ≤ (univ : Finset (Fin ((7 * k - 1) / 4))).card := by simpa using hkn
  obtain ⟨A, -, hA⟩ := exists_subset_card_eq h1
  exact ⟨A, hA⟩

end AuditProof

#print axioms AuditProof.large
#print axioms AuditProof.all
#print axioms AuditProof.asymp
#print axioms AuditProof.nonVacuous
#print axioms Cand.bound_1569_large
#print axioms Cand.bound_1569
set_option pp.universes true in
#check @Cand.bound_1569_large
set_option pp.universes true in
#check @Cand.bound_1569
#print AuditSpec.ClaimLarge
#print AuditSpec.ClaimAll
#print AuditSpec.ClaimAsymp
#print AuditSpec.ClaimNonVacuous
#print AuditSpec.TauLe
#print AuditSpec.SevenTwo
#print AuditSpec.Uniform
#print Nine.Coverable
#print Nine.HasProp
#print Nine.IsUniform
