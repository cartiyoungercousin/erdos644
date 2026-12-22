import Cert087.Cells
import Cert8575.Closure

/-!
# The three closures at `t = 3001/3500`

Keep `E, F, G, K` (Q), two of the members and `K` (T), or `E, F, G` (S).  The cells, the counts and
the membership masks are those of `Cert087.Cells`.
-/

namespace Cert8575
open Erdos644 Cert087

variable {α : Type*} [DecidableEq α] {E F G K : Finset α} {k : ℕ}

theorem closeQ {H : Finset (Finset α)} (hprop : HasPropertyAtMost H 7 2) {T : ℕ} (hτ : ¬ CoverableBy H T)
    (hT : 3001 * (k:ℤ) + 10500 ≤ 3500 * (T:ℤ)) (hE : E ∈ H) (hF : F ∈ H) (hG : G ∈ H) (hK : K ∈ H)
    (q : Quad E F G K k) {sl : ℕ} (hs : ∀ c, sealedB sl c = true → K ∩ cell E F G c = ∅)
    (l : List (Class × List ℕ)) (hl : PatOK (cnt E F G K) k (strat sl 0) l) : False := by
  refine closure (cnt E F G K) k hprop hτ hT (strat sl 0) (Or.inl rfl)
    (by show 15 ≠ 0; decide)
    {E, F, G, K} ?_ ⟨E, by simp⟩ ?_ (mask E F G K) (E ∪ F ∪ G ∪ K) (fun x => mask_mem) ?_
    (fun r hr _ => region_card q _ sl r hr) (region_all q hs) l hl
  · intro A hA; simp only [Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl | rfl <;> assumption
  · exact Nat.add_le_add_right Finset.card_le_four 3
  · intro x y h
    have h1 := h E (by simp); have h2 := h F (by simp); have h3 := h G (by simp); have h4 := h K (by simp)
    exact mB_full _ _ _ _ _ _ _ _ (by simpa using h1) (by simpa using h2) (by simpa using h3) (by simpa using h4)

theorem closeS {H : Finset (Finset α)} (hprop : HasPropertyAtMost H 7 2) {T : ℕ} (hτ : ¬ CoverableBy H T)
    (hT : 3001 * (k:ℤ) + 10500 ≤ 3500 * (T:ℤ)) (hE : E ∈ H) (hF : F ∈ H) (hG : G ∈ H)
    (q : Quad E F G K k) (l : List (Class × List ℕ)) (hl : PatOK (cnt E F G K) k stratS l) : False := by
  have big : ∀ x, mask E F G ∅ x = mB (decide (x ∈ E)) (decide (x ∈ F)) (decide (x ∈ G)) false := by
    intro x; simp [mask]
  refine closure (cnt E F G K) k hprop hτ hT stratS (Or.inr rfl) (by decide)
    {E, F, G} ?_ ⟨E, by simp⟩ ?_ (mask E F G ∅) (E ∪ F ∪ G ∪ ∅) (fun x => mask_mem) ?_ ?_ ?_ l hl
  · intro A hA; simp only [Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl <;> assumption
  · exact Nat.add_le_add_right Finset.card_le_three 4
  · intro x y h
    have h1 := h E (by simp); have h2 := h F (by simp); have h3 := h G (by simp)
    rw [big, big]
    exact mB_fullS _ _ _ _ _ _ (by simpa using h1) (by simpa using h2) (by simpa using h3)
  · intro r hr _
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hr
    show _ ≤ ev _ _ (size c)
    rw [ev_size q]
    exact sub_card (fun x hx => mem_cell (List.mem_range.1 hc) (by rw [← big]; exact hx))
  · intro x hx
    rw [big] at hx ⊢
    obtain ⟨c, hc, h⟩ := mB_S _ _ _ (by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact fun h => q.good x h.1.1 h.1.2 h.2) hx
    exact ⟨_, List.mem_map.2 ⟨c, hc, rfl⟩, rfl, h.symm⟩

theorem closeT {H : Finset (Finset α)} (hprop : HasPropertyAtMost H 7 2) {T : ℕ} (hτ : ¬ CoverableBy H T)
    (hT : 3001 * (k:ℤ) + 10500 ≤ 3500 * (T:ℤ)) (hE : E ∈ H) (hF : F ∈ H) (hG : G ∈ H) (hK : K ∈ H)
    (q : Quad E F G K k) {sl : ℕ} (hs : ∀ c, sealedB sl c = true → K ∩ cell E F G c = ∅)
    {c : ℕ} (hc : c < 3) (hsc : sealedB sl c = true)
    (l : List (Class × List ℕ)) (hl : PatOK (cnt E F G K) k (stratT sl c) l) : False := by
  have hcore := hs c hsc
  have hc' : c = 0 ∨ c = 1 ∨ c = 2 := by omega
  have key : ∀ x, mask E F G K x &&& (edge1 c ||| edge2 c ||| 8) ≠ edge1 c ||| edge2 c ||| 8 := by
    intro x h
    obtain ⟨t0, t1, t2⟩ := mB_coreT (decide (x ∈ E)) (decide (x ∈ F)) (decide (x ∈ G)) (decide (x ∈ K))
    have : x ∈ K ∩ cell E F G c := by
      rcases hc' with rfl | rfl | rfl
      · have := t0 h; simp at this; simp [cell, this]
      · have := t1 h; simp at this; simp [cell, this]
      · have := t2 h; simp at this; simp [cell, this]
    rw [hcore] at this; simp at this
  refine closure (cnt E F G K) k hprop hτ hT (stratT sl c) (Or.inr rfl)
    (by rcases hc' with rfl | rfl | rfl <;> simp [stratT, edge1, edge2])
    {edgeOf E F G (edge1 c), edgeOf E F G (edge2 c), K} ?_ ⟨K, by simp⟩ ?_
    (fun x => mask E F G K x &&& (edge1 c ||| edge2 c ||| 8)) (E ∪ F ∪ G ∪ K)
    (fun x h => mask_mem (fun h0 => h (by show _ &&& _ = _; rw [h0, Nat.zero_and]))) ?_ ?_ ?_ l hl
  · intro A hA; simp only [Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hc' with rfl | rfl | rfl <;> rcases hA with rfl | rfl | rfl <;>
      first | exact hE | exact hF | exact hG | exact hK
  · exact Nat.add_le_add_right Finset.card_le_three 4
  · intro x y h
    have h1 := h _ (Finset.mem_insert_self _ _)
    have h2 := h _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have h3 := h K (by simp)
    obtain ⟨t0, t1, t2⟩ := mB_fullT (decide (x ∈ E)) (decide (x ∈ F)) (decide (x ∈ G)) (decide (x ∈ K))
      (decide (y ∈ E)) (decide (y ∈ F)) (decide (y ∈ G)) (decide (y ∈ K))
    rcases hc' with rfl | rfl | rfl
    · exact t0 (by simpa [edgeOf, edge1] using h1) (by simpa [edgeOf, edge2] using h2) (by simpa using h3)
    · exact t1 (by simpa [edgeOf, edge1] using h1) (by simpa [edgeOf, edge2] using h2) (by simpa using h3)
    · exact t2 (by simpa [edgeOf, edge1] using h1) (by simpa [edgeOf, edge2] using h2) (by simpa using h3)
  · intro r hr _
    obtain ⟨mm, hmm, rfl⟩ := List.mem_map.1 hr
    refine group_card q hs _ mm ?_
    intro h0
    rw [h0] at hmm
    rcases hc' with rfl | rfl | rfl <;> exact absurd hmm (by decide)
  · intro x hx
    exact ⟨_, List.mem_map.2 ⟨_, mB_T c (List.mem_range.2 hc) _ _ _ _ hx (key x), rfl⟩, rfl, rfl⟩

end Cert8575
