import Bound157.Final
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Finite.Basic

/- the theorem restated without the definitions of `Nine` -/
example {α : Type} [DecidableEq α] (H : Finset (Finset α)) (k : ℕ) (hk : 1 ≤ k)
    (hu : ∀ E ∈ H, E.card = k)
    (h72 : ∀ E : Fin 7 → Finset α, (∀ i, E i ∈ H) →
      ∃ S : Finset α, S.card ≤ 2 ∧ ∀ i, (E i ∩ S).Nonempty) :
    ∃ S : Finset α, S.card ≤ ⌈(157 * k : ℚ) / 187⌉₊ + 1 ∧ ∀ E ∈ H, (E ∩ S).Nonempty := by
  refine Bound157.main (α := α) (H : Set (Finset α)) k hk (Set.toFinite _) (fun E hE => hu E hE) ?_
  intro E hE
  obtain ⟨S, hS, h⟩ := h72 E hE
  exact ⟨S, hS, by rintro _ ⟨i, rfl⟩; exact h i⟩

#print axioms Bound157.main
