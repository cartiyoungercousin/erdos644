import Six.Final
/-! Independent restatement with no project definitions. -/
theorem audit {α : Type*} [DecidableEq α] (H : Set (Finset α)) (k : ℕ) (hu : ∀ E ∈ H, E.card = k)
    (hp : ∀ E : Fin 7 → Finset α, (∀ i, E i ∈ H) →
      ∃ S : Finset α, S.card ≤ 2 ∧ ∀ i, (E i ∩ S).Nonempty) :
    ∃ S : Finset α, S.card ≤ ⌈(5 * k : ℚ) / 6⌉₊ + 1 ∧ ∀ E ∈ H, (E ∩ S).Nonempty :=
  Six.bound_5_6 H k hu fun E hE => by
    obtain ⟨S, h1, h2⟩ := hp E hE
    exact ⟨S, h1, by rintro _ ⟨i, rfl⟩; exact h2 i⟩
#print axioms audit
