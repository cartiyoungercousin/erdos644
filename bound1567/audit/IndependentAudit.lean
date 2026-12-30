import AuditProof
/-! Auditor's file: the statement written out with no definition of the development. -/
universe u
/-- fully unfolded, for any type and any (possibly infinite) family -/
theorem Own.unfolded {α : Type u} (H : Set (Finset α)) (k : ℕ)
    (hu : ∀ A ∈ H, A.card = k)
    (h7 : ∀ f : Fin 7 → Finset α, (∀ i, f i ∈ H) → ∃ x y : α, ∀ i, x ∈ f i ∨ y ∈ f i) :
    ∃ T : Finset α, T.card ≤ ⌈(156700 * k : ℚ) / 187000⌉₊ + 2 * 10 ^ 12 ∧ ∀ A ∈ H, ∃ x ∈ A, x ∈ T := by
  rw [AuditProof.ceil_eq]; exact AuditProof.all α H k hu h7
/-- same for `k ≥ 10^12`, additive term 1000002 -/
theorem Own.unfolded_large {α : Type u} (H : Set (Finset α)) (k : ℕ) (hk : 10 ^ 12 ≤ k)
    (hu : ∀ A ∈ H, A.card = k)
    (h7 : ∀ f : Fin 7 → Finset α, (∀ i, f i ∈ H) → ∃ x y : α, ∀ i, x ∈ f i ∨ y ∈ f i) :
    ∃ T : Finset α, T.card ≤ ⌈(156700 * k : ℚ) / 187000⌉₊ + 1000002 ∧ ∀ A ∈ H, ∃ x ∈ A, x ∈ T := by
  rw [AuditProof.ceil_eq]; exact AuditProof.large α H k hk hu h7
/-- all hypotheses hold together at `k = 4·10^13`, for a nonempty family with `τ > 3·10^13 - 1` -/
theorem Own.sat : ∃ (n : ℕ) (H : Set (Finset (Fin n))), H.Nonempty ∧ Nine.IsUniform H (4 * 10 ^ 13) ∧
    Nine.HasProp H 7 2 ∧ ¬ Nine.Coverable H (3 * 10 ^ 13 - 1) := by
  obtain ⟨H, a, b, c, d⟩ := AuditProof.nonVacuous (4 * 10 ^ 13) (by norm_num)
  refine ⟨_, H, c, a, (AuditProof.sevenTwo_iff H).1 b, fun h => d ?_⟩
  exact AuditProof.TauLe.mono ((AuditProof.tauLe_iff H _).2 h) (by norm_num)
/-- the budget constant used by the certificate -/
example : Cand.BUDGET = 156700 := rfl
#print axioms Own.unfolded
#print axioms Own.unfolded_large
#print axioms Own.sat
