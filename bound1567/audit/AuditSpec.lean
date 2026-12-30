/-
Mathlib-only restatement (adapted from the audit of the 156.9 proof) of what is claimed.  Only Mathlib is imported: no file of the audited
development is used here.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Rat.Floor

universe u

namespace AuditSpec

/-- every member of `H` has exactly `k` points -/
def Uniform {α : Type u} (H : Set (Finset α)) (k : ℕ) : Prop := ∀ A ∈ H, A.card = k

/-- any seven members (repetitions allowed) are met by two points -/
def SevenTwo {α : Type u} (H : Set (Finset α)) : Prop :=
  ∀ f : Fin 7 → Finset α, (∀ i, f i ∈ H) → ∃ x y : α, ∀ i, x ∈ f i ∨ y ∈ f i

/-- `τ(H) ≤ t` -/
def TauLe {α : Type u} (H : Set (Finset α)) (t : ℕ) : Prop :=
  ∃ T : Finset α, T.card ≤ t ∧ ∀ A ∈ H, ∃ x ∈ A, x ∈ T

/-- large `k`; `(n + 186999) / 187000` is `⌈n / 187000⌉` in natural numbers -/
def ClaimLarge : Prop :=
  ∀ (α : Type u) (H : Set (Finset α)) (k : ℕ), 1000000000000 ≤ k → Uniform H k → SevenTwo H →
    TauLe H ((156700 * k + 186999) / 187000 + 1000002)

/-- every `k` -/
def ClaimAll : Prop :=
  ∀ (α : Type u) (H : Set (Finset α)) (k : ℕ), Uniform H k → SevenTwo H →
    TauLe H ((156700 * k + 186999) / 187000 + 2000000000000)

/-- `τ ≤ (156.7/187 + ε) k` for `k` large, uniformly in the family and the ground set -/
def ClaimAsymp : Prop :=
  ∀ ε : ℚ, 0 < ε → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ (α : Type u) (H : Set (Finset α)),
    Uniform H k → SevenTwo H → TauLe H ⌊((1567 / 1870 : ℚ) + ε) * (k : ℚ)⌋₊

/-- the hypotheses are satisfiable with `τ` close to `3k/4`: for every `k ≥ 1` the family of all
`k`-subsets of `n = (7k - 1) / 4` points has the property and `τ > n - k` -/
def ClaimNonVacuous : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ H : Set (Finset (Fin ((7 * k - 1) / 4))),
    Uniform H k ∧ SevenTwo H ∧ H.Nonempty ∧ ¬ TauLe H ((7 * k - 1) / 4 - k)

end AuditSpec
