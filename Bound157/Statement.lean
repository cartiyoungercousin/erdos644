import Nine.Defs
import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Statement: `f(k,7) ≤ ⌈157k/187⌉ + 1`

Theorem of F. Moreno Ruiz, "A bound of 157/187 for property (7,2)", 21 December 2026.
The mathematics is due to that author; this directory is a Lean formalisation of the written proof.

Every finite `k`-uniform family, `k ≥ 1`, in which any 7 members are met by some 2 points can be met
by `⌈157k/187⌉ + 1` points.
-/

namespace Bound157

/-- The theorem, as a proposition. -/
def Statement.{u} : Prop :=
  ∀ {α : Type u} [DecidableEq α] (H : Set (Finset α)) (k : ℕ), 1 ≤ k → H.Finite →
    Nine.IsUniform H k → Nine.HasProp H 7 2 →
    Nine.Coverable H (⌈(157 * k : ℚ) / 187⌉₊ + 1)

end Bound157
