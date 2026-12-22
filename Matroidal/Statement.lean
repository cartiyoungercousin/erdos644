import Nine.Defs
import Mathlib.Combinatorics.Matroid.Rank.Finite

/-!
# Statement: matroid base families

`MatroidBound C`: if the bases of a matroid on a finite set, all of size `k`, have the (7,2) property,
then some `t` with `4t ≤ 3k + C` points meet every base, i.e. `τ ≤ 3k/4 + C/4`.
-/

universe u

namespace Matroidal

/-- The bases of `M`, as finite sets. -/
def baseFamily {α : Type u} [DecidableEq α] (M : Matroid α) : Set (Finset α) :=
  {B | M.IsBase (B : Set α)}

/-- The theorem to be proved, with the constant as a parameter. -/
def MatroidBound (C : ℕ) : Prop :=
  ∀ (α : Type u) [Fintype α] [DecidableEq α] (M : Matroid α) (k : ℕ),
    (∀ B ∈ baseFamily M, B.card = k) → Nine.HasProp (baseFamily M) 7 2 →
    ∃ t, 4 * t ≤ 3 * k + C ∧ Nine.Coverable (baseFamily M) t

end Matroidal
