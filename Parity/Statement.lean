import Nine.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Statement: F₂-quotient (parity-type) families

`ParityBound α` says: if the family of all `k`-sets whose label sum lies in `S` has the (7,2)
property, then its covering number `t` satisfies `4t ≤ 3k + 12d + 27`, i.e. `t < 3k/4 + 3d + 7`.
`ThreeBases` is the one outside input (Edmonds: three disjoint bases), stated for vector families.
-/

namespace Parity

/-- Rank of the vectors indexed by `S`. -/
noncomputable def rk (K : Type*) [Field K] {α W : Type*} [AddCommGroup W] [Module K W]
    (v : α → W) (S : Finset α) : ℕ :=
  Module.finrank K (Submodule.span K (v '' (S : Set α)))

/-- Edmonds' condition for three disjoint bases, and its conclusion. -/
def ThreeBases (K : Type*) [Field K] {α W : Type*} [DecidableEq α] [AddCommGroup W] [Module K W]
    (v : α → W) : Prop :=
  ∀ Y : Finset α, (∀ F ⊆ Y, 3 * (rk K v Y - rk K v F) ≤ (Y \ F).card) →
    ∃ B : Fin 3 → Finset α, (∀ i, B i ⊆ Y) ∧ (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
      (∀ i, (B i).card = rk K v Y ∧ rk K v (B i) = rk K v Y)

/-- The family of all `k`-sets whose label sum lies in `S`. -/
def quotientFamily {α : Type*} {d : ℕ} (σ : α → (Fin d → ZMod 2)) (S : Set (Fin d → ZMod 2))
    (k : ℕ) : Set (Finset α) :=
  {A | A.card = k ∧ (∑ x ∈ A, σ x) ∈ S}

/-- The theorem to be proved. -/
def ParityBound (α : Type*) [Fintype α] [DecidableEq α] : Prop :=
  ∀ (d k : ℕ) (σ : α → (Fin d → ZMod 2)) (S : Set (Fin d → ZMod 2)),
    Nine.HasProp (quotientFamily σ S k) 7 2 →
    ∃ t, 4 * t ≤ 3 * k + 12 * d + 27 ∧ Nine.Coverable (quotientFamily σ S k) t

end Parity
