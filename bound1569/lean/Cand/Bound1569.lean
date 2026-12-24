import Cand.Final

/-!
# The statement with numerals: `τ ≤ ⌈156900 k / 187000⌉ + 2·10¹²`, that is `τ ≤ 156.9 k / 187 + O(1)`

This file is specific to `Cand.BUDGET = 156900`.

Built on F. Moreno Ruiz's proof of 157k/187 ("A bound of 157/187 for property (7,2)",
https://github.com/f3rnandomoreno/erdos-644-transversal-bounds): its Lemmas 1-4 (formalised here with the
budget variable), and, as moves of the computer search, its requests and 13 of its covering patterns.
No later lemma of that proof is assumed.
-/

namespace Cand

variable {α : Type*} [DecidableEq α]

/-- **The theorem** (large `k`): `τ(H) ≤ ⌈156900 k / 187000⌉ + 1000002` when `k ≥ 10¹²`. -/
theorem bound_1569_large (H : Set (Finset α)) (k : ℕ) (hk : 1000000000000 ≤ k) (hu : Nine.IsUniform H k)
    (hp : Nine.HasProp H 7 2) :
    Nine.Coverable H (⌈(156900 * k : ℚ) / 187000⌉₊ + 1000002) := by
  have h := bound_large H k hk hu hp
  have e : (BUDGET : ℚ) = 156900 := by norm_num [BUDGET]
  rwa [e] at h

/-- **The theorem**: `τ(H) ≤ ⌈156900 k / 187000⌉ + 2·10¹²`, for every `k`. -/
theorem bound_1569 (H : Set (Finset α)) (k : ℕ) (hu : Nine.IsUniform H k)
    (hp : Nine.HasProp H 7 2) :
    Nine.Coverable H (⌈(156900 * k : ℚ) / 187000⌉₊ + 2000000000000) := by
  have h := bound_budget H k hu hp
  have e : (BUDGET : ℚ) = 156900 := by norm_num [BUDGET]
  rwa [e] at h

#print axioms bound_1569_large
#print axioms bound_1569

end Cand
