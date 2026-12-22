# A machine-checked bound: τ ≤ ⌈87k/100⌉ + 52 (not a solution of #644)

*A stronger bound, τ ≤ ⌈173k/200⌉ + 3, is in [BOUND865.md](BOUND865.md).*

**Theorem.** Every finite k-uniform family in which any at most 7 members have a 2-point transversal has
τ ≤ ⌈87k/100⌉ + 52, on any number of points. Lean: `Erdos644.bound_87_ceil` in `Cert087/Main.lean`
(`bound_87'` states it with the definitions unfolded and exactly seven members, k ≥ 1).

**Check it.** `lake build Cert087` (about 7 minutes after Mathlib). `Main.lean` prints the axioms used:
only `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, no `native_decide`.

**How.** Take a triple of members with no common point that minimises 8s₁ + s₂ (the two largest pairwise
intersections). Make one request that depends on the triple's sizes, then close with three or four more
requests. A case certificate over the triple's sizes (121 cells, rational multipliers, in the `Data*` files)
is checked by the Lean kernel.

**What it is not.**
- It beats the published ⌈7k/8⌉ (Fon-Der-Flaass, Kostochka, Woodall 1999) only for k ≥ 10600, and by a little.
- Smaller constants have been claimed in unrefereed releases. No priority or record is claimed here; this note
  only reports that this bound is checked by Lean.
- It says nothing new about the conjectured 3k/4.
