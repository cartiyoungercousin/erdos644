# A stronger machine-checked bound: τ ≤ ⌈3001k/3500⌉ + 3 (not a solution of #644)

**Theorem.** Every finite k-uniform family in which any at most 7 members have a 2-point transversal has
τ ≤ ⌈3001k/3500⌉ + 3, on any number of points (3001/3500 ≈ 0.8574). Lean: `Erdos644.bound_8575_ceil` in
`Cert8575/Main.lean` (`bound_8575'` states it with exactly seven members).

**Check it.** `lake build Cert8575`. `Main.lean` prints the axioms used: only `propext`, `Classical.choice`,
`Quot.sound`. No `sorry`, no `native_decide`.

**How.** The method of `BOUND87.md` and `BOUND865.md` with a new certificate (98 cells).

**What it is not.** It is below the published ⌈7k/8⌉ for k ≥ 225 (checked for k below 200000), and never above the
bound of `BOUND865.md` in that range. Smaller constants have been claimed in unrefereed releases, so no priority or
record is claimed here. It says nothing new about the conjectured 3k/4.
