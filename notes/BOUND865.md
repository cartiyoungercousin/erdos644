# A stronger machine-checked bound: τ ≤ ⌈173k/200⌉ + 3 (not a solution of #644)

**Theorem.** Every finite k-uniform family in which any at most 7 members have a 2-point transversal has
τ ≤ ⌈173k/200⌉ + 3, on any number of points. Lean: `Erdos644.bound_865_ceil` in `Cert865/Main.lean`
(`bound_865'` states it with the definitions unfolded and exactly seven members, for families of at least 7 sets).

**Check it.** `lake build Cert865`. `Main.lean` prints the axioms used: only `propext`, `Classical.choice`,
`Quot.sound`. No `sorry`, no `native_decide`.

**How.** The method of `BOUND87.md` with a smaller certificate (102 cells) and a tighter rounding step
(`Cert865/Round.lean`), which lowers the additive constant.

**What it is not.** It is below the published ⌈7k/8⌉ for k ≥ 393 (checked for k up to 20000). Smaller constants
have been claimed in unrefereed releases, so no priority or record is claimed here. It says nothing new about the
conjectured 3k/4.
