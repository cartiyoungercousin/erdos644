# τ ≤ 156.7k/187 + O(1) for every k-uniform (7,2)-family

This is an upper bound toward Erdős problem #644. **It does not solve it:** the conjectured 3k/4 is 140.25k/187.
**It is not the lowest bound that has been claimed** (see "Lower claims by others").

**The statement** (`lean/Cand/Bound1567.lean`), for any family H of k-element sets in which every 7 members are met by 2
points:

- `Cand.bound_1567_large`: if k ≥ 10¹², then τ(H) ≤ ⌈156700k/187000⌉ + 1000002.
- `Cand.bound_1567`: for every k, τ(H) ≤ ⌈156700k/187000⌉ + 2·10¹².

So τ(H) ≤ 156.7k/187 + O(1), about 0.83797k. For k < 10¹² the second bound is weaker than the trivial τ ≤ 2k.

## Credit

This improves [`bound1569/`](../bound1569/) by a small amount.

- F. Moreno Ruiz, "A bound of 157/187 for property (7,2)",
  <https://github.com/f3rnandomoreno/erdos-644-transversal-bounds>: the method, its Lemmas 1–4 (formalised here with the
  budget left variable), its first request and 12 of its covering patterns.
- L. Lopez Sanz (direction) and OpenAI Codex, <https://github.com/llopez-s/erdos-644-adaptive>, sixth note: the upper
  gap lemma and four further requests (R, N, D, O). Only the choice of those questions is used; every reply is rebuilt
  here. **The improvement over 156.9 comes from adding them.**

## Lower claims by others (as of 30 December 2026)

- llopez-s (above): 5k/6 + 1. Since formalised in Lean here: [`bound56/`](../bound56/).
- Keven Crick, <https://github.com/Keven-Crick/erdos-644-property-7-2-upper-bound>: 61k/73 + 1. The author reports a
  full Lean proof; we checked a certificate but have not built the Lean.

## Check it yourself

Tested on Linux x86-64 only, with AVX2 and GNU tools. It needs Lean 4.37.0-rc1 with Mathlib (the versions pinned by this
repository), Python 3 with `numpy` and `highspy`, and g++. From the repository root:

```bash
lake exe cache get
MATHLIB_PATH=$(lake env printenv LEAN_PATH) sh bound1567/reproduce.sh /tmp/bound1567
```

The script builds the search tool, regenerates the case tree (too large to store here), and checks it with the Lean
kernel. It prints the axioms of the two theorems: `propext`, `Classical.choice`, `Quot.sound`. Allow over an hour and
about 9 GB of memory. The case tree depends on floating-point results, so on another machine it may come out differently
or the search may fail to close; whatever it produces, the kernel checks it.

## What has been checked, and what has not

- Checked: the Lean kernel, with no `sorry` and no `native_decide`.
- A separate AI session (same model family) audited it: restated the theorems without the development's definitions,
  showed the hypotheses are satisfiable, rebuilt 117 modules with identical output and replayed them with `leanchecker`
  (without `--fresh`). `audit/IndependentAudit.lean` is its test file.
- A second, independent kernel (nanoda 0.4.31) also accepts both theorems, with only the three axioms allowed
  (31 December; the certificate data of one rebuild, Mathlib taken as prebuilt).
- **Not checked:** no human referee, and whether it is new has not been checked thoroughly.
- There is no written paper proof of the step beyond Lemmas 1–4; it is the certificate tree.
