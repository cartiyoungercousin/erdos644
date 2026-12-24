# τ ≤ 156.9k/187 + O(1) for every k-uniform (7,2)-family

This is an upper bound toward Erdős problem #644. **It does not solve it:** the conjectured 3k/4 is 140.25k/187.

**The statement** (`lean/Cand/Bound1569.lean`), for any family H of k-element sets in which every 7 members are met by 2
points:

- `Cand.bound_1569_large`: if k ≥ 10¹², then τ(H) ≤ ⌈156900k/187000⌉ + 1000002.
- `Cand.bound_1569`: for every k, τ(H) ≤ ⌈156900k/187000⌉ + 2·10¹².

So τ(H) ≤ 156.9k/187 + O(1), about 0.83904k.

## Credit

This is built on F. Moreno Ruiz's proof of 157k/187 ("A bound of 157/187 for property (7,2)",
<https://github.com/f3rnandomoreno/erdos-644-transversal-bounds>): its Lemmas 1–4 (formalised here with the budget left
variable), and, as moves of a computer search, its requests or variants of them and its covering patterns: 13 of the 22
patterns that appear in the certificate come from that proof, and the other 9 were found by our own search. No later
lemma of that proof is assumed. The method is that author's, and the improvement over their bound is small.

## How it works

Lemmas 1–4 give three members of H with constraints on how they overlap. A computer search then asks H for further
members that avoid chosen point sets, and splits into cases until every case contains seven members that two points
cannot meet. The search writes its case tree out as Lean data, and the Lean kernel checks every step. The search itself
uses floating-point linear programming, but it is not part of the proof.

## Check it yourself

Tested on Linux x86-64 only. It needs a processor with AVX2 and GNU tools (the search uses AVX2 code and GNU `sed`), so it
will not run as written on ARM machines or macOS. It also needs Lean 4.37.0-rc1 with Mathlib (the versions pinned by this
repository), Python 3 with `numpy` and `highspy` (tested with numpy 2.5.3 and HiGHS 1.16.1), and g++. From the repository
root:

```bash
lake exe cache get
MATHLIB_PATH=$(lake env printenv LEAN_PATH) JOBS=2 sh bound1569/reproduce.sh /tmp/bound1569
```

The script builds the search tool, regenerates the case tree (about 140 MB of Lean source, which is why it is not stored
here), checks 118 pieces and the theorems with the kernel, then checks `audit/`, which restates the claim using Mathlib
only and prints the axioms. A successful run ends with `DONE`, and the axioms listed are `propext`, `Classical.choice`
and `Quot.sound`. Expect a little over an hour on four cores with `JOBS=2` (our test run took 68 minutes), and allow about 9 GB of memory (up to about 4.5 GB per
process). The search gives up after 1400 seconds (it prints `SURVIVOR time`), which can happen on a slow machine.

The case tree depends on floating-point results, so on a different machine it may come out differently, or the search may
fail to close. Whatever it produces, the kernel checks it.

## What has been checked, and what has not

- Checked: the Lean kernel, with no `sorry` and no `native_decide`.
- A separate AI session audited it: restated the theorem over Mathlib only, showed the hypotheses are satisfiable,
  rebuilt from an empty directory, replayed with `leanchecker`, and checked it with a second kernel (nanoda) in two parts. Comments
  and the rebuild script were edited afterwards; the Lean code with comments removed is the audited code.
- **Not checked:** no human referee has read it, and whether it is new has not been checked thoroughly.
- There is no written paper proof of the step beyond Lemmas 1–4; it is the certificate tree.
