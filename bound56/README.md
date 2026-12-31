# Lean proof of L. López Sanz's bound τ ≤ ⌈5k/6⌉ + 1

**The theorem is not ours.** It and its proof are due to L. López Sanz (project direction) and OpenAI Codex
(mathematics and software): "A 5/6 bound for uniform families with property (7,2)", 28 December 2026,
<https://github.com/llopez-s/erdos-644-adaptive>, folder `sixth`. What is added here is a Lean formalisation of it.
It is an upper bound toward Erdős problem #644 and **does not solve it** (the conjecture is 3k/4).

**The statement** (`Six.bound_5_6` in `Six/Final.lean`): if H is a family of k-element sets in which every 7 members,
**repetition allowed**, are met by 2 points, then τ(H) ≤ ⌈5k/6⌉ + 1. This holds for every k, with no large error term.
`Audit.lean` restates it without any definition of the development.

## Credit

- L. López Sanz and OpenAI Codex: the theorem and the proof followed here (their work in turn cites F. Moreno Ruiz,
  J. Lopez, K. Crick and Osorio Oviedo).
- F. Moreno Ruiz, <https://github.com/f3rnandomoreno/erdos-644-transversal-bounds>: Lemmas 1–4, adapted from our
  port of them (`Six/Blocks`, `Anchors`, `Lemma3`, `Lemma4*`).

## Where the Lean differs from the paper

Their lemma (J) ("One further query"), cut choices 1 and 2 and their certificate are not used: the numerical
contradiction comes from a separate search whose leaves Lean re-proves. Whether the Lean otherwise follows the paper
step by step has not been checked; the theorem does not depend on that.

## Check it yourself

Needs Lean 4.37.0-rc1 with Mathlib (the versions pinned by this repository). From the repository root:

```bash
lake exe cache get
MATHLIB_PATH=$(lake env printenv LEAN_PATH) sh bound56/reproduce.sh /tmp/bound56
```

The printed axioms should be `propext`, `Classical.choice` and `Quot.sound`. It takes a few minutes.

## What has been checked, and what has not

- Checked: the Lean kernel, with no `sorry` and no `native_decide`.
- A separate AI session (same model family) audited it: statement, restatement, satisfiable hypotheses, clean rebuild
  and `leanchecker` (without `--fresh`). `IndependentAudit.lean` is its test file.
- A second, independent kernel (nanoda 0.4.31) also accepts the theorem and `audit`, with only the three axioms allowed
  (31 December; Mathlib taken as prebuilt).
- **Not checked:** no human referee.
- We know of no other Lean proof of the full statement (the authors' Lean file covers the final numerical system), but
  have not searched thoroughly.
