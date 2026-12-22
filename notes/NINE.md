# Nine members force 3k/4

**Earlier and stronger claim elsewhere:** [Plasma AI's wiki](https://github.com/plasma-ai/erdos/blob/main/wiki/problems/set_systems/E0644/claims/2026_10_19_plasma_ai.md)
states τ ≤ ⌈3k/4⌉ + 1 for 9 members (dated 19 October 2026; not checked here). The version below is weaker, and Lean-checked.

**Status: LEAN.** This does not solve problem 644, which is the same statement with seven members. Novelty is unchecked:
Kostochka, Combinatorica 22 (2002) 275–285, on property (p,2) for large p, was not available.

## Statement
Let H be a k-uniform family (finite or infinite) such that any 9 members, repetition allowed, have a transversal of size
at most 2. Then τ(H) ≤ ⌊3k/4⌋ + 18. With 11 members in place of 9, τ(H) ≤ ⌊3k/4⌋ + 2.

```lean
theorem Nine.nine   (hu : IsUniform H k) (hp : HasProp H 9 2)  : Coverable H (3 * k / 4 + 18)
theorem Nine.eleven (hu : IsUniform H k) (hp : HasProp H 11 2) : Coverable H (3 * k / 4 + 2)
```
`Nine/Corollaries.lean` has versions for finite families, with "at most 9 members" and "exactly 9 members".

## Why it is interesting here
Let p₀ be the least p for which property (p,2) forces τ ≤ (3/4 + o(1))k. Problem 644 asks whether p₀ = 7. Since f(k,6) = k,
p₀ ≥ 7. This result gives p₀ ≤ 9.

## Proof idea
Suppose every set of T = 3k/4 + O(1) points is avoided by some member.

*Eleven members.* Take a member A = H₁ ⊔ H₂ (halves), B₁ avoiding H₁ and B₂ avoiding H₂. A pair of points that meets A, B₁ and
B₂ lies in H₁ × B₁ or H₂ × B₂. Each of these is covered by four blocks made of a quarter of A and half of B_i, of size about 3k/4.
Eight members avoiding the eight blocks finish: 3 + 8 = 11.

*Nine members.* Work in units of k. B₁ avoids half of A; put b = |A∩B₁|. B₂ avoids A∩B₁, a part of A∖B₁ of size x₁ and a part of
B₁∖A of size 3/4 − b − x₁, with x₁ = 3/8 if b < 1/8 and 1/4 otherwise. Every pair that meets A, B₁ and B₂ has to lie in one of
six blocks of size about 3/4. Whether six such blocks exist depends only on b, y₁ = |A∩B₂| and y₃ = |(B₁∩B₂)∖A|.
For a fixed pattern of blocks the triples (b, y₁, y₃) that work form a convex set. So a triangulation of the region of
possible replies, with one pattern per simplex checked at its four vertices, proves the claim for all replies. There are
379 simplices. Rounding to whole points costs the additive constant.

Checking only a grid of points would not be enough: with x₁ = 1/4 throughout, all points of the 1/8-grid pass, but a solver
finds no solution at (1/16, 11/16, 1/16).

## Files
- `Nine/`: the Lean proof. The certificate data are not trusted; the kernel checks them with `decide`.
- `compute/nine/`: the certificate, the search (`cert9.py`), two separate exact checkers in plain Python (`check9.py`,
  `check9_independent.py`), and `gen.py`, which writes the Lean data files.

```
lake build Nine
lake env lean Nine/Audit.lean
cd compute/nine && python3 check9.py cert9_slab*.json && python3 check9_independent.py cert9_slab*.json
```

## Review
A fresh AI session rebuilt the Lean files, restated both theorems without the project's definitions and derived them from
these, checked that the hypotheses are neither vacuous nor automatic, and ran external type checkers on the export. No human
referee has checked it. The constant 18 is not optimised.
