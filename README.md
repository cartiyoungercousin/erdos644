# Erdős problem #644: partial results, not a solution

This repository is my attempt at Erdős problem #644, a question about small transversals in uniform hypergraphs. The problem is still open. I proved some bounds that hold when the ground set is small, ruled out several kinds of counterexample, and wrote down where every approach I tried got stuck. Nothing here settles it. The best upper bound here for seven members, in [`bound1567/`](bound1567/), is about 0.838k. **It is not the lowest:** L. López Sanz and OpenAI Codex proved ⌈5k/6⌉ + 1, and [`bound56/`](bound56/) holds a Lean formalisation of their theorem.

I did this work with AI agents. Claude agents did most of the exploration, wrote most of the proofs and code, and checked each other's proofs in separate sessions. A few folder names, such as `compute/fableA/` and `compute/fableC/`, refer to those agent sessions. When this README says a proof was "checked", it means a fresh AI session went through it line by line and ran its own code. No human referee has checked any of it. The Lean lemmas are the exception: the Lean kernel checks those.

## The problem

Source: <https://www.erdosproblems.com/644>.

Let H be a family of k-element sets. A transversal of H is a set of points that meets every member, and τ(H) is the size of the smallest one. Say H has property (r,2) if every r members of H can be met by two points. Define f(k,r) as the largest τ(H) over all k-uniform families with property (r,2). In words: if every r of the sets can be pierced by a pair, how many points can it take to pierce all of them?

For r = 3, 4, 5, 6 the answer is known exactly: f(k,r) is 2k, ⌊3k/2⌋, ⌊5k/4⌋ and k (Erdős, Fon-Der-Flaass, Kostochka, Tuza, 1992). For r = 7, Fon-Der-Flaass, Kostochka and Woodall (Discrete Math. 207, 1999) proved

  3m + 1 ≤ f(4m, 7) for m ≥ 10, and f(k, 7) ≤ ⌈7k/8⌉.

So f(k,7)/k lies between about 0.75 and 0.875. Erdős asked whether f(k,7) = (3/4 + o(1))k. Call seven members with no 2-point transversal a bad seven. A yes needs a proof that τ ≥ (3/4 + ε)k forces a bad seven. A no needs a sequence of (7,2) families with τ ≥ (3/4 + ε)k.

## What I proved

**A bound for all families, checked by Lean:** every k-uniform (7,2) family has τ ≤ ⌈3001k/3500⌉ + 3 (about 0.8574k), which is below ⌈7k/8⌉ once k ≥ 225. No priority or record is claimed. Proof and limits: [`notes/BOUND8575.md`](notes/BOUND8575.md); the earlier, weaker version is [`notes/BOUND865.md`](notes/BOUND865.md).

**Special cases, details withheld for now (31 December 2026):** I also have Lean-checked proofs that the conjectured 3k/4 bound holds, up to lower-order terms, for two restricted classes of families. They do not give any new bound for general families, and whether they are new has not been checked. SHA-256 fingerprint of the private proof files, so that they can be checked against this date if released: `8bc1496c9e5ec3137ff2549871044d8a0af8d172bd829be201521b8f743be8c5`.

**Families on at most 2k points, details withheld (31 December 2026):** every k-uniform (7,2) family on at most 2k points has τ ≤ 4k/5 + o(k), that is, about 0.80k (result 1 below gives about 0.82k at 2k points). This is checked by Lean and passed a separate automated audit, including a second proof kernel; no person has refereed it. The statement is asymptotic: no explicit k is given. By a hand proof with one automated referee, not in Lean, the bound (n+2k)/5 + o(k) continues to families on n points for n up to 13k/6, and stays below 5k/6 for every fixed ratio n/k below 13/6. It does not change the general bound for all families and is not a solution. No priority is claimed, and novelty has not been checked thoroughly.

**Further progress, details withheld (1 January 2027):** for families on at most 2k points I have a partial step slightly below 4k/5, with no explicit amount. A separate automated referee checked the hand proof; no person has. It is not Lean-checked, it covers only some of the cases needed, and so it gives no new bound yet. The problem is still open.

**The lowest bound in this repository, checked by Lean:** τ ≤ ⌈156700k/187000⌉ + 2·10¹² for every k (about 0.83797k), using requests due to L. Lopez Sanz and OpenAI Codex on top of the method below. Statement, credit and limits: [`bound1567/`](bound1567/).

**A slightly weaker bound, checked by Lean:** τ ≤ ⌈156900k/187000⌉ + 1000002 for k ≥ 10¹² (about 0.83904k), and ⌈156900k/187000⌉ + 2·10¹² for every k. It builds on F. Moreno Ruiz's bound ⌈157k/187⌉ + 1, and the method is that author's: Lemmas 1–4 of that proof, and its requests and covering patterns (with others found by computer) as moves of a computer search. No human referee; whether it is new has not been checked thoroughly. Proof, credit and how to rebuild it: [`bound1569/`](bound1569/). An earlier, weaker version (156.977) is in [`notes/BOUND156977.md`](notes/BOUND156977.md).

The main results are bounds on τ in terms of n, the number of points the family lives on. They do not bound f(k,7) on their own, because adding a fresh private point to every member keeps property (7,2) and τ while making n as large as you like. They do say that a counterexample must use many points. Write s = n − 7k/4.

1. For every k-uniform (7,2)-family on n ≤ 2k points, τ ≤ (3n + 3k + 21)/11. Measured from 3k/4, the excess grows like (3/11)s. The best slope I had before this, from a lemma checked in Lean, was 1/3. The proof is Theorem 9.5 of the paper draft [`reports/PAPER.tex`](reports/PAPER.tex), with the check in [`notes/verify/PEN_P1.md`](notes/verify/PEN_P1.md) and code in [`compute/verify_pen/`](compute/verify_pen/).
2. Close to n = 7k/4 the slope drops to 1/5 + o(1). This holds for n ≤ 1.794k and uses the Frankl–Wilson intersection theorem to find three members with small symmetric difference. It follows that a counterexample with τ = (3/4 + ε)k and small ε needs n ≥ (7/4 + 5ε − o(1))k. See PAPER Theorem 9.6 and [`notes/verify/PEN_FW.md`](notes/verify/PEN_FW.md).
3. If seven sets of size at least k have a union of fewer than 11k/6 points and no 2-point transversal, they are arranged like the lines of the Fano plane. The proof is computer-assisted. It enumerates all 1,422,564 maximal intersecting families on 7 elements (716 classes up to symmetry) and solves one linear program per class, with exact rational certificates. PAPER Theorem 3.1.
4. f(6,7) = 5 and f(7,7) = 6, by exhaustive strategy trees replayed by a separate checker (PAPER Theorem 8.1). I also have an explicit 8-uniform family on 15 points showing f(8,7) = 7, but that computation has not been re-checked.
5. Several structured families cannot be counterexamples. These are families with small fractional cover number ("rich" families), families that contain nearly all k-subsets of a large block, and coset families of a binary linear code with few classes. PAPER Sections 5 to 7.
6. About 20 lemmas are formalised in Lean 4 with Mathlib, in [`Lean644/`](Lean644/). They include the reductions, the Fano criterion and a one-anchor bound τ ≤ ⌈(n−k)/3⌉ + 2⌈k/4⌉.

[`reports/FINAL_SUMMARY.md`](reports/FINAL_SUMMARY.md) lists every result with its exact statement, proof location and how it was checked. It also lists the results that only have an unchecked proof. [`notes/LEDGER.md`](notes/LEDGER.md) is the authoritative record of each claim's status.

### A relaxed version: nine members instead of seven

This is not a bound on f(k,7). If any 9 members of a k-uniform family (repetition allowed) have a transversal of size at most 2, then

  τ ≤ ⌊3k/4⌋ + 18.

So the constant 3/4 in Erdős's question is forced if "seven" is replaced by "nine". The question itself is the same statement with seven, and that is still open. The proof is in Lean, with standard axioms only and no `native_decide`: theorem `Nine.nine` in [`Nine/Main.lean`](Nine/Main.lean). It picks three members adaptively and then covers the remaining pairs of points by six blocks. The covering uses a certificate with 379 cases that the Lean kernel checks. A version with 11 members has a short hand proof (`Nine.eleven`, constant 2). See [`notes/NINE.md`](notes/NINE.md).

I have not been able to check whether this is new. I could not get Kostochka's paper on property (p,2) (Combinatorica 22 (2002) 275–285), which studies f(k,p) for large p.

## Two further notes

- [`notes/BARRIER.md`](notes/BARRIER.md): a limit on one kind of proof. At n = 1.825k, a strategy that only asks, one at a time, for members avoiding chosen sets of at most 0.752k points cannot be sure of finding a bad seven within exp(8·10⁻¹¹k) requests (1000 divides k, k large). This says nothing about whether a (7,2) family with τ > 0.752k exists. It relies on the computer-assisted classification in result 3; its own certificate is checked by [`compute/barrier/`](compute/barrier/).
- [`notes/NESTED_DUMP.md`](notes/NESTED_DUMP.md): with e = τ − 3k/4 and s = n − 7k/4, every k-uniform (7,2) family on n points has e ≤ s/4 + 33/16 if n ≤ (39k−2)/20, and e ≤ 5s/21 + 44/21 if n ≤ (84k+8)/45.

Status of both: hand proofs checked by separate AI sessions, not by any human referee, not Lean-checked; novelty not checked; not a solution of #644.

## What is open

The hard case is families on fewer than 11k/6 points with τ ≥ (3/4 + ε)k. By result 3, any bad seven there is of Fano type, so the question becomes whether such a family must contain a Fano-shaped seven. Above 2k other shapes of bad seven appear, and since padding makes large n equivalent to the whole problem, that case is open too.

I also found a barrier. Most of my arguments look only at triples of members with no common point. I built random families (unions of cosets of a random linear code) in which every such triple has large symmetric difference, yet which still contain bad sevens. This suggests that triple-based arguments cannot push the slope below about 0.18, and that reaching slope 0 needs a supersaturation argument about seven members at once. This is a heuristic based on exact binomial estimates, not a theorem.

An earlier phase of this work did not get below 7k/8; the bound above came after it. In that phase two attempts came closest. A one-round covering game would give τ ≤ 43k/50 if its cover were complete, but it leaves three small pockets uncovered, so it proves nothing. A deeper game stops at exactly 6/7, and a mixed-integer search that might have reached 0.855 did not finish before I stopped the project. A separate unrefereed manuscript by other authors claims f(k,7) ≤ ⌈6k/7⌉. I formalised its Lemmas 4.1 to 4.8 in Lean, and an AI pass found no gap in the rest. That is not my result, and it has not been refereed. The manuscript is not distributed here.

An earlier line of work analysed families confined to the union of three members with no common point. It closed several regions of that setting, but transferring those results to general families needs a "far replies" lemma that I could not prove. [`notes/FRONTIER.md`](notes/FRONTIER.md) describes the gap.

## Approaches that did not work

The standard tools from extremal set theory fail for specific reasons. Junta and spread lemmas need k much smaller than n, but these families are less than 2.28-spread. A fractional relaxation followed by rounding fails because the rounding step is the original problem in disguise. Hypergraph containers fail because the codegree condition does not hold. Flag algebras fail because "no bad seven" does not pass to the limit object. Entropy arguments fail because every minimal certificate is a cyclic constraint on three or more members, and entropy inequalities only give bounds along acyclic orders.

Algebraic methods (slice rank, Chevalley–Warning, MacWilliams identities) cannot see the k-uniform covering structure. I also tried to reduce the general case to families on at most 2k points. Passing to τ-critical subfamilies cannot work, because padding gives counterexamples (if any exist) in which no subfamily on 2k points has large τ. Merging points and random restriction also failed. One route, deleting points while keeping property (7,2), is still open ([`notes/PROGRAMME5_COMPRESS.md`](notes/PROGRAMME5_COMPRESS.md)). A hand proof in the repo (Theorem O) shows that, for families on at least 23k/8 points, no bounded combination of my one-configuration covering lemmas can beat 7/8. The candidate counterexamples built around the 6/7 configuration all die to a specific six-member configuration (the "2×2 grid six").

[`reports/FAILED_ROUTES.pdf`](reports/FAILED_ROUTES.pdf) and section 5 of the final summary give each failed route with the reason and the note where it was worked out.

## Computational evidence

The computations are consistent with a yes answer but do not prove it. No known (7,2) family has τ − 3k/4 > 5/4, and every value I could compute fits the guess f(k,7) = ⌊(3k+5)/4⌋ for k ≥ 9.

For k = 8 to 20 I searched families whose membership depends only on how a set meets the two parts of a fixed partition of the ground set. There were 1,904 instances, and none had property (7,2) with τ above ⌊(3k+5)/4⌋. Every UNSAT result has a certificate that a separate checker re-verifies. The checker imports nothing from the search and ends with a plain exhaustive hitting-set search. This covers only that restricted class of families. The matching lower bounds come from a solver and have no independent certificate.

The other exact computations are the 716 linear programs behind the Fano classification and the strategy trees for f(6,7) and f(7,7), with 88 and 207 decision nodes. A mixed-integer model of the 6/7 configuration reproduced the 6/7 cap on two grids, and SCIP re-proved every refutation.

## Status labels

Apart from `notes/BARRIER.md` and `notes/NESTED_DUMP.md`, which state their status at the top, every claim in the notes carries one of four labels. LEAN means checked by the Lean kernel with standard axioms and no `sorry`. VERIFIED means a proof that passed a separate AI referee pass, in a fresh session with its own code, as recorded in [`notes/verify/`](notes/verify/). EXACT means an exhaustive or exact computation, with certificates re-checked by separate code where stated. HAND means a proof written during the project that has had no such pass.

## Layout

| Path | Contents |
|---|---|
| `reports/` | The final summary, the paper draft (`PAPER.pdf`), the catalogue of failed routes, and briefs written for outside readers |
| `notes/` | Working notes for each research round, the claim ledger, and the AI referee reports in `notes/verify/` |
| `Lean644/` | Lean 4 formalisation. `Statements.lean` holds the frozen headline statements |
| `bound1569/` | Lean proof of the 156.9k/187 bound, with the script that rebuilds it |
| `Nine/` | Lean proof of the nine-member version, separate from `Lean644/` |
| `compute/` | Search, SAT, LP and MILP scripts with their logs and certificates (see `compute/README.md`) |
| `docs/` | Results index, glossary and verification guide |
| `scripts/` | The Lean trust check |

## Rerunning the main checks

Lean (needs elan; the first build downloads Mathlib):

```
lake exe cache get
lake build
bash scripts/check_trust.sh
```

`check_trust.sh` confirms that `Lean644/Statements.lean` matches its frozen hash and that no `sorry`, `admit`, extra axiom or `native_decide` appears in the sources.

The Python checks need Python 3 with `numpy`, `scipy`, `python-sat`, `pulp` and `highspy`. These three run quickly. The first redoes the Fano classification LPs, about 5 seconds; it writes its output file next to its input, so give it a copy. The second re-checks the profile-family certificates for one (k, T) case; passing all 134 files in `certs/` checks all 1,904 instances and takes much longer. The third re-checks the SAT witness that shows that the size conditions in the key lemma behind result 1 cannot be dropped.

```
cp compute/programme2/verify/out/maxint7_classes.jsonl /tmp/classes.jsonl
python compute/programme2/verify/maxint7_lp.py /tmp/classes.jsonl
# expect: classes 716 ... Fano LP values ['7/4'] ... NON-Fano classes with LP < 11/6: 0

python compute/programme4/cells/check_cert.py compute/programme4/cells/certs/fano_k10_T8_q1.jsonl
# expect: checked 7 instances, 0 failures

head -n 2 compute/verify_pen/logs/pen_sat_12_6_3_5.log > /tmp/witness.log
python compute/verify_pen/verify_witness.py /tmp/witness.log 12 6 3
# expect: |H|=20 (k+r)-covering=True pencil weights present=[6]
```

Each report in `notes/verify/` names the scripts behind it. [`docs/HOW_TO_VERIFY.md`](docs/HOW_TO_VERIFY.md) has more detail.
