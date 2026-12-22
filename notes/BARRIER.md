# A limit on request strategies

**Status.** Hand proofs checked by separate AI sessions, not by any human referee, not Lean-checked; novelty not
checked; not a solution of #644. The certificate used below is checked exactly by
[`compute/barrier/check_cert.py`](../compute/barrier/check_cert.py). The proofs also use the classification of
[`reports/PAPER.tex`](../reports/PAPER.tex), Theorem 3.1, which is computer-assisted.

## 1. Setting

Call seven sets with no transversal of size at most 2 a *bad seven* (repetition allowed).

Fix a ground set V with |V| = n, and integers k and T. A **request strategy of depth N** chooses, for i = 1, ..., N, a
set S_i of at most T points of V. The choice may depend on the earlier replies. A replier then returns a k-element set
E_i inside V ∖ S_i. The strategy wins a play if some seven of E_1, ..., E_N form a bad seven.

This is the shape of many upper-bound proofs. Suppose H is a k-uniform (7,2)-family on V with τ(H) > T. Then every set
of at most T points is missed by some member, so H can play the replier. A strategy that wins against every replier
therefore shows that every k-uniform (7,2)-family on V has τ ≤ T.

**Parameters throughout:** 1000 divides k, n = 1.825k and T = 0.752k = (3/4 + 0.002)k. Put r = n − k − T = 0.073k,
w = r/(k + r) = 73/1073 and μ = 2.379·10⁻⁴.

## 2. Statements

**Rule P** (deterministic). Given the request S_i, first add points to S_i in a fixed order until it has exactly T
points, giving S′. The *atoms* are the classes of points of V with the same membership in E_1, ..., E_{i−1}. Choose
D inside V ∖ S′ with |D| = r, such that |D ∩ A| is w·|A ∖ S′| rounded down or up for every atom A, with fixed
tie-breaking. (The numbers w·|A ∖ S′| add up to r, so this is possible.) Reply E_i = V ∖ (S′ ∪ D), which has k points.

**Theorem P.** If 7·2^(N−1) < μk, then no request strategy of depth N wins against rule P.

So for every fixed N, and all large k, rule P beats every strategy of depth N.

**Theorem P+.** Reply to each S_i with a uniformly random k-element subset E_i of V ∖ S_i. For every request strategy
of depth N ≤ exp(8·10⁻¹¹·k), the probability that E_1, ..., E_N contain a bad seven is at most
(1/24)·exp(−1.7·10⁻¹¹·k).

Consequently no request strategy of depth at most exp(8·10⁻¹¹·k) wins against every replier. The game is finite, so
the replier has a strategy that survives all of them. (A randomised request strategy is covered by conditioning on its
random choices.) Theorem P+ is asymptotic: exp(8·10⁻¹¹·k) is less than 7 when k is below about 2.4·10¹⁰.

## 3. Proofs

### 3.1 Reduction to thirty patterns

Suppose B_1, ..., B_7 are replies forming a bad seven. Each has k points and their union has at most
n = 1.825k < 11k/6 points. By PAPER Theorem 3.1 they are of Fano type: there is a Fano plane L on the index set
{1, ..., 7} such that, for every point x, the set of indices i with x ∉ B_i contains a line of L.

The seven sets are distinct. Suppose B_i = B_j with i ≠ j, and let m be the third index on the line of L through i
and j. The lines of L that avoid both i and j are the other two lines through m. So every point of B_i is absent
from B_m, that is, B_i ∩ B_m = ∅. This is impossible, since two k-sets in fewer than 2k points meet.

So a bad seven comes from seven different requests j_1 < ... < j_7. Number its members in that order. Then L is one
of the 30 Fano planes on {1, ..., 7}. For a fixed L call a point *exceptional* if the set of indices of the members
missing it contains no line of L. To exclude a bad seven it is enough to show that, for every choice of
j_1 < ... < j_7 and of L, the seven replies leave at least one exceptional point.

### 3.2 The certificate

Fix L. The file [`compute/barrier/cert.json`](../compute/barrier/cert.json) gives rationals π_0, ..., π_6 ≥ 0. For
P inside {1, ..., 7} let F_7(P) = 1 if P contains no line of L and 0 otherwise. For t = 6, ..., 0 and P inside
{1, ..., t}, writing P⁺ for P ∪ {t+1}, define

  F_t(P) = min( F_{t+1}(P⁺) + π_t,  w·F_{t+1}(P⁺) + (1 − w)·F_{t+1}(P) ).

The checker verifies the following in exact arithmetic, for all 30 planes:

- (a) 0 ≤ F_{t+1}(P) − F_{t+1}(P⁺) ≤ 1 for all t and P;
- (b) n·F_0(∅) − T·(π_0 + ... + π_6) ≥ μk.

Here n, T and μk scale with k, while F_t and π_t do not depend on k.

Reveal the replies E_{j_1}, ..., E_{j_7} one at a time. After t of them, let P_x be the set of indices among 1, ..., t
whose reply misses x, and let Φ_t be the sum of F_t(P_x) over all points x. Then Φ_0 = n·F_0(∅), and Φ_7 is the number
of exceptional points. By the definition of F_t we have F_{t+1}(P⁺) ≥ F_t(P) − π_t for a requested point, and
w·F_{t+1}(P⁺) + (1 − w)·F_{t+1}(P) ≥ F_t(P).

### 3.3 Proof of Theorem P

Consider the step that reveals E_{j_{t+1}}. All points of an atom A have the same P_x = P. Let s = |A ∩ S′|,
u = |A ∖ S′| and |D ∩ A| = wu + δ, where |δ| < 1. The new contribution of A is

  s·F_{t+1}(P⁺) + u·(w·F_{t+1}(P⁺) + (1 − w)·F_{t+1}(P)) − δ·(F_{t+1}(P) − F_{t+1}(P⁺)),

which by (a) and the two inequalities of 3.2 is at least (s + u)·F_t(P) − π_t·s − max(δ, 0). The requests made between
the chosen ones only split atoms and do not change any P_x. There are at most 2^(N−1) atoms, and the values of s add
up to at most T. So Φ_{t+1} ≥ Φ_t − π_t·T − 2^(N−1). After seven steps, (b) gives Φ_7 ≥ μk − 7·2^(N−1) > 0. So there
is an exceptional point. By 3.1 there is no bad seven. ∎

### 3.4 Proof of Theorem P+

Fix j_1 < ... < j_7 and L, and condition on everything before request j_{t+1}. The set S = S_{j_{t+1}} is then
determined. Add points to S uniformly at random until it has T points, giving S′, and draw E uniformly among the
k-subsets of V ∖ S′. By symmetry E is a uniformly random k-subset of V ∖ S, so this realises the reply.

Given S′,

  Φ_{t+1} = Σ_x F_{t+1}(P_x⁺) + Σ_{x ∈ E} g_x,  where g_x = F_{t+1}(P_x) − F_{t+1}(P_x⁺) lies in [0, 1] by (a).

A point of S′ is missed, and any other point lies in E with probability 1 − w. So the two inequalities of 3.2 give
E[Φ_{t+1}] ≥ Φ_t − π_t·T. The only random part is a sum of values in [0, 1] over a sample of size k drawn without
replacement. Hoeffding's inequality therefore gives that Φ_{t+1} falls more than ηk below its mean with probability at
most exp(−2η²k).

Take η = μ/14. By (b), outside an event of probability at most 7·exp(−2η²k) we have Φ_7 ≥ (μ − 7η)k = μk/2 > 0, so
there is an exceptional point. There are at most 30·N^7/7! choices of L and of j_1 < ... < j_7. By 3.1 the probability
of a bad seven is at most

  30·(N^7/5040)·7·exp(−2η²k) = (N^7/24)·exp(−2η²k).

Now N^7 ≤ exp(5.6·10⁻¹⁰·k) and 2η² > 5.775·10⁻¹⁰. ∎

## 4. What this rules out

At n = 1.825k, no argument of the following form shows τ ≤ 0.752k for large k divisible by 1000: assume τ > T, take at
most exp(8·10⁻¹¹·k) members one at a time, and end with a bad seven among them. Here each member is an arbitrary one
avoiding a set of at most T points, the set is chosen from the earlier members alone, and nothing else about H is used.
The same holds for every smaller T. In particular such an argument cannot by itself
prove τ ≤ (3/4 + o(1))k for all k-uniform (7,2)-families. This includes every strategy with a bounded or polynomial
number of requests.

The following are informal readings of the theorem, not separately stated theorems.

- **Extremal choices against named members.** Suppose an argument picks members that are extremal in some quantity,
  and uses extremality only against other members that it names, and otherwise gets members only through requests as
  above. Replace "extremal in H" by "extremal among the replies
  so far". Whenever a later reply violates it, restart with the better choice. This is a request strategy, of depth at
  most (number of values of the quantity) × (requests per attempt). So it is covered if that product is at most
  exp(8·10⁻¹¹·k), for example when the quantity depends only on the sizes of the atoms of boundedly many members and
  named sets.
- **Round-by-round exclusion.** Arguments in which each round excludes a further configuration of boundedly many
  members, described by its atom sizes, and proves each exclusion by such requests, are covered for the same reason:
  there are only polynomially many such descriptions.

## 5. What this does not rule out

- Counting over the whole family: supersaturation, the fractional transversal number, degrees, intersection theorems of
  Frankl–Wilson type, set-pair bounds. Request steps may still supply input to such a theorem.
- Algebraic arguments.
- Facts about all of H that no request yields: a minimal counterexample in k or in the number of members, induction
  through derived families, compression, or extremality used against members that are not named.
- What a reduction to a τ-critical or otherwise special family would hand to the strategy, such as a private transversal
  for each member. The two theorems give the strategy only the replies, so they do not address this.
- Extremal choices whose quantity takes more than exp(8·10⁻¹¹·k) values, for example an order that depends on the
  labels of the points.
- Strategies with more than exp(8·10⁻¹¹·k) requests.
- Request sizes above 0.752k. For comparison, the strategy of [`NESTED_DUMP.md`](NESTED_DUMP.md) uses ten requests and
  at this n gives τ ≤ about 0.768k, which does not conflict with the theorem.
- Anything about ground sets of other sizes. The theorems are stated at n = 1.825k only.

Nothing here constructs a counterexample. The replies of a play that contains no bad seven do form a (7,2)-family, but
that family only has to avoid the sets that were actually requested. The theorems say nothing about whether a
(7,2)-family with τ > T exists, that is, about whether every family with τ > T has a bad seven. They say that a short
request strategy cannot be sure of finding one.

## 6. Checking the certificate

```
cd compute/barrier
python3 -I check_cert.py
# expect: line sets covered: 30
#         smallest bound on exceptional points / k: 0.0002379... >= 0.0002379
#         2 eta^2 = 5.775...e-10 > 7c = 5.6e-10
#         OK
```

The checker uses only the standard library. It does not check Theorem 3.1 of the paper draft; that has its own script,
described in the main [`README.md`](../README.md).
