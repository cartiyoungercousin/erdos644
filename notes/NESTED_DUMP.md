# Two upper bounds from a nested dump

**Status.** Hand proofs checked by separate AI sessions, not by any human referee, not Lean-checked; novelty not
checked; not a solution of #644.

## Statement

A family has property (7,2) if every subfamily of at most seven members has a transversal of at most two points.

**Theorem.** Let k ≥ 1 and let H be a k-uniform (7,2)-family on n points. Put τ = τ(H), e = τ − 3k/4 and
s = n − 7k/4.

1. If n ≤ (39k − 2)/20, then τ ≤ ⌈(4n + 5k + 18)/16⌉, and so e ≤ s/4 + 33/16.
2. If n ≤ (84k + 8)/45 (this includes all n < 11k/6), then τ ≤ ⌈(5n + 7k + 24)/21⌉, and so e ≤ 5s/21 + 44/21.

These bounds depend on n. They do not bound f(k,7) on their own, because adding private points to members raises n.

Compared with the other bounds in this repository ([`reports/PAPER.tex`](../reports/PAPER.tex)): the bounds above are
stronger than Theorem 9.5 (slope 3/11) once s > 7, within their ranges. When s is at least a fixed positive fraction
of k, n ≤ 1.794k and k is large, Theorem 9.6 (e ≤ s/5 + o(k)) is stronger. For n above about 1.95k the theorem here
says nothing.

The proof below is complete in this file: it needs nothing beyond the three tools of Section 1.

## 1. Three tools

Let Π be the Fano plane and let V be the ground set, |V| = n. A *pencil* is a triple of members (repeats allowed) with
empty common intersection. Its *weight* is the size of the symmetric difference x₁ △ x₂ △ x₃.

**Tool 1 (colouring).** Colour V by the points of Π. For a line λ of Π let L_λ be the set of points whose colour lies
on λ. Suppose that for each of the seven lines there is a member B_λ disjoint from L_λ. Then the seven members B_λ
have no transversal of size at most 2.

*Proof.* Given points x, y with colours p, q, take a line λ through p and q (any line through p if p = q). Then
x, y ∈ L_λ, so B_λ misses both. ∎

**Tool 2 (a light pencil suffices).** Let H have members of size at most k, let T < τ(H), and suppose H has a pencil
(x₁, x₂, x₃) of weight w ≤ 4T − 3k − 6. Then H is not (7,2).

*Proof.* Write the points of Π as a point o and three pairs Q₁, Q₂, Q₃, so that the lines through o are
λ_i = {o} ∪ Q_i. Each of the other four lines avoids o and contains exactly one point of each Q_i. Let E_i be the set
of points lying only in x_i, let D_ij be the set of points in x_i and x_j, and let Z = V ∖ (x₁ ∪ x₂ ∪ x₃). Give Z the
colour o. Give D_ij colours from Q_h, where h is the third index, and give E_i colours from Q_{i+1} (indices mod 3).
For each h, split the set of all points receiving colours from Q_h as evenly as possible between its two colours.

The set x₁ = E₁ ∪ D₁₂ ∪ D₁₃ is coloured within Q₂ ∪ Q₃, so it is disjoint from L_{λ₁}. Similarly x₂ is disjoint
from L_{λ₂} and x₃ from L_{λ₃}.

Each of the other four lines picks one colour from each Q_h. So |L_λ| ≤ (|x₁ ∪ x₂ ∪ x₃| + 3)/2. Since no point is in
all three sets, w = |E₁| + |E₂| + |E₃| and |x₁ ∪ x₂ ∪ x₃| = (|x₁| + |x₂| + |x₃| + w)/2 ≤ (3k + w)/2. Hence
|L_λ| ≤ (3k + w + 6)/4 ≤ T < τ. So L_λ is not a transversal, and some member is disjoint from it. Together with
x₁, x₂, x₃ this gives seven members to which Tool 1 applies. ∎

**Tool 3 (pair bound).** Let H be k-uniform, let r ≥ 0 be such that every (k+r)-subset of V contains a member, and put
T = n − k − r. If x₁, x₂ ∈ H have j = |x₁ ∩ x₂| ≤ T, then there is x₃ ∈ H such that (x₁, x₂, x₃) is a pencil of
weight at most r + |k − r − 2j|.

*Proof.* Let d = |x₁ △ x₂| = 2k − 2j. If d ≤ k + r, let A consist of x₁ △ x₂ and k + r − d points outside x₁ ∪ x₂.
There are n − 2k + j ≥ k + r − d such points, because j ≤ T. A member x₃ inside A misses x₁ ∩ x₂ and has at least
d − r points in x₁ △ x₂, so the weight is at most d + k − 2(d − r) = k + 2r − d. If d > k + r, take x₃ inside a
(k+r)-subset of x₁ △ x₂; the weight is d − k. In both cases the weight is at most r + |d − k − r|, and
d − k − r = k − r − 2j. ∎

## 2. The lemma on nested sets

**Lemma.** Let |U| = k + r and let y be a k-subset of U. Let x₁, ..., x_m be sets with
U ∩ x₁ ⊇ ... ⊇ U ∩ x_m. Let lo and hi = lo + g be integers such that

- |U ∩ x₁| ≥ lo + r,
- |U ∩ x_m| ≤ hi,
- |U ∩ (x_i ∖ x_{i+1})| ≤ g for every i < m.

Then lo ≤ |y ∩ x_i| ≤ hi for some i.

*Proof.* Let j_i = |y ∩ x_i|. These numbers do not increase with i. Since y omits only r points of U, j₁ ≥ lo. Also
j_m ≤ hi, and j_i − j_{i+1} ≤ g. Take the first i with j_i ≤ hi. If i = 1 then j_i ≥ lo. If i > 1 then
j_{i−1} ≥ hi + 1, so j_i ≥ hi + 1 − g ≥ lo. ∎

## 3. Proof of the theorem

Let m = 3 for part 1 and m = 4 for part 2. Put

  T = ⌈((m+1)n + (2m−1)k + 6m)/(5m+1)⌉,

and let N_m be the bound on n in the statement: N₃ = (39k − 2)/20 and N₄ = (84k + 8)/45. We show τ ≤ T. The bounds on
e follow, since ⌈a/b⌉ ≤ (a + b − 1)/b.

Suppose τ ≥ T + 1. So every set of at most T points is missed by some member. Every set of n − k + 1 points is a
transversal, so τ ≤ n − k + 1. Hence r = n − k − T ≥ 0, and every (k+r)-subset of V contains a member.

### 3.1 Numbers

Put W = 4T − 3k − 6, g = W − r, lo = 2(k − T) + 3, hi = lo + g = 2T − k − 3 − r,
ℓ = ⌈max(0, r − g)/(m − 1)⌉, a = k − lo = 2T − k − 3, and q = k + r − hi − (m−1)ℓ.

**F1.** g ≥ 0 and ℓ ≤ g. Indeed g = 5T − n − 2k − 6, so mg − r = (5m+1)T − (m+1)n − (2m−1)k − 6m ≥ 0 by the choice
of T. Hence r ≤ mg.

**F2.** (m−2)(ℓ + r) ≤ k − T.

- If ℓ = 0, the claim (m−2)r ≤ k − T is equivalent to (m−3)T ≥ (m−2)n − (m−1)k. By the lower bound on T this holds if
  n ≤ ((7m² − 11m + 2)k + 6m² − 18m)/(4m² − 7m + 1). The right side is 2k for m = 3 and (70k + 24)/37 for m = 4. Both
  are at least N_m.
- If ℓ > 0, then ℓ ≤ (r − g + m − 2)/(m − 1), so ℓ + r ≤ ((m+1)r − W + m − 2)/(m − 1). So it suffices that
  (m−2)((m+1)r − W + m − 2) ≤ (m−1)(k − T). This is equivalent to
  (m² + 2m − 9)T ≥ (m−2)(m+1)n − (m² − 3m + 3)k + (m−2)(m+4). For m = 3 it reads 6T ≥ 4n − 3k + 7, and for m = 4 it
  reads 15T ≥ 10n − 7k + 16. Inserting the lower bound T ≥ ((m+1)n + (2m−1)k + 6m)/(5m+1) shows that these hold
  when n ≤ N_m.

**F3.** W = g + r ≥ 0, so 4T ≥ 3k + 6. By F2, T ≤ k. Hence k ≥ 6, T ≥ 6, a ≥ k/2 and 0 < hi ≤ T.

**F4.** 3T ≥ 2k + 2r + 3. For m = 4, F2 gives 2r ≤ k − T, and then 2k + 2r + 3 ≤ 3k − T + 3 ≤ 3T by F3. For m = 3,
F2 gives r ≤ k − T, and F1 gives r ≤ 3g = 3(W − r), so 4r ≤ 3W. Adding 5/16 of the second inequality to 3/4 of the
first gives 2r ≤ 3T − 33k/16 − 45/8, which is enough.

**F5.** 0 ≤ q ≤ a. First, q − a = r − g − (m−1)ℓ ≤ 0. If ℓ = 0 then q = k + r − hi > 0. If ℓ > 0 then
(m−1)ℓ ≤ r − g + m − 2, so q ≥ a − (m − 2), and m − 2 ≤ k − T ≤ (k − 6)/4 < a.

### 3.2 The requests

"Requesting S" means taking a member disjoint from S, where |S| ≤ T.

1. Take any member x₁.
2. Choose Q₀ outside x₁ with |Q₀| = a (possible as n − k = T + r ≥ a) and P inside x₁ with |P| = T − a = k − T + 3.
   Request Q₀ ∪ P, which has T points, and call the reply x₂. Fix Q inside Q₀ with |Q| = q and L₁ inside P with
   |L₁| = ℓ (by F2, ℓ ≤ k − T < |P|).
3. For i = 3, ..., m: let O = x₁ ∩ ... ∩ x_{i−1} and choose L_{i−1} inside O with |L_{i−1}| = ℓ (shown possible
   below). Request the *core* Q ∪ L₁ ∪ ... ∪ L_{i−1}, **padded to exactly T points with points outside O**, and call
   the reply x_i.

The sets Q, L₁, ..., L_{m−1} are disjoint. The core has at most q + (m−1)ℓ = k + r − hi ≤ T points, by F4. There is
enough padding: the points of the core outside O are those of Q ∪ L₁ ∪ ... ∪ L_{i−2}, so the number of points
available is n − |O| − (|core| − ℓ) ≥ T − |core|, because |O| ≤ k ≤ n − T.

**The common part survives.** Let O_i = x₁ ∩ ... ∩ x_i. The reply x₂ omits exactly r of the k + r unrequested points,
and x₁ ∖ P is unrequested with T − 3 points. So |O₂| ≥ T − 3 − r = hi + (k − T). For i ≥ 3 the set
O_{i−1} ∖ L_{i−1} is unrequested, and x_i omits exactly r unrequested points. So |O_i| ≥ |O_{i−1}| − ℓ − r. By F2,
|O_i| ≥ hi + (k − T) − (i−2)(ℓ + r) ≥ hi for i ≤ m. Also |O_{i−1}| ≥ hi ≥ g ≥ ℓ, so each L_{i−1} exists.

**The dump.** Take E inside O_m with |E| = hi and let U = E ∪ Q ∪ L₁ ∪ ... ∪ L_{m−1}. Then |U| = k + r. Request V ∖ U,
which has n − k − r = T points, and call the reply y; it lies in U. The points of Q lie in no x_i, and L_t lies in x_i
exactly when i ≤ t. So U ∩ x_i = E ∪ L_i ∪ ... ∪ L_{m−1}: these sets are nested, and |U ∩ x_i| = hi + (m − i)ℓ.

So |U ∩ x₁| = hi + (m−1)ℓ ≥ hi + r − g = lo + r, |U ∩ x_m| = hi, and each step has size ℓ ≤ g. By the lemma there
is i with j = |y ∩ x_i| in [lo, hi].

### 3.3 The finish

We have j ≤ hi ≤ T, so Tool 3 applies to the pair (x_i, y). Also k − r − 2lo = g and k − r − 2hi = −g, so
|k − r − 2j| ≤ g. So there is a pencil (x_i, y, z) of weight at most r + g = W = 4T − 3k − 6. By Tool 2, H is not
(7,2). This is a contradiction. Hence τ ≤ T. ∎

The argument uses at most m + 6 requests: x₁, ..., x_m, then y, then z, then four in Tool 2.
