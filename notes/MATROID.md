# The conjecture holds for matroid bases (a special case of #644, not a solution)

Say a family has property (p,q) if any at most p of its members have a transversal of at most q points.

**Theorem.** Let H be the set of bases of a finite matroid of rank k ≥ 1, and suppose H has property (7,2). Then
τ(H) ≤ 3k/4 + 144. The constant 3/4 cannot be lowered. The constant 144 is not optimised.

**Status.** Written and checked by AI sessions; no human referee. The theorem for finite ground sets, with constant 144, is
checked in Lean (`Matroidal.matroid_bound` in `Matroidal/Main.lean`; the Lean proof simplifies the one below in places);
the (p,q) version is not. General k-uniform families are
not covered, so this gives no bound on f(k,7).

## Proof

Fix a Fano plane on the indices 1..7: seven lines of three indices, any two lines meet, each index is on three lines.
Let E be the ground set and cl the closure operator.

**1. Colouring criterion.** Give every point e a line ℓ(e), and let x_i = {e : i ∉ ℓ(e)}. If every x_i contains a member
B_i, then (7,2) fails: for points e, f take i on both ℓ(e) and ℓ(f). Then e, f are outside x_i, so B_i misses both.

**2. The colouring rule.** Take the points one at a time in any order, and add each to the sets x_i as its line is chosen.
When e comes up, let A(e) = {i : e ∉ cl(x_i)} (current x_i). Say i *rejects* e if i ∈ ℓ(e) and *accepts* it otherwise.
Keep, for each nonempty A ⊂ {1..7}, its own cyclic order of the seven lines; points with A(e) = A take the lines of that
order in turn. (If A(e) is empty, use any line.)

**3. Balance.** Count, for index i, only the points with i ∈ A(e): let R_i be the number rejected and G_i the number
accepted. Each accepted one raises the rank of x_i by 1, and no other point does, so G_i = rank(x_i). One full cycle of
type A has, for each i ∈ A, three rejections (the lines through i) and four acceptances, so it leaves R_i − (3/4)G_i
unchanged. Only unfinished cycles contribute, at most one for each of the 64 sets A containing i. Take the lines
{j, j+1, j+3} mod 7 in the order j = 0..6; the partial sums of +1 (rejection) and −3/4 (acceptance) never exceed 9/4.
Hence at every time R_i ≤ (3/4) G_i + 144.

**4. Conclusion.** Suppose that at the end some x_i does not span, with rank k − d, d ≥ 1. A point outside cl(x_i) was
outside the smaller closure when it came up, so it counted for i, and it was not accepted. So |E ∖ cl(x_i)| ≤ R_i.
On the other side, take flats cl(x_i) = F_0 ⊂ F_1 ⊂ ... ⊂ F_{d−1}, a hyperplane. Each step removes at least one point
from the complement, and the complement of a hyperplane meets every basis. So |E ∖ cl(x_i)| ≥ τ + d − 1. Therefore
τ + d − 1 ≤ (3/4)(k − d) + 144, and τ ≤ 3k/4 + 143.25. So if τ > 3k/4 + 144, all seven x_i contain bases, and step 1
contradicts (7,2). ∎

## Sharpness

The uniform matroid U(k,n) with n = ⌈7k/4⌉ − 1 has (7,2) and τ = n − k + 1 = ⌈3k/4⌉. Proof of (7,2): if seven bases had
no 2-point transversal, their complements, of size b = n − k < 3n/7, would cover all pairs of points. A point in at most
two complements would give n − 1 ≤ 2(b − 1), impossible. So every point is in at least three, and 7b ≥ 3n, impossible.

## Other (p,q)

For any p > q, let λ be the least total mass of a pattern of p sets of mass 1 with no q-point transversal. Replacing the
seven lines by the point types of an optimal pattern (its weights may be taken rational) gives, by the same argument,
τ ≤ (λ − 1)k + C(p,q) for every matroid basis family with property (p,q). Uniform matroids show that λ − 1 is best.

## What this uses, and why it stops at matroids

The argument needs that a point which does not help x_i now never helps later (closure only grows), and that a set which
does not span misses many points. The first property holds only for bases of matroids.

## Prior work

A weaker error term, O(√k), follows from a random colouring and the inequality: if every cocircuit has more than T points,
a random p-subset spans with probability at least Pr[Bin(T + k, p) ≥ k]. That inequality is not new: it follows from the
non-negativity of the h-vector of a matroid complex (Björner; see J. Huh, arXiv:1201.2915). **The theorem itself is not new:** [Plasma AI's research wiki](https://github.com/plasma-ai/erdos/blob/main/wiki/research/erdos_644/matroid_base_families.md)
(page dated 22 September 2026, found by us on 22 December) states it with τ ≤ 3(k−1)/4 + 192, and for every r. We compared
the statements, not the proofs. What this note adds is a smaller constant and a Lean check. Older work on network reliability (Ball and Provan 1982, Lomonosov 1974) was not read.
