import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.Linarith

/-!
# The arithmetic of Sections 4, 6 and 7

All quantities are sizes multiplied by `1009`, and `K = k`, so the paper's numbers appear as
multiples of `K`.
-/

namespace Paper156977

set_option maxHeartbeats 8000000

/-- **Lemma 6 ⇒ Corollary 7**, with the three cases (14). -/
theorem cor7 (K X Y w C D R l q p o i j a : ℚ) (hK : 0 < K)
    (hw : 0 < w) (hwY : w < Y) (hYX : Y ≤ X) (h16 : 2 * X + Y ≤ 88 * K) (hX7' : X < 37 * K)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hR : C ≤ R) (ha : a = 361 * K + D - R)
    (l0 : 0 ≤ l) (l1 : Y - D ≤ l) (l2 : l = 0 ∨ l = Y - D)
    (p1 : 361 * K + X ≤ p) (q1 : q < 287 * K - X + l) (o1 : o ≤ 449 * K - 2 * X - Y + w)
    (pqo : p + q + o ≤ 1009 * K) (jl : j ≤ Y - w + l)
    (h9a : 523 * K - 2 * Y + 2 * w - l + i < q + a) (h9o : 523 * K - 2 * Y + 2 * w - l + i < q + o)
    (h10 : 486 * K - 2 * Y + w - l < i + o)
    (h11 : 685 * K < 361 * K + X + q + j ∨ 523 * K < i + 2 * j + o) :
    (37 * K + w < 3 * Y ∨ X + 37 * K + 4 * w < 7 * Y ∨ 3 * X < 51 * K + 3 * Y - 3 * w) ∧
      X < 37 * K ∧ 273 * K < o := by
  have lY : l ≤ Y := by
    rcases l2 with h | h <;> linarith
  have ho : 273 * K < o := by linarith
  have h14 : 37 * K + w < 3 * Y ∨ X + 37 * K + 4 * w < 7 * Y ∨ 3 * X < 51 * K + 3 * Y - 3 * w := by
    rcases h11 with A | B
    · left; linarith
    · rcases l2 with h | h
      · right; right; linarith
      · right; left; linarith
  exact ⟨h14, hX7', ho⟩

/-- **Lemma 9.** The three tests together give `x + y - 2w > ...` and rule out the fourth alternatives. -/
theorem lemma9 (K K0 X Y w C D R C' D' S l q p o i j : ℚ) (hK : 0 < K)
    (hw : 0 < w) (hwY : w < Y) (hYX : Y ≤ X) (h16 : 2 * X + Y ≤ 88 * K) (hX7 : X < 37 * K)
    (hC : 0 ≤ C) (hC2 : C ≤ 88 * K - 2 * X - Y) (hD : 0 ≤ D) (hR : C ≤ R)
    (hC' : 0 ≤ C') (hC2' : C' ≤ 88 * K - X - 2 * Y) (hD' : 0 ≤ D')
    (hDC' : 88 * K - X - 2 * Y ≤ D' + C') (hS : C' ≤ S)
    (h15 : D < 37 * K + 2 * Y - w) (h15' : D' < 37 * K + 2 * X - w)
    (l0 : 0 ≤ l) (l1 : Y - D ≤ l) (l2 : l = 0 ∨ l = Y - D)
    (p1 : 361 * K + X ≤ p) (p2 : p ≤ 449 * K - X - Y + l)
    (q1 : q < 287 * K - X + l) (o1 : o ≤ 449 * K - 2 * X - Y + w) (ho : 273 * K < o)
    (pqo : p + q + o ≤ 1009 * K) (jl : j ≤ Y - w + l)
    (h9a : 523 * K - 2 * Y + 2 * w - l + i < q + (361 * K + D - R))
    (h9o : 523 * K - 2 * Y + 2 * w - l + i < q + o)
    (h10 : 486 * K - 2 * Y + w - l < i + o)
    (h11 : 685 * K < 361 * K + X + q + j ∨ 523 * K < i + 2 * j + o)
    (h14 : 37 * K + w < 3 * Y ∨ X + 37 * K + 4 * w < 7 * Y ∨ 3 * X < 51 * K + 3 * Y - 3 * w)
    (k0 : 0 ≤ K0) (k1 : X - 2 * Y ≤ K0) (k2 : K0 = 0 ∨ K0 = X - 2 * Y)
    (hG : 199 * K + Y < (361 * K + X + C) - (287 * K - X - D) ∨
      685 * K < (361 * K + X + C) + (287 * K + 3 * X - 2 * Y - 2 * w - S) ∨
      (287 * K - X - D) + (361 * K + D - R) + (37 * K - X + w) <
        324 * K + (287 * K + 3 * X - 2 * Y - 2 * w - S) ∨
      (361 * K + X + C) + (361 * K + D - R) + (37 * K - X + w) < 1333 * K / 2)
    (hF : 199 * K + Y < p - q ∨ 685 * K < p + (287 * K + 3 * X - 2 * Y - 2 * w - S) ∨
      q + o + (37 * K - X + w) < 324 * K + (287 * K + 3 * X - 2 * Y - 2 * w - S) ∨
      p + o + (37 * K - X + w) < 1333 * K / 2)
    (hI : 199 * K + X < (361 * K + Y + C') - (287 * K - Y - D') ∨
      685 * K < (361 * K + Y + C') + (287 * K + 3 * Y - 2 * X - 2 * w - R) ∨
      (287 * K - Y - D') + (361 * K + D' - S) + (37 * K - Y + w - K0) <
        324 * K + (287 * K + 3 * Y - 2 * X - 2 * w - R) ∨
      (361 * K + Y + C') + (361 * K + D' - S) + (37 * K - Y + w - K0) < 1333 * K / 2) :
    1333 * K / 2 ≤ (361 * K + X + C) + (361 * K + D - R) + (37 * K - X + w) ∧
    1333 * K / 2 ≤ (361 * K + Y + C') + (361 * K + D' - S) + (37 * K - Y + w - K0) ∧
    37 * K + 2 * w < X + Y := by
  have lY : l ≤ Y := by
    rcases l2 with h | h <;> linarith
  have Y16 : 3 * Y ≤ 88 * K := by linarith
  have K0D : K0 ≤ D' + C' := by
    rcases k2 with h | h <;> linarith
  have K0X : K0 ≤ X - Y := by
    rcases k2 with h | h <;> linarith
  have lam0 : 0 ≤ 37 * K - Y + w - K0 := by
    rcases k2 with h | h <;> linarith
  -- the first alternatives are excluded by Lemma 8
  have G234 : 685 * K < (361 * K + X + C) + (287 * K + 3 * X - 2 * Y - 2 * w - S) ∨
      (287 * K - X - D) + (361 * K + D - R) + (37 * K - X + w) <
        324 * K + (287 * K + 3 * X - 2 * Y - 2 * w - S) ∨
      (361 * K + X + C) + (361 * K + D - R) + (37 * K - X + w) < 1333 * K / 2 := by
    rcases hG with h | h
    · exfalso; linarith
    · exact h
  have I234 : 685 * K < (361 * K + Y + C') + (287 * K + 3 * Y - 2 * X - 2 * w - R) ∨
      (287 * K - Y - D') + (361 * K + D' - S) + (37 * K - Y + w - K0) <
        324 * K + (287 * K + 3 * Y - 2 * X - 2 * w - R) ∨
      (361 * K + Y + C') + (361 * K + D' - S) + (37 * K - Y + w - K0) < 1333 * K / 2 := by
    rcases hI with h | h
    · exfalso; linarith
    · exact h
  -- `G2 ∨ G3` and `I2 ∨ I3`
  have GR : (361 * K + X + C) + (361 * K + D - R) + (37 * K - X + w) < 1333 * K / 2 ∨
      S + (37 * K - 4 * X + 2 * Y + 2 * w) < R := by
    rcases G234 with h | h | h
    · right; linarith
    · right; linarith
    · left; exact h
  have IR : (361 * K + Y + C') + (361 * K + D' - S) + (37 * K - Y + w - K0) < 1333 * K / 2 ∨
      R + (37 * K - 4 * Y + 2 * X + 2 * w) < S := by
    rcases I234 with h | h | h
    · right; linarith
    · right; linarith
    · left; exact h
  have main : 1333 * K / 2 ≤ (361 * K + X + C) + (361 * K + D - R) + (37 * K - X + w) ∧
      1333 * K / 2 ≤ (361 * K + Y + C') + (361 * K + D' - S) + (37 * K - Y + w - K0) := by
    rcases hF with F1 | F2 | F3 | F4
    · have q2 : q < 250 * K - X - 2 * Y + l := by linarith
      have B : 523 * K < i + 2 * j + o := by
        rcases h11 with h | h
        · exfalso; linarith
        · exact h
      have Rb : R < 14 * K + D - 3 * X + Y - 3 * w + 4 * l := by linarith
      have G4 : 1333 * K / 2 ≤ (361 * K + X + C) + (361 * K + D - R) + (37 * K - X + w) := by
        rcases l2 with h | h <;> linarith
      refine ⟨G4, ?_⟩
      by_contra I4
      rw [not_le] at I4
      have GR' : S + (37 * K - 4 * X + 2 * Y + 2 * w) < R := by
        rcases GR with h | h
        · exfalso; linarith
        · exact h
      rcases G234 with g2 | g3 | g4
      · rcases l2 with h | h <;> linarith
      · rcases l2 with h | h <;> linarith
      · linarith
    · have Sb : S < 51 * K + 2 * X - 2 * Y - 2 * w := by linarith
      have I4 : 1333 * K / 2 ≤ (361 * K + Y + C') + (361 * K + D' - S) + (37 * K - Y + w - K0) := by
        by_contra I4
        rw [not_le] at I4
        have h245 : 259 * K / 2 + 3 * w < 3 * X + K0 := by linarith
        rcases k2 with h | h
        · linarith
        · rcases h14 with c | c | c <;> linarith
      refine ⟨?_, I4⟩
      have IR' : R + (37 * K - 4 * Y + 2 * X + 2 * w) < S := by
        rcases IR with h | h
        · exfalso; linarith
        · exact h
      linarith
    · have qo : q + o < 574 * K + 4 * X - 2 * Y - 3 * w - S := by linarith
      rcases l2 with h | h
      · have B : 523 * K < i + 2 * j + o := by
          rcases h11 with A | B
          · exfalso; linarith
          · exact B
        have Sb : S < -23 * K + 2 * X + Y - 6 * w := by linarith
        have I4 : 1333 * K / 2 ≤ (361 * K + Y + C') + (361 * K + D' - S) + (37 * K - Y + w - K0) := by
          linarith
        refine ⟨?_, I4⟩
        have IR' : R + (37 * K - 4 * Y + 2 * X + 2 * w) < S := by
          rcases IR with h' | h'
          · exfalso; linarith
          · exact h'
        linarith
      · have RS : R + S < -74 * K + 4 * X + 4 * Y - 6 * w := by linarith
        have I4 : 1333 * K / 2 ≤ (361 * K + Y + C') + (361 * K + D' - S) + (37 * K - Y + w - K0) := by
          by_contra I4
          rw [not_le] at I4
          have GR' : S + (37 * K - 4 * X + 2 * Y + 2 * w) < R := by
            rcases GR with g | g
            · exfalso; linarith
            · exact g
          have h28 : 148 * K + 5 * w < 3 * X + 2 * Y + K0 := by linarith
          rcases k2 with k | k <;> linarith
        refine ⟨?_, I4⟩
        have IR' : R + (37 * K - 4 * Y + 2 * X + 2 * w) < S := by
          rcases IR with h' | h'
          · exfalso; linarith
          · exact h'
        linarith
    · exfalso; linarith
  obtain ⟨nG4, nI4⟩ := main
  have GR' : S + (37 * K - 4 * X + 2 * Y + 2 * w) < R := by
    rcases GR with h | h
    · exfalso; linarith
    · exact h
  have IR' : R + (37 * K - 4 * Y + 2 * X + 2 * w) < S := by
    rcases IR with h | h
    · exfalso; linarith
    · exact h
  have XY : 37 * K + 2 * w < X + Y := by linarith
  exact ⟨nG4, nI4, XY⟩

/-- **(20)**: the four alternatives that follow from the failure of the pivot. -/
theorem row20 (K m n e x lam β dl nu v : ℚ) (hK : 0 < K) (m53 : m ≤ 287 * K) (v83 : v ≤ 449 * K)
    (vβ : v < β) (hdl : dl = 0 ∨ dl ≤ 1009 * K - m - n - e - lam) (nudl : nu ≤ v)
    (hpv : x - 162 * K < n - m ∨ 847 * K < m + dl + nu ∨ 685 * K < n + dl + nu ∨
      685 * K < 2 * m + 2 * dl) :
    x - 162 * K < n - m ∨ 685 * K < n + β ∨ m + e + lam < 324 * K + β ∨
      n + e + lam < 1333 * K / 2 := by
  rcases hpv with h | h | h | h
  · exact Or.inl h
  · rcases hdl with d | d
    · exfalso; linarith
    · right; right; right; linarith
  · rcases hdl with d | d
    · right; left; linarith
    · right; right; left; linarith
  · rcases hdl with d | d
    · exfalso; linarith
    · right; right; right; linarith

/-- the step of **Lemma 11**: with the first and fourth alternatives false, the third test fails -/
theorem row11 (K m n e x lam dl nu v : ℚ) (m53 : m ≤ 287 * K) (v83 : v ≤ 449 * K)
    (hK : 0 < K) (n1 : n - m ≤ x - 162 * K) (n4 : 1333 * K / 2 ≤ n + e + lam)
    (hdl : dl = 0 ∨ dl ≤ 1009 * K - m - n - e - lam) (nudl : nu ≤ v)
    (hpv : x - 162 * K < n - m ∨ 847 * K < m + dl + nu ∨ 685 * K < n + dl + nu ∨
      685 * K < 2 * m + 2 * dl) : 685 * K < n + dl + nu := by
  have md : 2 * (m + dl) ≤ 685 * K := by
    rcases hdl with d | d <;> linarith
  rcases hpv with h | h | h | h
  · exfalso; linarith
  · exfalso; linarith
  · exact h
  · exfalso; linarith

end Paper156977
