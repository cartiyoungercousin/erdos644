import Nine.Defs
import Mathlib.Tactic.ClearExcept
import Paper156977.Tests
import Paper156977.Sec9
import Paper156977.Arith

/-!
# The chosen triple is impossible when `x < 398k/1009` (the steps at `t = 847/1009`)

Adapted from this repository's Lean formalisation (`Bound157/`) of the written proof of F. Moreno Ruiz,
"A bound of 157/187 for property (7,2)", 21 December 2026. The method and the proof are that author's. The changes
for `t = 847/1009` are ours, not that author's: `x < 398k/1009` is assumed, Section 9 uses the gap of Lemma 4 instead
of Corollary 10, and Lemma 9's alternatives G2, G3, G4 are closed separately.

This file puts the sections together: the chosen triple, the two first replies, the second reply,
Corollary 7, Lemma 8, the three tests, Lemma 9, Lemma 11 and Section 9.
-/

namespace Paper156977

set_option maxHeartbeats 8000000

variable {α : Type*} [DecidableEq α]

/-- the failure of the pivot, in normalised sizes -/
theorem pivot_rat (k M x m n dl nu : ℕ) (hM1 : 847 * k + 1009 ≤ 1009 * M)
    (pv : ¬ (n + k ≤ M + x + m ∧ m + dl + nu ≤ M ∧ k + n + dl + nu ≤ 2 * M ∧
      k + 2 * m + 2 * dl ≤ 2 * M)) :
    1009 * (x : ℚ) - 162 * k < 1009 * n - 1009 * m ∨
      847 * (k : ℚ) < 1009 * m + 1009 * dl + 1009 * nu ∨
      685 * (k : ℚ) < 1009 * n + 1009 * dl + 1009 * nu ∨
      685 * (k : ℚ) < 2 * (1009 * m) + 2 * (1009 * dl) := by
  by_contra hc
  simp only [not_or, not_lt] at hc
  obtain ⟨c1, c2, c3, c4⟩ := hc
  have d1 : 1009 * n + 162 * k ≤ 1009 * x + 1009 * m := by
    have : (1009 : ℚ) * n + 162 * k ≤ 1009 * x + 1009 * m := by linarith
    exact_mod_cast this
  have d2 : 1009 * m + 1009 * dl + 1009 * nu ≤ 847 * k := by exact_mod_cast c2
  have d3 : 1009 * n + 1009 * dl + 1009 * nu ≤ 685 * k := by exact_mod_cast c3
  have d4 : 2 * (1009 * m) + 2 * (1009 * dl) ≤ 685 * k := by exact_mod_cast c4
  exact pv ⟨by omega, by omega, by omega, by omega⟩

/-- the bound on `δ` in (19), in normalised sizes -/
theorem delta_rat (k dl m n e lam : ℕ) (lq : ℚ) (h : dl ≤ k - m - n - e - lam)
    (hl : lq ≤ 1009 * lam) :
    1009 * (dl : ℚ) = 0 ∨
      1009 * (dl : ℚ) ≤ 1009 * k - 1009 * m - 1009 * n - 1009 * e - lq := by
  rcases Nat.eq_zero_or_pos dl with h0 | h0
  · left; simp [h0]
  · right
    have h1 : dl + m + n + e + lam ≤ k := by omega
    have h2 : (dl : ℚ) + m + n + e + lam ≤ k := by exact_mod_cast h1
    linarith

/-- there is no counterexample -/
theorem Ctx.contradiction (C : Ctx α)
    (hcase : ∀ B G E : Finset α, Chosen C B G E → 1009 * (B ∩ E).card < 398 * C.k) : False := by
  have hM1 := C.hM1
  have hM2 := C.hM2
  have hk := C.hk
  obtain ⟨B, F, E, hc⟩ := exists_chosen C
  have oa := hc.ori1
  have ob := hc.ori2
  have yx := hc.yx
  have l5 := lemma5 oa yx
  obtain ⟨G, rG⟩ := exists_reply oa
  obtain ⟨I, rI⟩ := exists_reply ob
  obtain ⟨J, rJ⟩ := exists_reply2 oa yx rG
  have g := hc.g
  have hxU := hcase B F E hc
  obtain ⟨cB, cF, cE⟩ := g.cards
  have eEF : E ∩ F = F ∩ E := Finset.inter_comm _ _
  -- sizes of the triple
  obtain ⟨x, ex⟩ : ∃ n, (B ∩ E).card = n := ⟨_, rfl⟩
  obtain ⟨y, ey⟩ : ∃ n, (B ∩ F).card = n := ⟨_, rfl⟩
  obtain ⟨z, ez⟩ : ∃ n, (F ∩ E).card = n := ⟨_, rfl⟩
  obtain ⟨pb, epb⟩ : ∃ n, (B \ (F ∪ E)).card = n := ⟨_, rfl⟩
  obtain ⟨pu, epu⟩ : ∃ n, (F \ (B ∪ E)).card = n := ⟨_, rfl⟩
  obtain ⟨pv, epv⟩ : ∃ n, (E \ (B ∪ F)).card = n := ⟨_, rfl⟩
  have zy : z ≤ y := by have := hc.zy; rwa [ez, ey] at this
  have xy : 1009 * (2 * x + y) ≤ 1171 * C.k := by have := hc.xy; rwa [ex, ey] at this
  have ylb : 685 * C.k < 2018 * y := by have := hc.ylb; rwa [ey] at this
  have zw : 1009 * z + 523 * C.k < 1009 * (x + y) := by have := hc.zw; rwa [ez, ex, ey] at this
  rw [ex, ey] at yx
  rw [ex, ez] at l5
  rw [epb, ey, ex] at cB
  rw [epu, ey, ez] at cF
  rw [epv, ex, ez] at cE
  -- the first reply `G`
  obtain ⟨h, eh⟩ : ∃ n, (B ∩ G).card = n := ⟨_, rfl⟩
  obtain ⟨c, ec⟩ : ∃ n, (F ∩ G).card = n := ⟨_, rfl⟩
  obtain ⟨a, ea⟩ : ∃ n, ((E \ (B ∪ F)) ∩ G).card = n := ⟨_, rfl⟩
  obtain ⟨zg, ezg⟩ : ∃ n, (F ∩ E ∩ G).card = n := ⟨_, rfl⟩
  have G1 : h < x := by have := rG.hh; rwa [eh, ex] at this
  have G2 : x ≤ c := by have := rG.hc1; rwa [ex, ec] at this
  have G3 : c + C.M + x + y ≤ 2 * C.k + 1 := by have := rG.hc2; rwa [ec, ex, ey] at this
  have G4 : 1009 * h + 523 * C.k < 1009 * (y + c) := by have := rG.hh2; rwa [eh, ey, ec] at this
  have G5 : a ≤ pv := by rw [← ea, ← epv]; exact Finset.card_le_card Finset.inter_subset_left
  have G6 : h + c + a ≤ C.k := by
    have sum := card_four (P := B) (Q := F) (R := E \ (B ∪ F)) (S := ∅) (W := G) (fun u hu => by
      have := rG.hF u hu
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.notMem_empty]
      tauto)
    rwa [eh, ec, ea, C.hu G rG.mR, Finset.empty_inter, Finset.card_empty, add_zero] at sum
  have G7 : zg ≤ C.k + 1 + z - (C.M + x) := by have := rG.hZ; rwa [ezg, ez, ex] at this
  -- the first reply `I` in the other orientation
  obtain ⟨h', eh'⟩ : ∃ n, (B ∩ I).card = n := ⟨_, rfl⟩
  obtain ⟨c', ec'⟩ : ∃ n, (E ∩ I).card = n := ⟨_, rfl⟩
  obtain ⟨a', ea'⟩ : ∃ n, ((F \ (B ∪ E)) ∩ I).card = n := ⟨_, rfl⟩
  obtain ⟨zi, ezi⟩ : ∃ n, (E ∩ F ∩ I).card = n := ⟨_, rfl⟩
  have I1 : h' < y := by have := rI.hh; rwa [eh', ey] at this
  have I2 : y ≤ c' := by have := rI.hc1; rwa [ey, ec'] at this
  have I3 : c' + C.M + y + x ≤ 2 * C.k + 1 := by have := rI.hc2; rwa [ec', ey, ex] at this
  have I4 : 1009 * h' + 523 * C.k < 1009 * (x + c') := by have := rI.hh2; rwa [eh', ex, ec'] at this
  have I5 : a' ≤ pu := by rw [← ea', ← epu]; exact Finset.card_le_card Finset.inter_subset_left
  have I6 : h' + c' + a' ≤ C.k := by
    have sum := card_four (P := B) (Q := E) (R := F \ (B ∪ E)) (S := ∅) (W := I) (fun u hu => by
      have := rI.hF u hu
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.notMem_empty]
      tauto)
    rwa [eh', ec', ea', C.hu I rI.mR, Finset.empty_inter, Finset.card_empty, add_zero] at sum
  have I7 : zi ≤ C.k + 1 + z - (C.M + y) := by have := rI.hZ; rwa [ezi, eEF, ez, ey] at this
  -- the second reply `J`
  obtain ⟨q, eq'⟩ : ∃ n, (B ∩ J).card = n := ⟨_, rfl⟩
  obtain ⟨p, ep⟩ : ∃ n, (F ∩ J).card = n := ⟨_, rfl⟩
  obtain ⟨o, eo⟩ : ∃ n, ((E \ (B ∪ F)) ∩ J).card = n := ⟨_, rfl⟩
  obtain ⟨iF, ei⟩ : ∃ n, (B ∩ E ∩ J).card = n := ⟨_, rfl⟩
  obtain ⟨j, ej⟩ : ∃ n, (F ∩ E ∩ J).card = n := ⟨_, rfl⟩
  obtain ⟨vg, evg⟩ : ∃ n, ((E \ (B ∪ F)) ∩ G ∩ J).card = n := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ n, n = h - pb := ⟨_, rfl⟩
  have J1 : q < x := by have := rJ.hq; rwa [eq', ex] at this
  have J2 : x ≤ p := by have := rJ.hp1; rwa [ex, ep] at this
  have J3 : p + C.M + x + y ≤ 2 * C.k + 1 + l := by
    have := rJ.hp2; rwa [ep, ex, ey, eh, epb, ← hl] at this
  have J4 : 1009 * q + 523 * C.k < 1009 * (y + p) := by have := rJ.hq2; rwa [eq', ey, ep] at this
  have J5 : j + (C.M + x) ≤ C.k + 1 + z + l := by
    have := rJ.hj; rwa [ej, ex, ez, eh, epb, ← hl] at this
  have J6 : o ≤ pv := by rw [← eo, ← epv]; exact Finset.card_le_card Finset.inter_subset_left
  have J7 : p + q + o ≤ C.k := by
    have sum := card_four (P := F) (Q := B) (R := E \ (B ∪ F)) (S := ∅) (W := J) (fun u hu => by
      have := rJ.hF u hu
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.notMem_empty]
      tauto)
    rwa [ep, eq', eo, C.hu J rJ.mR, Finset.empty_inter, Finset.card_empty, add_zero] at sum
  have J8 : iF ≤ q := by
    rw [← ei, ← eq']
    refine Finset.card_le_card (fun u hu => ?_)
    simp only [Finset.mem_inter] at hu ⊢
    exact ⟨hu.1.1, hu.2⟩
  have J9 : vg ≤ a := by
    rw [← evg, ← ea]; exact Finset.card_le_card Finset.inter_subset_left
  have J10 : vg ≤ o := by
    rw [← evg, ← eo]
    refine Finset.card_le_card (fun u hu => ?_)
    rw [Finset.mem_inter] at hu ⊢
    exact ⟨(Finset.mem_inter.1 hu.1).1, hu.2⟩
  -- the rounded thresholds
  have g0 : C.M + x ≤ C.k + 1 + z := by clear * - l5 hM2; omega
  obtain ⟨gp, hgp⟩ : ∃ n, n + C.M + x = C.k + 1 + z := ⟨C.k + 1 + z - (C.M + x), by clear * - g0; omega⟩
  obtain ⟨gp', hgp'⟩ : ∃ n, n + C.M + y = C.k + 1 + z := ⟨C.k + 1 + z - (C.M + y), by clear * - g0 yx; omega⟩
  have G8 : zg ≤ gp := by clear * - G7 hgp; omega
  have I8 : zi ≤ gp' := by clear * - I7 hgp'; omega
  have hx120 : 1009 * (h + x) ≤ 648 * C.k := by clear * - G3 G4 hM1; omega
  have hy120 : 1009 * (h' + y) ≤ 648 * C.k := by clear * - I3 I4 hM1; omega
  have lub : 1009 * l + 361 * C.k ≤ 1009 * y := by clear * - hl hx120 cB zw l5; omega
  -- the three covers
  have t0 : x + pu + gp + j ≤ C.M := by clear * - cF J5 hgp hM1 lub zw xy yx; omega
  have t1 : y + vg + gp ≤ C.M := by clear * - J9 G5 cE hgp hM1 yx ylb zw l5; omega
  have cv1 := cover1 (C := C) g rG rJ (x := x) (y := y) (u := pu) (q := q) (iF := iF) (j := j)
    (zg := zg) (vg := vg) (gp := gp) (a := a) (o := o) ex ey epu eq' ei ej ezg evg G8 J9 J10 t0 t1
  have hqx : 1009 * (q + x) < 648 * C.k + 1009 * l := by clear * - J3 J4 hM1; omega
  have t2 : z + pb + iF ≤ C.M := by clear * - cB J8 hqx lub zw xy yx hM1 l5; omega
  have t3 : x + pu + j ≤ C.M := by clear * - cF J5 hM1 lub zw l5; omega
  have cv2 := cover2 (C := C) g rJ (x := x) (y := y) (z := z) (u := pu) (d0 := pb) (iF := iF)
    (j := j) (o := o) ex ey ez epu epb ei ej eo t2 t3
  have t4 : y + o + j ≤ C.M := by clear * - J6 cE J5 hM1 lub yx zw l5 xy; omega
  have t5 : z + q ≤ C.M := by clear * - hqx lub zy xy yx hM1 zw l5; omega
  have cv3 : 685 * C.k < 1009 * (x + q + j) ∨ 523 * C.k < 1009 * (iF + 2 * j + o) := by
    by_contra hcon
    rw [not_or, not_lt, not_lt] at hcon
    have s1 : C.k + x + q + j ≤ 2 * C.M := by
      have := hcon.1
      clear * - this hM1
      omega
    have s2 : 2 * C.k + iF + 2 * j + o ≤ 3 * C.M := by
      have := hcon.2
      clear * - this hM1
      omega
    exact cover3 (C := C) g rJ (x := x) (y := y) (z := z) (u := pu) (q := q) (iF := iF) (j := j)
      (o := o) ex ey ez epu eq' ei ej eo t4 t5 t3 s1 s2
  have cv1a : 2 * C.M + iF < x + y + pu + 2 * gp + j + q + a := by
    have := min_le_left a o; clear * - this cv1; omega
  have cv1o : 2 * C.M + iF < x + y + pu + 2 * gp + j + q + o := by
    have := min_le_right a o; clear * - this cv1; omega
  have jgl : j ≤ gp + l := by clear * - J5 hgp; omega
  -- normalised sizes
  obtain ⟨K, hKd⟩ : ∃ K : ℚ, K = C.k := ⟨_, rfl⟩
  have K0' : 0 < K := by rw [hKd]; exact_mod_cast hk
  obtain ⟨X, hX⟩ : ∃ X : ℚ, X = 1009 * x - 361 * K := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℚ, Y = 1009 * y - 361 * K := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℚ, w = 1009 * x + 1009 * y - 1009 * z - 523 * K := ⟨_, rfl⟩
  obtain ⟨Cq, hCq⟩ : ∃ v : ℚ, v = 1009 * c - 1009 * x := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ v : ℚ, v = 287 * K - X - 1009 * h := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ v : ℚ, v = 361 * K + D - 1009 * a := ⟨_, rfl⟩
  obtain ⟨Cq', hCq'⟩ : ∃ v : ℚ, v = 1009 * c' - 1009 * y := ⟨_, rfl⟩
  obtain ⟨D', hD'⟩ : ∃ v : ℚ, v = 287 * K - Y - 1009 * h' := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ v : ℚ, v = 361 * K + D' - 1009 * a' := ⟨_, rfl⟩
  have qyx : (y : ℚ) ≤ x := by exact_mod_cast yx
  have qzy : (z : ℚ) ≤ y := by exact_mod_cast zy
  have qxy : 1009 * (2 * (x : ℚ) + y) ≤ 1171 * K := by rw [hKd]; exact_mod_cast xy
  have qzw : 1009 * (z : ℚ) + 523 * K < 1009 * ((x : ℚ) + y) := by rw [hKd]; exact_mod_cast zw
  have ql5 : 1009 * (x : ℚ) < 162 * K + 1009 * z := by rw [hKd]; exact_mod_cast l5
  have qcF : (pu : ℚ) + y + z = K := by rw [hKd]; exact_mod_cast cF
  have qcE : (pv : ℚ) + x + z = K := by rw [hKd]; exact_mod_cast cE
  have qcB : (pb : ℚ) + y + x = K := by rw [hKd]; exact_mod_cast cB
  have qM : 847 * K + 1009 ≤ 1009 * (C.M : ℚ) := by rw [hKd]; exact_mod_cast hM1
  have qgp : (gp : ℚ) + C.M + x = K + 1 + z := by rw [hKd]; exact_mod_cast hgp
  have qgp' : (gp' : ℚ) + C.M + y = K + 1 + z := by rw [hKd]; exact_mod_cast hgp'
  have qG2 : (x : ℚ) ≤ c := by exact_mod_cast G2
  have qG3 : (c : ℚ) + C.M + x + y ≤ 2 * K + 1 := by rw [hKd]; exact_mod_cast G3
  have qG4 : 1009 * (h : ℚ) + 523 * K < 1009 * ((y : ℚ) + c) := by rw [hKd]; exact_mod_cast G4
  have qG6 : (h : ℚ) + c + a ≤ K := by rw [hKd]; exact_mod_cast G6
  have qI2 : (y : ℚ) ≤ c' := by exact_mod_cast I2
  have qI3 : (c' : ℚ) + C.M + y + x ≤ 2 * K + 1 := by rw [hKd]; exact_mod_cast I3
  have qI4 : 1009 * (h' : ℚ) + 523 * K < 1009 * ((x : ℚ) + c') := by rw [hKd]; exact_mod_cast I4
  have qI6 : (h' : ℚ) + c' + a' ≤ K := by rw [hKd]; exact_mod_cast I6
  have qJ2 : (x : ℚ) ≤ p := by exact_mod_cast J2
  have qJ3 : (p : ℚ) + C.M + x + y ≤ 2 * K + 1 + l := by rw [hKd]; exact_mod_cast J3
  have qJ4 : 1009 * (q : ℚ) + 523 * K < 1009 * ((y : ℚ) + p) := by rw [hKd]; exact_mod_cast J4
  have qJ6 : (o : ℚ) ≤ pv := by exact_mod_cast J6
  have qJ7 : (p : ℚ) + q + o ≤ K := by rw [hKd]; exact_mod_cast J7
  have qJ8 : (iF : ℚ) ≤ q := by exact_mod_cast J8
  have qjgl : (j : ℚ) ≤ gp + l := by exact_mod_cast jgl
  have ql1 : (h : ℚ) ≤ l + pb := by
    have : h ≤ l + pb := by clear * - hl; omega
    exact_mod_cast this
  have ql2 : 1009 * (l : ℚ) = 0 ∨ 1009 * (l : ℚ) = Y - D := by
    rcases Nat.eq_zero_or_pos l with h0 | h0
    · left; simp [h0]
    · right
      have : h = l + pb := by clear * - hl h0; omega
      have : (h : ℚ) = l + pb := by exact_mod_cast this
      linarith
  have qcv1a : 2 * (C.M : ℚ) + iF < x + y + pu + 2 * gp + j + q + a := by exact_mod_cast cv1a
  have qcv1o : 2 * (C.M : ℚ) + iF < x + y + pu + 2 * gp + j + q + o := by exact_mod_cast cv1o
  have qcv2 : (C.M : ℚ) < y + iF + j + o := by exact_mod_cast cv2
  have qcv3 : 685 * K < 361 * K + X + 1009 * q + 1009 * j ∨
      523 * K < 1009 * (iF : ℚ) + 2 * (1009 * j) + 1009 * o := by
    rcases cv3 with v | v
    · left
      have : 685 * K < 1009 * ((x : ℚ) + q + j) := by rw [hKd]; exact_mod_cast v
      linarith
    · right
      have : 523 * K < 1009 * ((iF : ℚ) + 2 * j + o) := by rw [hKd]; exact_mod_cast v
      linarith
  have qa : (0 : ℚ) ≤ a := Nat.cast_nonneg _
  have ql0 : (0 : ℚ) ≤ 1009 * l := by positivity
  -- (6), (7)
  have w0 : 0 < w := by linarith
  have wY : w < Y := by linarith
  have YX : Y ≤ X := by linarith
  have h16 : 2 * X + Y ≤ 88 * K := by linarith
  have C0 : 0 ≤ Cq := by linarith
  have C1 : Cq ≤ 88 * K - 2 * X - Y := by linarith
  have D0 : 0 ≤ D := by linarith
  have R0 : Cq ≤ R := by linarith
  have C0' : 0 ≤ Cq' := by linarith
  have C1' : Cq' ≤ 88 * K - X - 2 * Y := by linarith
  have D0' : 0 ≤ D' := by linarith
  have DC' : 88 * K - X - 2 * Y ≤ D' + Cq' := by linarith
  have S0 : Cq' ≤ S := by linarith
  -- (8), (9), (10)
  have l1 : Y - D ≤ 1009 * l := by linarith
  have p1 : 361 * K + X ≤ 1009 * p := by linarith
  have p2 : 1009 * (p : ℚ) ≤ 449 * K - X - Y + 1009 * l := by linarith
  have q1 : 1009 * (q : ℚ) < 287 * K - X + 1009 * l := by linarith
  have o1 : 1009 * (o : ℚ) ≤ 449 * K - 2 * X - Y + w := by linarith
  have pqo : 1009 * (p : ℚ) + 1009 * q + 1009 * o ≤ 1009 * K := by linarith
  have jl : 1009 * (j : ℚ) ≤ Y - w + 1009 * l := by linarith
  have h9a : 523 * K - 2 * Y + 2 * w - 1009 * l + 1009 * iF < 1009 * q + (361 * K + D - R) := by
    linarith
  have h9o : 523 * K - 2 * Y + 2 * w - 1009 * l + 1009 * iF < 1009 * q + 1009 * o := by linarith
  have h10 : 486 * K - 2 * Y + w - 1009 * l < 1009 * iF + 1009 * o := by linarith
  have XT : X < 37 * K := by
    have : 1009 * (x : ℚ) < 398 * K := by rw [hKd]; rw [ex] at hxU; exact_mod_cast hxU
    linarith
  obtain ⟨h14, X7, o51⟩ := cor7 K X Y w Cq D R (1009 * l) (1009 * q) (1009 * p) (1009 * o) (1009 * iF)
    (1009 * j) (361 * K + D - R) K0' w0 wY YX h16 XT C0 D0 R0 rfl ql0 l1 ql2 p1 q1 o1 pqo jl h9a h9o
    h10 qcv3
  -- Lemma 8
  have x74 : 1009 * x < 398 * C.k := by
    have : 1009 * (x : ℚ) < 398 * K := by linarith
    rw [hKd] at this; exact_mod_cast this
  have y67 : 361 * C.k < 1009 * y := by
    have : 361 * K < 1009 * (y : ℚ) := by linarith
    rw [hKd] at this; exact_mod_cast this
  have z37 : 199 * C.k < 1009 * z := by
    have : 199 * K < 1009 * (z : ℚ) := by linarith
    rw [hKd] at this; exact_mod_cast this
  have la : 361 * C.k < 1009 * x ∧ 1009 * y < 398 * C.k ∧ 1009 * x < 162 * C.k + 1009 * z ∧
      1009 * y < 162 * C.k + 1009 * z := by
    clear * - yx x74 y67 l5
    omega
  obtain ⟨x67, y74, gx, gy⟩ := la
  have L8 := lemma8 oa rG (by rw [ey]; exact y67) (by rw [ey]; exact y74) (by rw [ex]; exact x67)
    (by rw [ex]; exact x74) (by rw [ez]; exact z37) (by rw [ex, ez]; exact gx)
  have L8' := lemma8 ob rI (by rw [ex]; exact x67) (by rw [ex]; exact x74) (by rw [ey]; exact y67)
    (by rw [ey]; exact y74) (by rw [eEF, ez]; exact z37) (by rw [ey, eEF, ez]; exact gy)
  rw [ey, ez, eh] at L8
  rw [ex, eEF, ez, eh'] at L8'
  have qL8 : 810 * K < 1009 * ((y : ℚ) + z + h) := by rw [hKd]; exact_mod_cast L8
  have qL8' : 810 * K < 1009 * ((x : ℚ) + z + h') := by rw [hKd]; exact_mod_cast L8'
  have h15 : D < 37 * K + 2 * Y - w := by linarith
  have h15' : D' < 37 * K + 2 * X - w := by linarith
  -- the allowances
  obtain ⟨K0, hK0⟩ : ∃ v : ℚ, v = max 0 (X - 2 * Y) := ⟨_, rfl⟩
  have k0 : 0 ≤ K0 := hK0 ▸ le_max_left _ _
  have k1 : X - 2 * Y ≤ K0 := hK0 ▸ le_max_right _ _
  have k2 : K0 = 0 ∨ K0 = X - 2 * Y := by
    rw [hK0]; exact max_choice _ _
  obtain ⟨t, ht⟩ : ∃ n, n = 1009 * x + 361 * C.k - 2018 * y := ⟨_, rfl⟩
  have tK : (t : ℚ) = K0 := by
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · have : 1009 * x + 361 * C.k ≤ 2018 * y := by clear * - ht h0; omega
      have : 1009 * (x : ℚ) + 361 * K ≤ 2018 * y := by rw [hKd]; exact_mod_cast this
      rw [hK0, max_eq_left (by linarith), h0, Nat.cast_zero]
    · have : t + 2018 * y = 1009 * x + 361 * C.k := by clear * - ht h0; omega
      have : (t : ℚ) + 2018 * y = 1009 * x + 361 * K := by rw [hKd]; exact_mod_cast this
      have : (0 : ℚ) < t := by exact_mod_cast h0
      rw [hK0, max_eq_right (by linarith)]
      linarith
  obtain ⟨lam1, hlam1⟩ : ∃ n, n = (1009 * x - 1009 * z - 125 * C.k - t + 1008) / 1009 := ⟨_, rfl⟩
  have pos1 : 1009 * z + 125 * C.k + t ≤ 1009 * x := by clear * - ht zw x74 zy l5 y67 yx xy; omega
  have la1 : 1009 * x ≤ 1009 * lam1 + 1009 * z + 125 * C.k + t := by clear * - hlam1 pos1; omega
  have la1' : 1009 * lam1 + 1009 * z + 125 * C.k + t ≤ 1009 * x + 1008 := by clear * - hlam1 pos1; omega
  obtain ⟨lam2, hlam2⟩ : ∃ n, n = (1009 * y - 1009 * z - 125 * C.k + 1008) / 1009 := ⟨_, rfl⟩
  have pos2 : 1009 * z + 125 * C.k ≤ 1009 * y := by clear * - zw x74; omega
  have la2 : 1009 * y ≤ 1009 * lam2 + 1009 * z + 125 * C.k := by clear * - hlam2 pos2; omega
  have la2' : 1009 * lam2 + 1009 * z + 125 * C.k ≤ 1009 * y + 1008 := by clear * - hlam2 pos2; omega
  have tlow : 1009 * x + 361 * C.k ≤ t + 2018 * y := by
    clear * - ht
    omega
  have qlam1 : 37 * K - Y + w - K0 ≤ 1009 * (lam1 : ℚ) := by
    have : 1009 * (x : ℚ) ≤ 1009 * lam1 + 1009 * z + 125 * K + t := by rw [hKd]; exact_mod_cast la1
    rw [tK] at this
    linarith
  have qlam2 : 37 * K - X + w ≤ 1009 * (lam2 : ℚ) := by
    have : 1009 * (y : ℚ) ≤ 1009 * lam2 + 1009 * z + 125 * K := by rw [hKd]; exact_mod_cast la2
    linarith
  -- the three tests
  have u1 : zg + zi + x + pu + lam1 ≤ C.M := by
    clear * - G8 I8 cF hgp hgp' la1' tlow hM1 zy yx
    omega
  have u2 : C.k + x + lam1 + h + gp ≤ 2 * C.M := by
    clear * - hgp hx120 la1' tlow hM1
    omega
  have u3 : y + h + gp ≤ C.M := by
    clear * - hgp hx120 zy yx hM1
    omega
  have u4 : y + a + gp ≤ C.M := by
    clear * - G5 cE hgp yx ylb hM1 zw l5
    omega
  have u5 : zi + zg + y + pv + lam2 ≤ C.M := by
    clear * - I8 G8 cE hgp hgp' la2' hM1 y67 yx
    omega
  have u6 : C.k + y + lam2 + h' + gp' ≤ 2 * C.M := by
    clear * - hgp' hy120 la2' hM1
    omega
  have u7 : x + h' + gp' ≤ C.M := by
    clear * - hgp' hy120 zy x74 y67 hM1
    omega
  have u8 : x + a' + gp' ≤ C.M := by
    clear * - I5 cF hgp' x74 y67 hM1
    omega
  have u9 : zi + j + y + pv + lam2 ≤ C.M := by
    clear * - I8 J5 cE hgp hgp' lub la2' hM1 y67 yx
    omega
  have T1 := test (C := C) g rG rI.mR rI.hF (lam := lam1) (gp := gp) (by rw [ezg]; exact G8)
    (by rw [ezg, ← eEF, ezi, ex, epu]; exact u1) (by rw [ex, eh]; exact u2)
    (by rw [ey, eh]; exact u3) (by rw [ey, ea]; exact u4)
  have T2 := test (C := C) g.swap23 rI rG.mR rG.hF (lam := lam2) (gp := gp')
    (by rw [ezi]; exact I8) (by rw [ezi, eEF, ezg, ey, epv]; exact u5) (by rw [ey, eh']; exact u6)
    (by rw [ex, eh']; exact u7) (by rw [ex, ea']; exact u8)
  have T3 := test (C := C) g.swap23 rI rJ.mR rJ.hF (lam := lam2) (gp := gp')
    (by rw [ezi]; exact I8) (by rw [ezi, eEF, ej, ey, epv]; exact u9) (by rw [ey, eh']; exact u6)
    (by rw [ex, eh']; exact u7) (by rw [ex, ea']; exact u8)
  obtain ⟨W1, gW1, b1, ew1, v1, dl1, nu1, eb1, ed1, dlb1, nv1, vx1, bx1, ewb1, ch1, un1, pv1⟩ := T1
  obtain ⟨W2, gW2, b2, ew2, v2, dl2, nu2, eb2, ed2, dlb2, nv2, vx2, bx2, ewb2, ch2, un2, pv2⟩ := T2
  obtain ⟨W3, -, b3, ew3, v3, dl3, nu3, -, -, dlb3, nv3, vx3, -, -, ch3, un3, pv3⟩ := T3
  rw [eh', ec', ea'] at dlb1
  rw [ex, ez] at vx1
  rw [ex] at bx1
  rw [ey, ex] at ewb1
  rw [ey, ea, eh] at ch1
  rw [ex] at un1
  rw [ec', ex, eh'] at pv1
  rw [eh, ec, ea] at dlb2
  rw [ey, eEF, ez] at vx2
  rw [ey] at bx2
  rw [ex, ey] at ewb2
  rw [ex, ea', eh'] at ch2
  rw [ey] at un2
  rw [ec, ey, eh] at pv2
  rw [eq', ep, eo] at dlb3
  rw [ey, eEF, ez] at vx3
  rw [ex, ea', eh'] at ch3
  rw [ey] at un3
  rw [ep, ey, eq'] at pv3
  -- normalised facts on the three replies `W`
  have vb : ∀ v u : ℕ, v + u + z ≤ C.k → 361 * C.k < 1009 * u → 1009 * (v : ℚ) ≤ 449 * K := by
    intro v u h1 h2
    have : 1009 * v ≤ 449 * C.k := by
      clear * - h1 h2 z37
      omega
    rw [hKd]; exact_mod_cast this
  have v83_1 := vb v1 x vx1 x67
  have v83_2 := vb v2 y vx2 y67
  have v83_3 := vb v3 y vx3 y67
  have qnv1 : 1009 * (nu1 : ℚ) ≤ 1009 * v1 := by exact_mod_cast Nat.mul_le_mul_left 1009 nv1
  have qnv2 : 1009 * (nu2 : ℚ) ≤ 1009 * v2 := by exact_mod_cast Nat.mul_le_mul_left 1009 nv2
  have qnv3 : 1009 * (nu3 : ℚ) ≤ 1009 * v3 := by exact_mod_cast Nat.mul_le_mul_left 1009 nv3
  have qch1 : 2 * (C.M : ℚ) < y + a + 2 * gp + h + b1 + ew1 := by exact_mod_cast ch1
  have qch2 : 2 * (C.M : ℚ) < x + a' + 2 * gp' + h' + b2 + ew2 := by exact_mod_cast ch2
  have qch3 : 2 * (C.M : ℚ) < x + a' + 2 * gp' + h' + b3 + ew3 := by exact_mod_cast ch3
  have qun1 : 2 * (C.M : ℚ) + x + b1 + ew1 + v1 ≤ 3 * K := by rw [hKd]; exact_mod_cast un1
  have qun2 : 2 * (C.M : ℚ) + y + b2 + ew2 + v2 ≤ 3 * K := by rw [hKd]; exact_mod_cast un2
  have qun3 : 2 * (C.M : ℚ) + y + b3 + ew3 + v3 ≤ 3 * K := by rw [hKd]; exact_mod_cast un3
  have vβ1 : 1009 * (v1 : ℚ) < 287 * K + 3 * Y - 2 * X - 2 * w - R := by linarith
  have vβ2 : 1009 * (v2 : ℚ) < 287 * K + 3 * X - 2 * Y - 2 * w - S := by linarith
  have vβ3 : 1009 * (v3 : ℚ) < 287 * K + 3 * X - 2 * Y - 2 * w - S := by linarith
  have P1 := pivot_rat C.k C.M x h' c' dl1 nu1 hM1 pv1
  have P2 := pivot_rat C.k C.M y h c dl2 nu2 hM1 pv2
  have P3 := pivot_rat C.k C.M y q p dl3 nu3 hM1 pv3
  have d1 := delta_rat C.k dl1 h' c' a' lam1 _ dlb1 qlam1
  have d2 := delta_rat C.k dl2 h c a lam2 _ dlb2 qlam2
  have d3 := delta_rat C.k dl3 q p o lam2 _ dlb3 qlam2
  rw [← hKd] at P1 P2 P3 d1 d2 d3
  -- bounds on `m`
  have m1 : 1009 * (h' : ℚ) ≤ 287 * K := by linarith
  have m2 : 1009 * (h : ℚ) ≤ 287 * K := by linarith
  have m3 : 1009 * (q : ℚ) ≤ 287 * K := by
    have : 1009 * (l : ℚ) ≤ Y := by
      rcases ql2 with h0 | h0 <;> linarith
    linarith
  -- (20)
  have R1 := row20 K (1009 * h') (1009 * c') (1009 * a') (1009 * x) (37 * K - Y + w - K0)
    (287 * K + 3 * Y - 2 * X - 2 * w - R) (1009 * dl1) (1009 * nu1) (1009 * v1) K0' m1 v83_1 vβ1 d1
    qnv1 P1
  have R2 := row20 K (1009 * h) (1009 * c) (1009 * a) (1009 * y) (37 * K - X + w)
    (287 * K + 3 * X - 2 * Y - 2 * w - S) (1009 * dl2) (1009 * nu2) (1009 * v2) K0' m2 v83_2 vβ2 d2
    qnv2 P2
  have R3 := row20 K (1009 * q) (1009 * p) (1009 * o) (1009 * y) (37 * K - X + w)
    (287 * K + 3 * X - 2 * Y - 2 * w - S) (1009 * dl3) (1009 * nu3) (1009 * v3) K0' m3 v83_3 vβ3 d3
    qnv3 P3
  have hG : 199 * K + Y < (361 * K + X + Cq) - (287 * K - X - D) ∨
      685 * K < (361 * K + X + Cq) + (287 * K + 3 * X - 2 * Y - 2 * w - S) ∨
      (287 * K - X - D) + (361 * K + D - R) + (37 * K - X + w) <
        324 * K + (287 * K + 3 * X - 2 * Y - 2 * w - S) ∨
      (361 * K + X + Cq) + (361 * K + D - R) + (37 * K - X + w) < 1333 * K / 2 := by
    rcases R2 with r | r | r | r
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (Or.inl (by linarith)))
    · exact Or.inr (Or.inr (Or.inr (by linarith)))
  have hF : 199 * K + Y < 1009 * (p : ℚ) - 1009 * q ∨
      685 * K < 1009 * p + (287 * K + 3 * X - 2 * Y - 2 * w - S) ∨
      1009 * (q : ℚ) + 1009 * o + (37 * K - X + w) <
        324 * K + (287 * K + 3 * X - 2 * Y - 2 * w - S) ∨
      1009 * (p : ℚ) + 1009 * o + (37 * K - X + w) < 1333 * K / 2 := by
    rcases R3 with r | r | r | r
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (Or.inl (by linarith)))
    · exact Or.inr (Or.inr (Or.inr (by linarith)))
  have hI : 199 * K + X < (361 * K + Y + Cq') - (287 * K - Y - D') ∨
      685 * K < (361 * K + Y + Cq') + (287 * K + 3 * Y - 2 * X - 2 * w - R) ∨
      (287 * K - Y - D') + (361 * K + D' - S) + (37 * K - Y + w - K0) <
        324 * K + (287 * K + 3 * Y - 2 * X - 2 * w - R) ∨
      (361 * K + Y + Cq') + (361 * K + D' - S) + (37 * K - Y + w - K0) < 1333 * K / 2 := by
    rcases R1 with r | r | r | r
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (Or.inl (by linarith)))
    · exact Or.inr (Or.inr (Or.inr (by linarith)))
  -- Lemma 9
  obtain ⟨nG4, nI4, XY⟩ := lemma9 K K0 X Y w Cq D R Cq' D' S (1009 * l) (1009 * q) (1009 * p)
    (1009 * o) (1009 * iF) (1009 * j) K0' w0 wY YX h16 X7 C0 C1 D0 R0 C0' C1' D0' DC' S0 h15 h15'
    ql0 l1 ql2 p1 p2 q1 o1 o51 pqo jl h9a h9o h10 qcv3 h14 k0 k1 k2 hG hF hI
  have gap : ∀ P Q : Finset α, P ∈ C.H → Q ∈ C.H → 324 * C.k < 1009 * (P ∩ Q).card →
      y ≤ (P ∩ Q).card := by
    intro P Q hP hQ h60
    have h1 := hc.gap P Q hP hQ h60
    rwa [ey] at h1
  -- Lemma 11: the third test of each of the first two rows fails
  have n1 : 1009 * (c' : ℚ) - 1009 * h' ≤ 1009 * x - 162 * K := by linarith
  have n2 : 1009 * (c : ℚ) - 1009 * h ≤ 1009 * y - 162 * K := by linarith
  have Q1 := row11 K (1009 * h') (1009 * c') (1009 * a') (1009 * x) (37 * K - Y + w - K0) (1009 * dl1)
    (1009 * nu1) (1009 * v1) m1 v83_1 K0' n1 (by linarith) d1 qnv1 P1
  have Q2 := row11 K (1009 * h) (1009 * c) (1009 * a) (1009 * y) (37 * K - X + w) (1009 * dl2)
    (1009 * nu2) (1009 * v2) m2 v83_2 K0' n2 (by linarith) d2 qnv2 P2
  have lam1pos : 0 ≤ 37 * K - Y + w - K0 := by
    rcases k2 with h | h <;> linarith
  have lam2pos : 0 ≤ 37 * K - X + w := by linarith
  have dl1b : 1009 * (dl1 : ℚ) ≤ S - Cq' := by
    rcases d1 with d | d <;> linarith
  have dl2b : 1009 * (dl2 : ℚ) ≤ R - Cq := by
    rcases d2 with d | d <;> linarith
  -- the excess `ε` of the two witnesses
  have s1 : 1009 * (x + b1 + (ew1 + v1)) ≤ 1333 * C.k := by clear * - un1 hM1; omega
  have s2 : 1009 * (y + b2 + (ew2 + v2)) ≤ 1333 * C.k := by clear * - un2 hM1; omega
  obtain ⟨Ee1, hE1⟩ : ∃ n, 1009 * (x + b1 + (ew1 + v1)) + n = 1333 * C.k :=
    ⟨1333 * C.k - 1009 * (x + b1 + (ew1 + v1)), by clear * - s1; omega⟩
  obtain ⟨Ee2, hE2⟩ : ∃ n, 1009 * (y + b2 + (ew2 + v2)) + n = 1333 * C.k :=
    ⟨1333 * C.k - 1009 * (y + b2 + (ew2 + v2)), by clear * - s2; omega⟩
  have qE1 : 1009 * ((x : ℚ) + b1 + (ew1 + v1)) + Ee1 = 1333 * K := by
    rw [hKd]; exact_mod_cast hE1
  have qE2 : 1009 * ((y : ℚ) + b2 + (ew2 + v2)) + Ee2 = 1333 * K := by
    rw [hKd]; exact_mod_cast hE2
  have e1 : (Ee1 : ℚ) < S - R - (37 * K - 4 * Y + 2 * X + 2 * w) := by linarith
  have e2 : (Ee2 : ℚ) < R - S - (37 * K - 4 * X + 2 * Y + 2 * w) := by linarith
  have ewq1 : 1009 * ((ew1 : ℚ) + v1) < 523 * K := by
    rcases ewb1 with h0 | h0
    · rw [h0, Nat.cast_zero]; linarith
    · have : (ew1 : ℚ) + y + C.M ≤ x + K + lam1 := by rw [hKd]; exact_mod_cast h0
      have : 1009 * (lam1 : ℚ) + 1009 * z + 125 * K + t ≤ 1009 * x + 1008 := by
        rw [hKd]; exact_mod_cast la1'
      rw [tK] at this
      linarith
  have ewq2 : 1009 * ((ew2 : ℚ) + v2) < 523 * K := by
    rcases ewb2 with h0 | h0
    · rw [h0, Nat.cast_zero]; linarith
    · have : (ew2 : ℚ) + x + C.M ≤ y + K + lam2 := by rw [hKd]; exact_mod_cast h0
      have : 1009 * (lam2 : ℚ) + 1009 * z + 125 * K ≤ 1009 * y + 1008 := by
        rw [hKd]; exact_mod_cast la2'
      linarith
  have dd1 : 1009 * (ew1 + v1) < 523 * C.k := by
    rw [hKd] at ewq1; exact_mod_cast ewq1
  have dd2 : 1009 * (ew2 + v2) < 523 * C.k := by
    rw [hKd] at ewq2; exact_mod_cast ewq2
  -- Section 9 on the better witness
  by_cases pick : S - R - (37 * K - 4 * Y + 2 * X + 2 * w) ≤ X + Y - 37 * K - 2 * w
  · have f2 : 1009 * x + Ee1 < 412 * C.k := by
      have : 1009 * (x : ℚ) + Ee1 < 412 * K := by linarith
      rw [hKd] at this; exact_mod_cast this
    have fm : 1009 * x + Ee1 + 324 * C.k < 2018 * y := by
      have : 1009 * (x : ℚ) + Ee1 + 324 * K < 2018 * (y:ℚ) := by linarith
      rw [hKd] at this; exact_mod_cast this
    have f3 : 324 * C.k + 3 * Ee1 < 1009 * x := by
      have : 324 * K + 3 * (Ee1 : ℚ) < 1009 * x := by linarith
      rw [hKd] at this; exact_mod_cast this
    exact sec9 C gW1 (x0 := x) (b := b1) (d := ew1 + v1) (Ee := Ee1) (y0 := y) ex eb1 ed1 x67 f2 fm f3
      hE1 bx1 dd1 gap
  · have e2' : (Ee2 : ℚ) < X + Y - 37 * K - 2 * w := by
      rw [not_le] at pick
      linarith
    have f2 : 1009 * y + Ee2 < 412 * C.k := by
      have : 1009 * (y : ℚ) + Ee2 < 412 * K := by linarith
      rw [hKd] at this; exact_mod_cast this
    have fm : 1009 * y + Ee2 + 324 * C.k < 2018 * y := by
      have : 1009 * (y : ℚ) + Ee2 + 324 * K < 2018 * (y:ℚ) := by linarith
      rw [hKd] at this; exact_mod_cast this
    have f3 : 324 * C.k + 3 * Ee2 < 1009 * y := by
      have : 324 * K + 3 * (Ee2 : ℚ) < 1009 * y := by linarith
      rw [hKd] at this; exact_mod_cast this
    exact sec9 C gW2 (x0 := y) (b := b2) (d := ew2 + v2) (Ee := Ee2) (y0 := y) ey eb2 ed2 y67 f2 fm f3
      hE2 bx2 dd2 gap

#print axioms Ctx.contradiction

end Paper156977
