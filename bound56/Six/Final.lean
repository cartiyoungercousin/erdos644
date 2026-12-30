import Six.Compare
import Six.C4
import Six.C9
import Six.Trace
import Six.Numeric
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# `τ ≤ ⌈5k/6⌉ + 1` for `k`-uniform families with property `(7,2)`

The theorem and its proof are due to L. López Sanz (project direction) and OpenAI Codex (mathematics and
software): "A 5/6 bound for uniform families with property (7,2)", 28 December 2026, repository
`llopez-s/erdos-644-adaptive`, folder `sixth`.  It builds on work of F. Moreno Ruiz, J. Lopez, K. Crick and
Osorio Oviedo cited there.  The Lean text is ours; `Six/Blocks`, `Anchors`, `Lemma3`, `Lemma4*` adapt our port of
Lemmas 1-4 of F. Moreno Ruiz's "A bound of 157/187 for property (7,2)".
Not used: their Lemma "One further query", cut choices 1 and 2, and their certificate.
-/

namespace Six

open Finset

set_option maxHeartbeats 2000000

variable {α : Type*} [DecidableEq α]

/-- pass an inequality of natural numbers to the rationals -/
macro "toQ " h:ident : tactic => `(tactic| (
  first
    | replace $h := (Nat.cast_le (α := ℚ)).2 $h
    | replace $h := (Nat.cast_lt (α := ℚ)).2 $h
  push_cast at $h:ident))

/-- pass a goal between natural numbers to the rationals -/
macro "goalQ" : tactic => `(tactic| (rw [← Nat.cast_le (α := ℚ)]; push_cast))

/-- no counterexample exists -/
theorem Ctx.false (Γ : Ctx α) : False := by
  obtain ⟨B, C', E, hc⟩ := exists_chosen Γ
  obtain ⟨R, W, h, c, g, a, b, V, Y, Z, J, L, q⟩ := exists_conf hc
  obtain ⟨x, ex⟩ : ∃ n, (B ∩ E).card = n := ⟨_, rfl⟩
  obtain ⟨y, ey⟩ : ∃ n, (B ∩ C').card = n := ⟨_, rfl⟩
  obtain ⟨z, ez⟩ : ∃ n, (C' ∩ E).card = n := ⟨_, rfl⟩
  rw [ex, ey, ez] at q
  obtain ⟨n, hn⟩ : ∃ n : ℚ, 6 * n = Γ.k := ⟨Γ.k / 6, by ring⟩
  have hk : (Γ.k : ℚ) = 6 * n := hn.symm
  have hn0 : 0 < n := by
    have : (0 : ℚ) < Γ.k := by exact_mod_cast Γ.hk
    linarith
  have hM1 : (5 * Γ.k + 6 : ℚ) ≤ 6 * Γ.M := by exact_mod_cast Γ.hM1
  have hyx := hc.yx
  have hxy := hc.xy
  have hzw := hc.zw
  have zlo := q.r1.zlo
  have s1 := spec hc hc.g.mA q.m q.eb
  have s2 := spec hc hc.g.mE q.m q.ed
  have s3 := spec hc hc.g.mB q.m q.ecw
  have s4 := spec hc q.r1.m q.m q.erw
  rw [ex, ey, ez] at hzw
  rw [ex, ey] at hyx hxy
  rw [ey] at s1 s2 s3 s4
  have m1 : ((y : ℚ) ≤ x) := by
    have h' := hyx
    toQ h'
    linarith
  have m3 : (2 * (x : ℚ) + y ≤ 7 * n) := by
    have h' := hxy
    toQ h'
    linarith
  have m4 : ((x : ℚ) < z + n) := by
    have h' := zlo
    toQ h'
    linarith
  have m5 : ((z : ℚ) + 3 * n < x + y) := by
    have h' := hzw
    toQ h'
    linarith
  have r2 : ((h : ℚ) + 3 * n < y + c) := by
    have h' := q.r1.hlt
    toQ h'
    linarith
  have r3 : ((x : ℚ) ≤ c) := by
    have h' := q.r1.cx
    toQ h'
    linarith
  have r4 : ((y : ℚ) + z + c ≤ g + 6 * n) := by
    have h' := q.r1.cle
    toQ h'
    linarith
  have r5 : (0 ≤ (g : ℚ)) := Nat.cast_nonneg _
  have r6 : ((x : ℚ) + g ≤ z + n) := by
    have h' := q.r1.gle
    toQ h'
    linarith
  have r8 : ((x : ℚ) + z + a ≤ 6 * n) := by
    have h' := q.r1.ale
    toQ h'
    linarith
  have r9 : ((h : ℚ) + c + a ≤ 6 * n) := by
    have h' := q.r1.sum
    toQ h'
    linarith
  have w2 : ((Y : ℚ) ≤ 2 * n) := by
    have h' := q.Y2
    toQ h'
    linarith
  have w4 : ((x : ℚ) + y + b ≤ Y + 6 * n) := by
    have h' := q.bD
    toQ h'
    linarith
  have w6 : ((x : ℚ) + z + V ≤ 6 * n) := by
    have h' := q.Vv
    toQ h'
    linarith
  have w7 : (0 ≤ (Z : ℚ)) := Nat.cast_nonneg _
  have w8 : ((Z : ℚ) + n ≤ x) := by
    have h' := q.Zx
    toQ h'
    linarith
  have w9 : ((x : ℚ) + b + V + Z < 8 * n) := by
    have h' := q.eps
    toQ h'
    linarith
  have w11 : ((x : ℚ) + z + a + V ≤ J + 6 * n) := by
    have h' := q.Jlo
    toQ h'
    linarith
  have w12 : ((J : ℚ) ≤ a) := by
    have h' := q.Ja
    toQ h'
    linarith
  have w13 : ((J : ℚ) ≤ V) := by
    have h' := q.JV
    toQ h'
    linarith
  have w14 : (0 ≤ (L : ℚ)) := Nat.cast_nonneg _
  have w15 : ((h : ℚ) + c + a + L ≤ 6 * n) := by
    have h' := q.L1
    toQ h'
    linarith
  have w16 : ((b : ℚ) + V + Z + L ≤ 6 * n) := by
    have h' := q.L2
    toQ h'
    linarith
  have gb3 : (2 * (y : ℚ) + b ≤ 7 * n) ∨ (8 * (n : ℚ) < 3 * b) := by
    rcases s1.2.2 with h' | h' <;> toQ h'
    · left; linarith
    · right; linarith
  have gd3 : (2 * (y : ℚ) + V + Z ≤ 7 * n) ∨ (8 * (n : ℚ) < 3 * V + 3 * Z) := by
    rcases s2.2.2 with h' | h' <;> toQ h'
    · left; linarith
    · right; linarith
  have ge3 : (2 * (y : ℚ) + Y + Z ≤ 7 * n) ∨ (8 * (n : ℚ) < 3 * Y + 3 * Z) := by
    rcases s3.2.2 with h' | h' <;> toQ h'
    · left; linarith
    · right; linarith
  have gj2 : (6 * (y : ℚ) + 3 * J + 3 * L ≤ 19 * n) ∨ ((y : ℚ) ≤ J + L) := by
    rcases s4.2.1 with h' | h' <;> toQ h'
    · left; linarith
    · right; linarith
  have c1 : (5 * (n : ℚ) < y + g + a) ∨ (10 * (n : ℚ) < y + h + 2 * g + a + b + Z) := by
    by_contra hcon
    simp only [not_or, not_lt] at hcon
    refine c1 q ?_ ?_ <;> goalQ <;> obtain ⟨o0, o1⟩ := hcon <;> linarith
  have c2 : ((Y : ℚ) + 5 * n < y + g + b + J) ∨ (10 * (n : ℚ) < y + h + g + a + b + Z) ∨ (5 * (n : ℚ) < h + Y + Z) := by
    by_contra hcon
    simp only [not_or, not_lt] at hcon
    refine c2 q ?_ ?_ ?_ <;> goalQ <;> obtain ⟨o0, o1, o2⟩ := hcon <;> linarith
  have c31 : (4 * (n : ℚ) < y + Y) := by
    by_contra hcon
    simp only [not_or, not_lt] at hcon
    refine c3 q ?_ <;> goalQ <;> linarith
  have c4 : (4 * (n : ℚ) < z + V + Z) ∨ ((x : ℚ) + 3 * n < z + V + Y) ∨ ((x : ℚ) + Y + 8 * n < y + 2 * z + b + 2 * V) := by
    by_contra hcon
    simp only [not_or, not_lt] at hcon
    refine c4 q ?_ ?_ ?_ <;> goalQ <;> obtain ⟨o0, o1, o2⟩ := hcon <;> linarith
  have c51 : (4 * (n : ℚ) < z + Y + Z) := by
    by_contra hcon
    simp only [not_or, not_lt] at hcon
    refine c5 q ?_ <;> goalQ <;> linarith
  have c6 : (5 * (n : ℚ) < y + V + Z) ∨ (5 * (n : ℚ) < z + b) ∨ ((x : ℚ) + 3 * n < 2 * Y + 2 * Z) := by
    by_contra hcon
    simp only [not_or, not_lt] at hcon
    refine c6 q ?_ ?_ ?_ <;> goalQ <;> obtain ⟨o0, o1, o2⟩ := hcon <;> linarith
  have c7 : (5 * (n : ℚ) < c + b) ∨ (5 * (n : ℚ) < h + Y + Z) ∨ (5 * (n : ℚ) < y + J + L) ∨ (9 * (n : ℚ) < y + b + Y + Z) := by
    by_contra hcon
    simp only [not_or, not_lt] at hcon
    refine c7 q ?_ ?_ ?_ ?_ <;> goalQ <;> obtain ⟨o0, o1, o2, o3⟩ := hcon <;> linarith
  have c8 : ((Y : ℚ) + 5 * n < y + b + J + L) ∨ (5 * (n : ℚ) < h + Y + Z) ∨ ((Y : ℚ) + 10 * n < y + c + 2 * b + J + L) ∨ (9 * (n : ℚ) < y + 2 * b + Z) := by
    by_contra hcon
    simp only [not_or, not_lt] at hcon
    refine c8 q ?_ ?_ ?_ ?_ <;> goalQ <;> obtain ⟨o0, o1, o2, o3⟩ := hcon <;> linarith
  have c9 : ((Y : ℚ) + 4 * n < 2 * y) ∨ ((b : ℚ) + V + Z < 2 * y) ∨ (9 * (n : ℚ) < x + 3 * y) ∨ ((x : ℚ) + V + Y + Z < 3 * y) ∨ (3 * (y : ℚ) + b + V < z + Y + 6 * n) ∨ ((b : ℚ) + 4 * n < 2 * y + z) ∨ ((V : ℚ) + Z < y) ∨ ((b : ℚ) + V + Z + 8 * n < 2 * x + 4 * y) := by
    by_contra hcon
    simp only [not_or, not_lt] at hcon
    refine c9 q ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> goalQ <;> obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7⟩ := hcon <;> linarith
  -- the third choice of cuts
  obtain ⟨C, hC⟩ : ∃ C : ℚ, C = min ((y : ℚ) - Y) (x + V + Z - 14 / 3 * n) := ⟨_, rfl⟩
  have t1 : (Y + C : ℚ) ≤ y := by have := min_le_left ((y : ℚ) - Y) (x + V + Z - 14 / 3 * n); linarith
  have t2 : (3 * C + 14 * n : ℚ) ≤ 3 * x + 3 * V + 3 * Z := by
    have := min_le_right ((y : ℚ) - Y) (x + V + Z - 14 / 3 * n); linarith
  have tC : (y : ℚ) ≤ Y + C ∨ (3 * x + 3 * V + 3 * Z : ℚ) ≤ 3 * C + 14 * n := by
    rcases min_choice ((y : ℚ) - Y) (x + V + Z - 14 / 3 * n) with h' | h' <;> rw [h'] at hC
    · left; linarith
    · right; linarith
  obtain ⟨G, hG⟩ : ∃ G : ℚ, G = min ((x : ℚ) + b + V + Y + Z + C - 9 * n)
    (x + b + V + Z - 22 / 3 * n) := ⟨_, rfl⟩
  have u1 : (G + 9 * n : ℚ) ≤ x + b + V + Y + Z + C := by
    have := min_le_left ((x : ℚ) + b + V + Y + Z + C - 9 * n) (x + b + V + Z - 22 / 3 * n); linarith
  have u2 : (3 * G + 22 * n : ℚ) ≤ 3 * x + 3 * b + 3 * V + 3 * Z := by
    have := min_le_right ((x : ℚ) + b + V + Y + Z + C - 9 * n) (x + b + V + Z - 22 / 3 * n); linarith
  have tG : (x + b + V + Y + Z + C : ℚ) ≤ G + 9 * n ∨
      (3 * x + 3 * b + 3 * V + 3 * Z : ℚ) ≤ 3 * G + 22 * n := by
    rcases min_choice ((x : ℚ) + b + V + Y + Z + C - 9 * n) (x + b + V + Z - 22 / 3 * n) with
      h' | h' <;> rw [h'] at hG
    · left; linarith
    · right; linarith
  obtain ⟨Th, hT⟩ : ∃ T : ℚ, T = max (y : ℚ) (3 * n + z - y) := ⟨_, rfl⟩
  have v1 : (y : ℚ) ≤ Th := hT ▸ le_max_left _ _
  have v2 : (z + 3 * n : ℚ) ≤ y + Th := by
    have := le_max_right (y : ℚ) (3 * n + z - y); linarith
  have hTh : Th ≤ y ∨ Th ≤ 3 * n + z - y := by
    rcases max_choice (y : ℚ) (3 * n + z - y) with h' | h' <;> rw [h'] at hT
    · left; exact hT.le
    · right; exact hT.le
  have tM : ((C : ℚ) < 0) ∨
      (5 * (n : ℚ) < 3 * C) ∨
      (3 * (b : ℚ) + 3 * C < 5 * n) ∨
      ((G : ℚ) < 0) ∨
      (3 * (x : ℚ) + 3 * V + 3 * Z < 3 * C + 14 * n) ∨
      ((V : ℚ) < 0) ∨
      ((x : ℚ) + z + b + 2 * V + Z < 8 * n) ∨
      (3 * (G : ℚ) + 20 * n < 3 * y + 3 * z + 3 * V + 3 * Z) ∨
      (3 * (x : ℚ) + 3 * b + 6 * G + 16 * n < 6 * y + 3 * z + 6 * V + 3 * Z) ∨
      (3 * (G : ℚ) + 3 * Th + 4 * n < 3 * z + 3 * Z) ∨
      (3 * (x : ℚ) + 3 * b + 3 * G + 3 * Th < 20 * n) ∨
      ((x : ℚ) < 0) ∨
      (2 * (x : ℚ) + z + b + V + C < 8 * n) ∨
      (3 * (Z : ℚ) + 3 * G + 20 * n < 3 * x + 3 * y + 3 * z + 3 * C) ∨
      (3 * (b : ℚ) + 3 * V + 6 * Z + 6 * G + 16 * n < 6 * x + 6 * y + 3 * z + 3 * C) ∨
      (3 * (Z : ℚ) + 3 * G + 3 * Th + 4 * n < 3 * z + 3 * C) ∨
      (3 * (b : ℚ) + 3 * V + 3 * Z + 3 * G + 3 * Th < 20 * n) ∨
      (10 * (n : ℚ) < 3 * z) ∨
      (3 * (b : ℚ) + 3 * V + 3 * C < 3 * z + 4 * n) ∨
      (3 * (x : ℚ) + 3 * b + 3 * Z < 3 * z + 4 * n) ∨
      (3 * (x : ℚ) + 6 * b + 3 * V + 3 * Z + 3 * C < 28 * n) ∨
      (3 * (x : ℚ) + 3 * z + 3 * V < 10 * n) ∨
      (3 * (V : ℚ) + 3 * Z + 3 * G + 10 * n < 3 * x + 3 * y + 3 * C) ∨
      (3 * (z : ℚ) + 6 * V + 3 * Z + 3 * G + 3 * Th < 3 * C + 16 * n) ∨
      (3 * (x : ℚ) + 3 * G + 10 * n < 3 * y + 3 * V + 3 * Z) ∨
      (2 * (G : ℚ) + 10 * n < x + 2 * y + z + V + C) ∨
      (3 * (G : ℚ) + Th + 8 * n < 2 * y + z + 2 * V + Z + C) ∨
      (6 * (x : ℚ) + 3 * z + 3 * G + 3 * Th < 3 * Z + 16 * n) ∨
      ((Z : ℚ) + 3 * G + Th + 8 * n < 2 * x + 2 * y + z + 2 * C) ∨
      (2 * (G : ℚ) + 2 * Th < C + 4 * n) ∨
      ((x : ℚ) + 2 * y + V + Y + Z + C < 11 * n) := by
    by_contra hcon
    simp only [not_or, not_lt] at hcon
    obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, o19, o20, o21, o22, o23, o24, o25, o26, o27, o28, o29, o30⟩ := hcon
    obtain ⟨A, hA⟩ : ∃ A : ℚ, A = 10 / 3 * n - z + Z := ⟨_, rfl⟩
    obtain ⟨v, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10⟩ : ∃ v : ℚ,
        (Z : ℚ) ≤ v ∧ (V + Z + (8 * n - x - b - V - Z) - (z - Z)) / 2 ≤ v ∧ A - x ≤ v ∧
        A - (4 * n - x - (z - Z) - C + 8 / 3 * n - y + G) ≤ v ∧
        A - (A + (Th - 2 * n - C) + G) / 2 ≤ v ∧
        v ≤ V + Z ∧ v ≤ 4 * n - (V + Z) - (z - Z) + 8 / 3 * n - y + G ∧
        v ≤ (A + (Th - 2 * n) + G) / 2 ∧ v ≤ A ∧
        v ≤ A - (x + (8 * n - x - b - V - Z) - (z - Z) - C) / 2 := by
      refine ⟨max (max (Z : ℚ) ((V + Z + (8 * n - x - b - V - Z) - (z - Z)) / 2))
        (max (A - x) (max (A - (4 * n - x - (z - Z) - C + 8 / 3 * n - y + G))
          (A - (A + (Th - 2 * n - C) + G) / 2))),
        (le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _),
        (le_max_left _ _).trans (le_max_right _ _),
        ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _),
        ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _), ?_, ?_, ?_, ?_, ?_⟩ <;>
      refine max_le (max_le ?_ ?_) (max_le ?_ (max_le ?_ ?_)) <;> linarith
    exact trace q (n := n) (ε := 8 * n - b - V - Z - x) (t := 5 / 3 * n - C) (v := v) (w := A - v)
      (e := C) (G := G) (Th := Th) hn rfl (by linarith) (by linarith) l1 l6 (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) hTh
      (Or.inl (by linarith)) (by linarith) (by linarith) (by linarith) (by linarith)
  exact numeric n x y z h c g a b V Y Z J L C G Th hn0 m1 m3 m4 m5 r2 r3 r4 r5 r6 r8 r9 w2 w4 w6 w7 w8 w9 w11 w12 w13 w14 w15 w16 gb3 gd3 ge3 gj2 c1 c2 c31 c4 c51 c6 c7 c8 c9 t1 t2 tC u1 u2 tG v1 v2 tM

/-- **Theorem** (L. López Sanz and OpenAI Codex).  A `k`-uniform family in which any seven members, repetition
allowed, are met by two points has a transversal of at most `⌈5k/6⌉ + 1` points. -/
theorem bound_5_6 (H : Set (Finset α)) (k : ℕ) (hu : Nine.IsUniform H k) (hp : Nine.HasProp H 7 2) :
    Nine.Coverable H (⌈(5 * k : ℚ) / 6⌉₊ + 1) := by
  by_contra hcon
  rcases Nat.eq_zero_or_pos k with hk | hk
  · -- an empty member cannot be met
    refine hcon ⟨∅, by simp, fun A hA => ?_⟩
    obtain ⟨S, -, hS⟩ := hp (fun _ => A) (fun _ => hA)
    have h0 : A = ∅ := card_eq_zero.1 ((hu A hA).trans hk)
    have := hS A ⟨0, rfl⟩
    rw [h0] at this
    simp at this
  · have h1 : (5 * k : ℚ) / 6 ≤ (⌈(5 * k : ℚ) / 6⌉₊ : ℚ) := Nat.le_ceil _
    have h2 : (⌈(5 * k : ℚ) / 6⌉₊ : ℚ) < (5 * k : ℚ) / 6 + 1 := Nat.ceil_lt_add_one (by positivity)
    exact Ctx.false (α := α)
      { H := H, k := k, M := ⌈(5 * k : ℚ) / 6⌉₊ + 1, hk := hk, hu := hu, hp := hp
        hav := fun S hS => Nine.exists_avoiding hcon S hS
        hM1 := by
          have : (5 * k + 6 : ℚ) ≤ 6 * ((⌈(5 * k : ℚ) / 6⌉₊ : ℚ) + 1) := by linarith
          exact_mod_cast this
        hM2 := by
          have : 6 * ((⌈(5 * k : ℚ) / 6⌉₊ : ℚ) + 1) < (5 * k + 12 : ℚ) := by linarith
          exact_mod_cast this }

#print axioms bound_5_6

end Six
