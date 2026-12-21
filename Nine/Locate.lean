import Nine.Check
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Point location

Every triple `(b, y, z)` allowed by the requests lies in a simplex of the certificate, with
nonnegative integer barycentric weights of total `k`.
-/

namespace Nine

/-- `(8b, 8y, 8z)` is the combination of the four vertices of `s` with weights `m₀,…,m₃`. -/
structure Bary (s : Simp) (k b y z m0 m1 m2 m3 : ℕ) : Prop where
  sum : m0 + m1 + m2 + m3 = k
  hb : 8 * b = m0 * (s.b0 + db s.p 0) + m1 * (s.b0 + db s.p 1) + m2 * (s.b0 + db s.p 2)
    + m3 * (s.b0 + db s.p 3)
  hy : 8 * y = m0 * (s.j + dy s.p 0) + m1 * (s.j + dy s.p 1) + m2 * (s.j + dy s.p 2)
    + m3 * (s.j + dy s.p 3)
  hz : 8 * z = m0 * (s.l + dz s.p 0) + m1 * (s.l + dz s.p 1) + m2 * (s.l + dz s.p 2)
    + m3 * (s.l + dz s.p 3)

theorem finish {k b y z b0 j l fb g fz : ℕ} (p m0 m1 m2 m3 : ℕ)
    (hb0 : b0 < 4) (hj : j < 8) (hl : l < 8) (hp : p < 6) (hin : inside b0 j l p = true)
    (eb : 8 * b = k * b0 + fb) (ey : 8 * y = k * j + g) (ez : 8 * z = k * l + fz)
    (hm : m0 + m1 + m2 + m3 = k)
    (h1 : fb = m0 * db p 0 + m1 * db p 1 + m2 * db p 2 + m3 * db p 3)
    (h2 : g = m0 * dy p 0 + m1 * dy p 1 + m2 * dy p 2 + m3 * dy p 3)
    (h3 : fz = m0 * dz p 0 + m1 * dz p 1 + m2 * dz p 2 + m3 * dz p 3) :
    ∃ s ∈ cert, ∃ m0 m1 m2 m3, Bary s k b y z m0 m1 m2 m3 := by
  obtain ⟨s, hs, rfl, rfl, rfl, rfl⟩ := cert_covers hb0 hj hl hp hin
  refine ⟨s, hs, m0, m1, m2, m3, hm, ?_, ?_, ?_⟩
  · rw [eb, h1, ← hm]; ring
  · rw [ey, h2, ← hm]; ring
  · rw [ez, h3, ← hm]; ring

theorem lt_of_mul {k a b : ℕ} (h : k * a < k * b) : a < b := Nat.lt_of_mul_lt_mul_left h

theorem locate {k b y z x : ℕ} (hx : x = if 8 * b < k then 3 else 2)
    (h1 : 2 * b < k) (h2 : 8 * y + 8 * b + x * k < 8 * k) (h3 : 8 * z < (2 + x) * k)
    (h4 : y + z ≤ k) :
    ∃ s ∈ cert, ∃ m0 m1 m2 m3, Bary s k b y z m0 m1 m2 m3 := by
  have hk : 0 < k := by omega
  obtain ⟨b0, fb, eb, hfb⟩ : ∃ b0 fb, 8 * b = k * b0 + fb ∧ fb < k :=
    ⟨8 * b / k, 8 * b % k, (Nat.div_add_mod _ _).symm, Nat.mod_lt _ hk⟩
  obtain ⟨l, fz, ez, hfz⟩ : ∃ l fz, 8 * z = k * l + fz ∧ fz < k :=
    ⟨8 * z / k, 8 * z % k, (Nat.div_add_mod _ _).symm, Nat.mod_lt _ hk⟩
  -- for `y` the remainder is taken in `(0, k]`, except when `y = 0`
  obtain ⟨j, g, ey, hg, hg0⟩ : ∃ j g, 8 * y = k * j + g ∧ g ≤ k ∧ (0 < g ∨ j = 0) := by
    have e := Nat.div_add_mod (8 * y) k
    have hlt := Nat.mod_lt (8 * y) hk
    by_cases hr : 0 < 8 * y % k
    · exact ⟨8 * y / k, 8 * y % k, e.symm, hlt.le, Or.inl hr⟩
    · rcases Nat.eq_zero_or_pos (8 * y / k) with h0 | h0
      · exact ⟨0, 0, by rw [h0] at e; simp at e ⊢; omega, Nat.zero_le _, Or.inr rfl⟩
      · refine ⟨8 * y / k - 1, k, ?_, le_refl _, Or.inl hk⟩
        obtain ⟨q, hq⟩ : ∃ q, 8 * y / k = q + 1 := ⟨8 * y / k - 1, by omega⟩
        rw [hq] at e ⊢
        have : k * (q + 1) = k * q + k := by ring
        simp only [Nat.add_sub_cancel]
        omega
  have hx' : x = x1 b0 := by
    unfold x1
    rw [hx]
    rcases Nat.eq_zero_or_pos b0 with h0 | h0
    · subst h0
      rw [ite_eq_left (by simp at eb; omega), ite_eq_left rfl]
    · have : k * 1 ≤ k * b0 := Nat.mul_le_mul_left k h0
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have hx23 : x = 3 ∨ x = 2 := by rw [hx]; split <;> simp
  have hb0 : b0 < 4 := lt_of_mul (k := k) (by omega)
  have a1 : b0 + j + 1 + x ≤ 8 := by
    have := lt_of_mul (k := k) (a := b0 + j + x) (b := 8) (by
      have : k * (b0 + j + x) = k * b0 + k * j + x * k := by ring
      omega)
    omega
  have a2 : k < fb + g → b0 + j + 2 + x ≤ 8 := by
    intro h
    have := lt_of_mul (k := k) (a := b0 + j + 1 + x) (b := 8) (by
      have : k * (b0 + j + 1 + x) = k * b0 + k * j + k + x * k := by ring
      omega)
    omega
  have a3 : l + 1 ≤ 2 + x := by
    refine lt_of_mul (k := k) ?_
    have : k * (2 + x) = (2 + x) * k := by ring
    omega
  have a4 : j + 1 + l ≤ 8 := by
    rcases hg0 with h | h
    · have := lt_of_mul (k := k) (a := j + l) (b := 8) (by
        have : k * (j + l) = k * j + k * l := by ring
        omega)
      omega
    · omega
  have a5 : k < fz + g → j + 1 + l + 1 ≤ 8 := by
    intro h
    have := lt_of_mul (k := k) (a := j + l + 1) (b := 8) (by
        have : k * (j + l + 1) = k * j + k * l + k := by ring
        omega)
    omega
  have hj : j < 8 := by omega
  have hl : l < 8 := by omega
  rw [hx'] at a1 a2 a3
  by_cases c1 : k < fb + g <;> by_cases c2 : k < fz + g
  · have a2 := a2 c1
    have a5 := a5 c2
    rcases Nat.le_total fz fb with c3 | c3
    · refine finish 1 (k - fb) (fb - fz) (fz - (k - g)) (k - g) hb0 hj hl (by decide) ?_ eb ey ez
        (by omega) ?_ ?_ ?_
      · simp [inside]; omega
      all_goals simp [db, dy, dz]
      all_goals omega
    · refine finish 4 (k - fz) (fz - fb) (fb - (k - g)) (k - g) hb0 hj hl (by decide) ?_ eb ey ez
        (by omega) ?_ ?_ ?_
      · simp [inside]; omega
      all_goals simp [db, dy, dz]
      all_goals omega
  · have a2 := a2 c1
    refine finish 0 (k - fb) (fb - (k - g)) ((k - g) - fz) fz hb0 hj hl (by decide) ?_ eb ey ez
        (by omega) ?_ ?_ ?_
    · simp [inside]; omega
    all_goals simp [db, dy, dz]
    all_goals omega
  · have a5 := a5 c2
    refine finish 5 (k - fz) (fz - (k - g)) ((k - g) - fb) fb hb0 hj hl (by decide) ?_ eb ey ez
        (by omega) ?_ ?_ ?_
    · simp [inside]; omega
    all_goals simp [db, dy, dz]
    all_goals omega
  · rcases Nat.le_total fz fb with c3 | c3
    · refine finish 2 (k - (k - g)) ((k - g) - fb) (fb - fz) fz hb0 hj hl (by decide) ?_ eb ey ez
        (by omega) ?_ ?_ ?_
      · simp [inside]; omega
      all_goals simp [db, dy, dz]
      all_goals omega
    · refine finish 3 (k - (k - g)) ((k - g) - fz) (fz - fb) fb hb0 hj hl (by decide) ?_ eb ey ez
        (by omega) ?_ ?_ ?_
      · simp [inside]; omega
      all_goals simp [db, dy, dz]
      all_goals omega

/-- Class masses of a checked simplex, combined with the barycentric weights. -/
theorem class_sums {s : Simp} (hs : s.ok = true) {k b y z m0 m1 m2 m3 : ℕ}
    (h : Bary s k b y z m0 m1 m2 m3) :
    let M := fun c => m0 * cls s.es c 0 + m1 * cls s.es c 1 + m2 * cls s.es c 2 + m3 * cls s.es c 3
    M 6 = 48 * b ∧ M 5 = 48 * y ∧ M 3 = 48 * z ∧ M 4 + 48 * b + 48 * y = 48 * k ∧
      M 2 + 48 * b + 48 * z = 48 * k ∧ M 1 + 48 * y + 48 * z = 48 * k := by
  intro M
  have hm : ∀ t ∈ [0, 1, 2, 3], massOK s t = true := by
    simp only [Simp.ok, Bool.and_eq_true] at hs
    exact List.all_eq_true.1 hs.1.1.1
  have h0 := hm 0 (by simp)
  have h1 := hm 1 (by simp)
  have h2 := hm 2 (by simp)
  have h3 := hm 3 (by simp)
  simp only [massOK, Bool.and_eq_true, beq_iff_eq] at h0 h1 h2 h3
  obtain ⟨⟨⟨⟨⟨p1, p2⟩, p3⟩, p4⟩, p5⟩, p6⟩ := h0
  obtain ⟨⟨⟨⟨⟨q1, q2⟩, q3⟩, q4⟩, q5⟩, q6⟩ := h1
  obtain ⟨⟨⟨⟨⟨r1, r2⟩, r3⟩, r4⟩, r5⟩, r6⟩ := h2
  obtain ⟨⟨⟨⟨⟨t1, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩ := h3
  have eb := h.hb
  have ey := h.hy
  have ez := h.hz
  have ek := h.sum
  have lin : ∀ u0 u1 u2 u3 v0 v1 v2 v3 w0 w1 w2 w3 V W : ℕ,
      u0 + 6 * v0 + 6 * w0 = 48 → u1 + 6 * v1 + 6 * w1 = 48 → u2 + 6 * v2 + 6 * w2 = 48 →
      u3 + 6 * v3 + 6 * w3 = 48 → 8 * V = m0 * v0 + m1 * v1 + m2 * v2 + m3 * v3 →
      8 * W = m0 * w0 + m1 * w1 + m2 * w2 + m3 * w3 →
      m0 * u0 + m1 * u1 + m2 * u2 + m3 * u3 + 48 * V + 48 * W = 48 * k := by
    intro u0 u1 u2 u3 v0 v1 v2 v3 w0 w1 w2 w3 V W a0 a1 a2 a3 hV hW
    calc _ = m0 * u0 + m1 * u1 + m2 * u2 + m3 * u3 + 6 * (8 * V) + 6 * (8 * W) := by ring
      _ = m0 * (u0 + 6 * v0 + 6 * w0) + m1 * (u1 + 6 * v1 + 6 * w1) + m2 * (u2 + 6 * v2 + 6 * w2)
          + m3 * (u3 + 6 * v3 + 6 * w3) := by rw [hV, hW]; ring
      _ = 48 * k := by rw [a0, a1, a2, a3, ← ek]; ring
  refine ⟨?_, ?_, ?_, lin _ _ _ _ _ _ _ _ _ _ _ _ _ _ p4 q4 r4 t4 eb ey,
    lin _ _ _ _ _ _ _ _ _ _ _ _ _ _ p5 q5 r5 t5 eb ez,
    lin _ _ _ _ _ _ _ _ _ _ _ _ _ _ p6 q6 r6 t6 ey ez⟩
  · calc M 6 = 6 * (8 * b) := by simp only [M]; rw [p1, q1, r1, t1, eb]; ring
      _ = 48 * b := by ring
  · calc M 5 = 6 * (8 * y) := by simp only [M]; rw [p2, q2, r2, t2, ey]; ring
      _ = 48 * y := by ring
  · calc M 3 = 6 * (8 * z) := by simp only [M]; rw [p3, q3, r3, t3, ez]; ring
      _ = 48 * z := by ring

end Nine
