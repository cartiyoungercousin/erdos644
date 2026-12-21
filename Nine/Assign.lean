import Nine.Cert
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto

/-!
# From a checked simplex to labels on actual points

`assign`: greedy filling. If the capacities of the parts of class `c` add up to at least the number
of points of class `c`, the points can be labelled so that no part exceeds its capacity.
`labels`: applied to a checked simplex and barycentric weights `m₀ + m₁ + m₂ + m₃ = k`.
-/

namespace Nine

variable {α : Type*} [DecidableEq α]

theorem sumIf_cons (P : Entry → Bool) (f : Entry → ℕ) (e : Entry) (es : List Entry) :
    sumIf P f (e :: es) = (if P e then f e else 0) + sumIf P f es := rfl

theorem assign (cl : α → ℕ) (cap : Entry → ℕ) : ∀ (es : List Entry) (X : Finset α),
    (∀ c, (X.filter fun x => cl x = c).card ≤ sumIf (fun e => e.c == c) cap es) →
    ∃ f : α → ℕ, (∀ x ∈ X, ∃ e ∈ es, e.c = cl x ∧ e.S = f x) ∧
      ∀ P : ℕ → Bool, (X.filter fun x => P (f x) = true).card ≤ sumIf (fun e => P e.S) cap es
  | [], X, h => by
      have hX : ∀ x, x ∉ X := by
        intro x hx
        have h1 := h (cl x)
        have h2 : 0 < (X.filter fun y => cl y = cl x).card :=
          Finset.card_pos.2 ⟨x, Finset.mem_filter.2 ⟨hx, rfl⟩⟩
        simp only [sumIf] at h1
        omega
      refine ⟨fun _ => 0, fun x hx => (hX x hx).elim, fun P => ?_⟩
      have : (X.filter fun _ => P 0 = true) = ∅ :=
        Finset.eq_empty_of_forall_notMem fun x hx => hX x (Finset.mem_filter.1 hx).1
      simp only [this, Finset.card_empty, Nat.zero_le]
  | e :: es, X, h => by
      obtain ⟨Y, hY, hYc⟩ := Finset.exists_subset_card_eq
        (s := X.filter fun x => cl x = e.c) (n := min (cap e) (X.filter fun x => cl x = e.c).card)
        (Nat.min_le_right _ _)
      have hYcl : ∀ y ∈ Y, cl y = e.c := fun y hy => (Finset.mem_filter.1 (hY hy)).2
      have hYX : Y ⊆ X := fun y hy => (Finset.mem_filter.1 (hY hy)).1
      obtain ⟨g, g1, g2⟩ := assign cl cap es (X \ Y) (by
        intro c
        have h1 := h c
        rw [sumIf_cons] at h1
        by_cases hc : e.c = c
        · subst hc
          simp only [beq_self_eq_true, ite_true] at h1
          have h2 : ((X \ Y).filter fun x => cl x = e.c) = (X.filter fun x => cl x = e.c) \ Y := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_sdiff]
            tauto
          have h3 := Finset.card_sdiff_add_card_eq_card hY
          rw [h2]
          omega
        · have h2 : ((X \ Y).filter fun x => cl x = c).card ≤ (X.filter fun x => cl x = c).card :=
            Finset.card_le_card fun x hx => by
              simp only [Finset.mem_filter, Finset.mem_sdiff] at hx ⊢
              exact ⟨hx.1.1, hx.2⟩
          have h3 : (e.c == c) = false := by simpa using hc
          rw [h3] at h1
          simp only [Bool.false_eq_true, ite_false] at h1
          omega)
      refine ⟨fun x => if x ∈ Y then e.S else g x, fun x hx => ?_, fun P => ?_⟩
      · by_cases hxY : x ∈ Y
        · exact ⟨e, List.mem_cons_self, (hYcl x hxY).symm, by simp [hxY]⟩
        · obtain ⟨e', he', h1, h2⟩ := g1 x (Finset.mem_sdiff.2 ⟨hx, hxY⟩)
          exact ⟨e', List.mem_cons_of_mem _ he', h1, by simp [hxY, h2]⟩
      · rw [sumIf_cons]
        have hg := g2 P
        by_cases hP : P e.S = true
        · have hsub : (X.filter fun x => P (if x ∈ Y then e.S else g x) = true) ⊆
              Y ∪ (X \ Y).filter fun x => P (g x) = true := by
            intro x hx
            simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff] at hx ⊢
            by_cases hxY : x ∈ Y
            · exact Or.inl hxY
            · rw [ite_eq_right hxY] at hx
              exact Or.inr ⟨⟨hx.1, hxY⟩, hx.2⟩
          have h1 := Finset.card_le_card hsub
          have h2 := Finset.card_union_le Y ((X \ Y).filter fun x => P (g x) = true)
          simp only [hP, ite_true]
          omega
        · have hsub : (X.filter fun x => P (if x ∈ Y then e.S else g x) = true) ⊆
              (X \ Y).filter fun x => P (g x) = true := by
            intro x hx
            simp only [Finset.mem_filter, Finset.mem_sdiff] at hx ⊢
            by_cases hxY : x ∈ Y
            · rw [ite_eq_left hxY] at hx
              exact (hP hx.2).elim
            · rw [ite_eq_right hxY] at hx
              exact ⟨⟨hx.1, hxY⟩, hx.2⟩
          have h1 := Finset.card_le_card hsub
          simp only [hP, Bool.false_eq_true, ite_false]
          omega

/-- The weighted mass of a part, in units `1/48`. -/
def wt (m0 m1 m2 m3 : ℕ) (e : Entry) : ℕ := m0 * e.w0 + m1 * e.w1 + m2 * e.w2 + m3 * e.w3

theorem sumIf_wt (P : Entry → Bool) (m0 m1 m2 m3 : ℕ) (es : List Entry) :
    sumIf P (wt m0 m1 m2 m3) es = m0 * sumIf P (fun e => e.w 0) es + m1 * sumIf P (fun e => e.w 1) es
      + m2 * sumIf P (fun e => e.w 2) es + m3 * sumIf P (fun e => e.w 3) es := by
  induction es with
  | nil => simp [sumIf]
  | cons e es ih =>
    simp only [sumIf_cons, ih]
    split
    · simp only [wt, Entry.w]; ring
    · ring

theorem sumIf_round (P : Entry → Bool) (f : Entry → ℕ) (es : List Entry) :
    sumIf P f es ≤ 48 * sumIf P (fun e => f e / 48 + 1) es ∧
    48 * sumIf P (fun e => f e / 48 + 1) es ≤ sumIf P f es + 48 * sumIf P (fun _ => 1) es := by
  induction es with
  | nil => simp [sumIf]
  | cons e es ih =>
    simp only [sumIf_cons]
    split <;> omega

theorem common_bit : ∀ S < 64, ∀ R < 64, S &&& R ≠ 0 →
    ∃ i, i < 6 ∧ S.testBit i = true ∧ R.testBit i = true := by
  have h : ((List.range 64).all fun S => (List.range 64).all fun R => (S &&& R == 0) ||
      (List.range 6).any fun i => S.testBit i && R.testBit i) = true := by decide +kernel
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq, List.any_eq_true,
    Bool.and_eq_true] at h
  intro S hS R hR hne
  exact (h S hS R hR).resolve_left hne

/-- What a checked simplex gives for real points: labels such that complementary classes share a
block, and every block has at most `3k/4 + 18` points. -/
theorem labels {s : Simp} (hs : s.ok = true) (k m0 m1 m2 m3 : ℕ) (hm : m0 + m1 + m2 + m3 = k)
    (X : Finset α) (cl : α → ℕ)
    (hcl : ∀ c, 48 * (X.filter fun x => cl x = c).card ≤
      m0 * cls s.es c 0 + m1 * cls s.es c 1 + m2 * cls s.es c 2 + m3 * cls s.es c 3) :
    ∃ f : α → ℕ, (∀ x ∈ X, ∀ y ∈ X, cl x ||| cl y = 7 →
        ∃ i, i < 6 ∧ (f x).testBit i = true ∧ (f y).testBit i = true) ∧
      ∀ i < 6, (X.filter fun x => (f x).testBit i = true).card ≤ 3 * k / 4 + 18 := by
  simp only [Simp.ok, Bool.and_eq_true, List.all_eq_true, crossOK, Nat.blt_eq, Bool.or_eq_true,
    Bool.not_eq_true', beq_eq_false_iff_ne, countOK, loadOK, Nat.ble_eq] at hs
  obtain ⟨⟨⟨-, hload⟩, h64⟩, hcross⟩ := hs
  obtain ⟨f, f1, f2⟩ := assign cl (fun e => wt m0 m1 m2 m3 e / 48 + 1) s.es X (by
    intro c
    have h1 := hcl c
    have h2 := (sumIf_round (fun e => e.c == c) (wt m0 m1 m2 m3) s.es).1
    rw [sumIf_wt] at h2
    simp only [cls] at h1
    omega)
  refine ⟨f, fun x hx y hy hxy => ?_, fun i hi => ?_⟩
  · obtain ⟨e, he, e1, e2⟩ := f1 x hx
    obtain ⟨g, hg, g1, g2⟩ := f1 y hy
    rw [← e2, ← g2]
    refine common_bit _ (h64 e he) _ (h64 g hg) ?_
    rcases hcross e he g hg with h | h
    · rw [e1, g1] at h
      exact (h hxy).elim
    · exact h
  · have h1 := f2 fun S => S.testBit i
    have h2 := (sumIf_round (fun e => e.S.testBit i) (wt m0 m1 m2 m3) s.es).2
    obtain ⟨h3, h4⟩ := hload i (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
    have a0 := Nat.mul_le_mul_left m0 (h4 0 (by simp))
    have a1 := Nat.mul_le_mul_left m1 (h4 1 (by simp))
    have a2 := Nat.mul_le_mul_left m2 (h4 2 (by simp))
    have a3 := Nat.mul_le_mul_left m3 (h4 3 (by simp))
    rw [sumIf_wt] at h2
    omega

end Nine
