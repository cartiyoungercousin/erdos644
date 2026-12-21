import Nine.Defs

/-!
# The 11-member theorem (short proof by hand)

`A` is split into halves `A₁, A₂`; `B₁` avoids `A₁` and `B₂` avoids `A₂`. A pair hitting `A, B₁, B₂`
lies in `A₁ × B₁` or in `A₂ × B₂`. Each of these is covered by four blocks
(a quarter of `A` together with half of `Bᵢ`), and eight members avoid the eight blocks.
-/

namespace Nine

variable {α : Type*} [DecidableEq α]

/-- A set splits into two parts of size at most `⌈|X|/2⌉`. -/
theorem exists_halves (X : Finset α) :
    ∃ P Q : Finset α, P ⊆ X ∧ Q ⊆ X ∧ (∀ x ∈ X, x ∈ P ∨ x ∈ Q) ∧ (∀ x ∈ Q, x ∉ P) ∧
      2 * P.card ≤ X.card + 1 ∧ 2 * Q.card ≤ X.card + 1 := by
  obtain ⟨P, hP, hc⟩ := Finset.exists_subset_card_eq (s := X) (n := X.card / 2) (by omega)
  refine ⟨P, X \ P, hP, Finset.sdiff_subset, fun x hx => ?_, fun x hx => (Finset.mem_sdiff.1 hx).2,
    by omega, ?_⟩
  · by_cases h : x ∈ P
    · exact Or.inl h
    · exact Or.inr (Finset.mem_sdiff.2 ⟨hx, h⟩)
  · have := Finset.card_sdiff_add_card_eq_card hP
    omega

/-- Four members block every pair in `X × Y` when `|X| ≤ ⌈k/2⌉` and `|Y| ≤ k`. -/
theorem four_blocks {H : Set (Finset α)} {k : ℕ} (hH : ¬ Coverable H (3 * k / 4 + 2))
    (X Y : Finset α) (hX : 2 * X.card ≤ k + 1) (hY : Y.card ≤ k) :
    ∃ L : List (Finset α), L.length = 4 ∧ (∀ E ∈ L, E ∈ H) ∧
      ∀ x ∈ X, ∀ y ∈ Y, ∃ E ∈ L, x ∉ E ∧ y ∉ E := by
  obtain ⟨P, P', -, -, hPc, -, hP1, hP2⟩ := exists_halves X
  obtain ⟨Q, Q', -, -, hQc, -, hQ1, hQ2⟩ := exists_halves Y
  have get : ∀ U V : Finset α, 2 * U.card ≤ X.card + 1 → 2 * V.card ≤ Y.card + 1 →
      ∃ E ∈ H, ∀ x ∈ E, x ∉ U ∪ V := by
    intro U V hU hV
    refine exists_avoiding hH _ ?_
    have := Finset.card_union_le U V
    omega
  obtain ⟨E1, h1, a1⟩ := get P Q hP1 hQ1
  obtain ⟨E2, h2, a2⟩ := get P Q' hP1 hQ2
  obtain ⟨E3, h3, a3⟩ := get P' Q hP2 hQ1
  obtain ⟨E4, h4, a4⟩ := get P' Q' hP2 hQ2
  refine ⟨[E1, E2, E3, E4], rfl, ?_, ?_⟩
  · intro E hE
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hE
    rcases hE with rfl | rfl | rfl | rfl <;> assumption
  · intro x hx y hy
    have fin : ∀ E U V : Finset α, (∀ x ∈ E, x ∉ U ∪ V) → x ∈ U → y ∈ V → x ∉ E ∧ y ∉ E :=
      fun E U V h hu hv => ⟨fun h' => h x h' (Finset.mem_union_left _ hu),
        fun h' => h y h' (Finset.mem_union_right _ hv)⟩
    rcases hPc x hx with hp | hp <;> rcases hQc y hy with hq | hq
    · exact ⟨E1, by simp, fin _ _ _ a1 hp hq⟩
    · exact ⟨E2, by simp, fin _ _ _ a2 hp hq⟩
    · exact ⟨E3, by simp, fin _ _ _ a3 hp hq⟩
    · exact ⟨E4, by simp, fin _ _ _ a4 hp hq⟩

/-- **11-member theorem.** If every member of `H` has `k` points and any 11 members have a
transversal of size at most 2, then `τ(H) ≤ ⌊3k/4⌋ + 2`. -/
theorem eleven {H : Set (Finset α)} {k : ℕ} (hu : IsUniform H k) (hp : HasProp H 11 2) :
    Coverable H (3 * k / 4 + 2) := by
  by_contra hH
  obtain ⟨A, hA, -⟩ := exists_avoiding hH ∅ (by simp)
  have hAk := hu A hA
  obtain ⟨A1, A2, -, -, hAc, -, h1, h2⟩ := exists_halves A
  obtain ⟨B1, hB1, b1⟩ := exists_avoiding hH A1 (by omega)
  obtain ⟨B2, hB2, b2⟩ := exists_avoiding hH A2 (by omega)
  obtain ⟨L1, l1, m1, c1⟩ := four_blocks hH A1 B1 (by omega) (hu B1 hB1).le
  obtain ⟨L2, l2, m2, c2⟩ := four_blocks hH A2 B2 (by omega) (hu B2 hB2).le
  obtain ⟨x, y, hxyA, hxy⟩ := hp.pair A (B1 :: B2 :: (L1 ++ L2)) (by simp [l1, l2]) hA (by
    intro E hE
    simp only [List.mem_cons, List.mem_append] at hE
    rcases hE with rfl | rfl | h | h
    · exact hB1
    · exact hB2
    · exact m1 E h
    · exact m2 E h)
  -- by symmetry one of the two points is in `A`
  have main : ∀ u v : α, u ∈ A → (∀ E ∈ B1 :: B2 :: (L1 ++ L2), u ∈ E ∨ v ∈ E) → False := by
    intro u v hu' h
    rcases hAc u hu' with hu1 | hu2
    · have hv : v ∈ B1 := (h B1 (by simp)).resolve_left fun h' => b1 u h' hu1
      obtain ⟨E, hE, e1, e2⟩ := c1 u hu1 v hv
      exact (h E (by simp [hE])).elim e1 e2
    · have hv : v ∈ B2 := (h B2 (by simp)).resolve_left fun h' => b2 u h' hu2
      obtain ⟨E, hE, e1, e2⟩ := c2 u hu2 v hv
      exact (h E (by simp [hE])).elim e1 e2
  rcases hxyA with h | h
  · exact main x y h hxy
  · exact main y x h fun E hE => (hxy E hE).symm

end Nine
