import Six.Reply2

/-!
# The colour test for a good triple and a fourth edge

Part of a formalisation of the bound `τ ≤ ⌈5k/6⌉ + 1` of L. López Sanz (project direction) and OpenAI Codex
(mathematics), "A 5/6 bound for uniform families with property (7,2)", repository
`llopez-s/erdos-644-adaptive`, folder `sixth` (Lemma "colour").  The Lean text is ours.
-/

namespace Six

open Finset

set_option maxHeartbeats 4000000

variable {α : Type*} [DecidableEq α] {Γ : Ctx α}

/-- three supplies, each shared by two demands -/
theorem flow (q1 q2 q3 D1 D2 D3 : ℕ) (h1 : D1 ≤ q2 + q3) (h2 : D2 ≤ q1 + q3) (h3 : D3 ≤ q1 + q2)
    (h12 : D1 + D2 ≤ q1 + q2 + q3) (h13 : D1 + D3 ≤ q1 + q2 + q3) (h23 : D2 + D3 ≤ q1 + q2 + q3)
    (h : D1 + D2 + D3 ≤ q1 + q2 + q3) :
    ∃ e1 e2 e3 : ℕ, e1 ≤ q1 ∧ e2 ≤ q2 ∧ e3 ≤ q3 ∧ D1 + e2 ≤ q2 + e3 ∧ D2 + e3 ≤ q3 + e1 ∧
      D3 + e1 ≤ q1 + e2 := by
  obtain ⟨e1, he1⟩ : ∃ e, e = min D2 (min q1 (q1 + q2 - D3)) := ⟨_, rfl⟩
  obtain ⟨n2, hn2⟩ : ∃ e, e = D2 - e1 := ⟨_, rfl⟩
  obtain ⟨n3, hn3⟩ : ∃ e, e = D3 - (q1 - e1) := ⟨_, rfl⟩
  refine ⟨e1, n3, q3 - n2, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- a part of `Q` whose signed size (points outside `H` minus points of `H`) is prescribed -/
theorem signed (Q H : Finset α) (e : ℕ) (he : e ≤ Q.card) :
    ∃ F ⊆ Q, ((F \ H).card : ℤ) - (F ∩ H).card = e - (Q ∩ H).card ∧
      (((Q \ F) \ H).card : ℤ) - ((Q \ F) ∩ H).card = Q.card - e - (Q ∩ H).card := by
  have h1 := card_sdiff_add_card_inter Q H
  rcases le_total (Q ∩ H).card e with h | h
  · obtain ⟨F, a1, a2⟩ := exists_subset_card_eq (s := Q \ H) (n := e - (Q ∩ H).card) (by omega)
    have b1 : F \ H = F := by
      ext u; have := @a1 u; simp only [mem_sdiff] at *; tauto
    have b2 : F ∩ H = ∅ := by
      ext u; have := @a1 u; simp only [mem_sdiff, mem_inter, notMem_empty] at *; tauto
    have b3 : (Q \ F) \ H = (Q \ H) \ F := by
      ext u; simp only [mem_sdiff]; tauto
    have b4 : (Q \ F) ∩ H = Q ∩ H := by
      ext u; have := @a1 u; simp only [mem_sdiff, mem_inter] at *; tauto
    have c := card_sdiff_add_card_eq_card a1
    refine ⟨F, a1.trans sdiff_subset, ?_, ?_⟩
    · rw [b1, b2, card_empty]; omega
    · rw [b3, b4]; omega
  · obtain ⟨F, a1, a2⟩ := exists_subset_card_eq (s := Q ∩ H) (n := (Q ∩ H).card - e) (by omega)
    have b1 : F \ H = ∅ := by
      ext u; have := @a1 u; simp only [mem_sdiff, mem_inter, notMem_empty] at *; tauto
    have b2 : F ∩ H = F := by
      ext u; have := @a1 u; simp only [mem_inter] at *; tauto
    have b3 : (Q \ F) \ H = Q \ H := by
      ext u; have := @a1 u; simp only [mem_sdiff, mem_inter] at *; tauto
    have b4 : (Q \ F) ∩ H = (Q ∩ H) \ F := by
      ext u; simp only [mem_sdiff, mem_inter]; tauto
    have c := card_sdiff_add_card_eq_card a1
    refine ⟨F, a1.trans inter_subset_left, ?_, ?_⟩
    · rw [b1, b2, card_empty]; omega
    · rw [b3, b4]; omega

/-- three colour classes whose signed sizes are at least `ζ` give three blocks -/
theorem colour_finish {A1 A2 A3 H : Finset α} (g : Good Γ A1 A2 A3) (hH : H ∈ Γ.H)
    (C1 C2 C3 : Finset α)
    (hcol : ∀ u v, (u ∈ A1 ∨ v ∈ A1) → (u ∈ A2 ∨ v ∈ A2) → (u ∈ A3 ∨ v ∈ A3) →
      (u ∈ C1 ∧ (v ∈ C2 ∨ v ∈ C3)) ∨ (u ∈ C2 ∧ (v ∈ C1 ∨ v ∈ C3)) ∨ (u ∈ C3 ∧ (v ∈ C1 ∨ v ∈ C2)))
    (ζ : ℤ) (htot : (C1.card + C2.card + C3.card : ℤ) = 2 * Γ.M + ζ)
    (h1 : ζ ≤ ((C1 \ H).card : ℤ) - (C1 ∩ H).card) (h2 : ζ ≤ ((C2 \ H).card : ℤ) - (C2 ∩ H).card)
    (h3 : ζ ≤ ((C3 \ H).card : ℤ) - (C3 ∩ H).card)
    (l1 : 0 ≤ ζ + C1.card) (l2 : 0 ≤ ζ + C2.card) (l3 : 0 ≤ ζ + C3.card) : False := by
  have e1 := card_sdiff_add_card_inter C1 H
  have e2 := card_sdiff_add_card_inter C2 H
  have e3 := card_sdiff_add_card_inter C3 H
  have pick : ∀ C : Finset α, ζ ≤ ((C \ H).card : ℤ) - (C ∩ H).card → 0 ≤ ζ + C.card →
      ∃ N ⊆ C \ H, ∃ n u : ℕ, N.card = n ∧ ((C \ H) \ N).card = u ∧ u + n = (C \ H).card ∧
        (ζ = ((C \ H).card : ℤ) - (C ∩ H).card - 2 * n ∨
          ζ + 1 = ((C \ H).card : ℤ) - (C ∩ H).card - 2 * n) := by
    intro C hC lC
    have e := card_sdiff_add_card_inter C H
    obtain ⟨n, hn⟩ : ∃ n : ℕ, (ζ = ((C \ H).card : ℤ) - (C ∩ H).card - 2 * n ∨
          ζ + 1 = ((C \ H).card : ℤ) - (C ∩ H).card - 2 * n) :=
      ⟨((((C \ H).card : ℤ) - (C ∩ H).card - ζ) / 2).toNat, by omega⟩
    obtain ⟨N, a1, a2⟩ := exists_subset_card_eq (s := C \ H) (n := n) (by omega)
    have := card_sdiff_add_card_eq_card a1
    exact ⟨N, a1, n, _, a2, rfl, by omega, hn⟩
  obtain ⟨N1, s1, n1, u1, a1, b1, c1, d1⟩ := pick C1 h1 l1
  obtain ⟨N2, s2, n2, u2, a2, b2, c2, d2⟩ := pick C2 h2 l2
  obtain ⟨N3, s3, n3, u3, a3, b3, c3, d3⟩ := pick C3 h3 l3
  have ub : ∀ P Q R S T : Finset α, (P ∪ (Q ∪ R) ∪ (S ∪ T)).card ≤
      P.card + Q.card + R.card + S.card + T.card := by
    intro P Q R S T
    have := card_union_le (P ∪ (Q ∪ R)) (S ∪ T)
    have := card_union_le P (Q ∪ R)
    have := card_union_le Q R
    have := card_union_le S T
    omega
  have v1 := ub ((C1 \ H) \ N1) (C2 ∩ H) (C3 ∩ H) N2 N3
  have v2 := ub ((C2 \ H) \ N2) (C1 ∩ H) (C3 ∩ H) N1 N3
  have v3 := ub ((C3 \ H) \ N3) (C1 ∩ H) (C2 ∩ H) N1 N2
  refine Γ.cover [A1, A2, A3, H] [((C1 \ H) \ N1) ∪ ((C2 ∩ H) ∪ (C3 ∩ H)) ∪ (N2 ∪ N3),
    ((C2 \ H) \ N2) ∪ ((C1 ∩ H) ∪ (C3 ∩ H)) ∪ (N1 ∪ N3),
    ((C3 \ H) \ N3) ∪ ((C1 ∩ H) ∪ (C2 ∩ H)) ∪ (N1 ∪ N2)] (by simp) (by simp)
    (by simp [g.mA, g.mB, g.mE, hH]) (fun S hS => ?_) (fun u v hh => ?_)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
    clear hcol pick ub l1 l2 l3 h1 h2 h3 s1 s2 s3
    rcases hS with rfl | rfl | rfl
    · refine v1.trans ?_; clear v1 v2 v3; omega
    · refine v2.trans ?_; clear v1 v2 v3; omega
    · refine v3.trans ?_; clear v1 v2 v3; omega
  · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hh
    obtain ⟨t1, t2, t3, t4⟩ := hh
    have := hcol u v t1 t2 t3
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      mem_union, mem_sdiff, mem_inter]
    clear hcol pick ub l1 l2 l3 h1 h2 h3 s1 s2 s3 v1 v2 v3 t1 t2 t3
    rcases t4 with t4 | t4 <;> rcases this with ⟨r, r' | r'⟩ | ⟨r, r' | r'⟩ | ⟨r, r' | r'⟩ <;>
      simp only [t4, r, r', and_true, true_and, not_true, and_false, false_and, false_or, true_or,
        or_true] <;> grind

/-- **Colour test.** `pᵢ` is the size of the double opposite to `Aᵢ`, `hᵢ`, `aᵢ` the numbers of points
of `H` in that double and in the private part of `Aᵢ`. -/
theorem colour {A1 A2 A3 H : Finset α} (g : Good Γ A1 A2 A3) (hH : H ∈ Γ.H) (hMk : Γ.M ≤ Γ.k)
    {p1 p2 p3 h1 h2 h3 a1 a2 a3 : ℕ} (ep1 : (A2 ∩ A3).card = p1) (ep2 : (A1 ∩ A3).card = p2)
    (ep3 : (A1 ∩ A2).card = p3) (eh1 : (A2 ∩ A3 ∩ H).card = h1) (eh2 : (A1 ∩ A3 ∩ H).card = h2)
    (eh3 : (A1 ∩ A2 ∩ H).card = h3) (ea1 : ((A1 \ (A2 ∪ A3)) ∩ H).card = a1)
    (ea2 : ((A2 \ (A1 ∪ A3)) ∩ H).card = a2) (ea3 : ((A3 \ (A1 ∪ A2)) ∩ H).card = a3)
    (hs : h1 + h2 + h3 + a1 + a2 + a3 + 3 * Γ.k ≤ 3 * Γ.M + p1 + p2 + p3)
    (k1 : 2 * h1 + a2 + a3 + Γ.k ≤ 2 * Γ.M) (k2 : 2 * h2 + a1 + a3 + Γ.k ≤ 2 * Γ.M)
    (k3 : 2 * h3 + a1 + a2 + Γ.k ≤ 2 * Γ.M)
    (m1 : 2 * h2 + 2 * h3 + 2 * a1 + a2 + a3 + 3 * Γ.k ≤ 4 * Γ.M + p2 + p3)
    (m2 : 2 * h1 + 2 * h3 + 2 * a2 + a1 + a3 + 3 * Γ.k ≤ 4 * Γ.M + p1 + p3)
    (m3 : 2 * h1 + 2 * h2 + 2 * a3 + a1 + a2 + 3 * Γ.k ≤ 4 * Γ.M + p1 + p2) : False := by
  have hM1 := Γ.hM1
  obtain ⟨c1, c2, c3⟩ := g.cards
  rw [ep2, ep3] at c1
  rw [ep1, ep3] at c2
  rw [ep1, ep2] at c3
  have e0 := g.e
  obtain ⟨q1, eq1⟩ : ∃ n, (A1 \ (A2 ∪ A3)).card = n := ⟨_, rfl⟩
  obtain ⟨q2, eq2⟩ : ∃ n, (A2 \ (A1 ∪ A3)).card = n := ⟨_, rfl⟩
  obtain ⟨q3, eq3⟩ : ∃ n, (A3 \ (A1 ∪ A2)).card = n := ⟨_, rfl⟩
  rw [eq1] at c1
  rw [eq2] at c2
  rw [eq3] at c3
  have r1 := card_sdiff_add_card_inter (A2 ∩ A3) H
  have r2 := card_sdiff_add_card_inter (A1 ∩ A3) H
  have r3 := card_sdiff_add_card_inter (A1 ∩ A2) H
  rw [ep1, eh1] at r1
  rw [ep2, eh2] at r2
  rw [ep3, eh3] at r3
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℤ, ζ = 3 * Γ.k - p1 - p2 - p3 - 2 * Γ.M := ⟨_, rfl⟩
  obtain ⟨e1, e2, e3, l1, l2, l3, f1, f2, f3⟩ := flow q1 q2 q3
    (ζ + 2 * h1 + a2 + a3 - p1).toNat (ζ + 2 * h2 + a1 + a3 - p2).toNat
    (ζ + 2 * h3 + a1 + a2 - p3).toNat (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)
  replace f1 : ζ + 2 * h1 + a2 + a3 - p1 + e2 ≤ q2 + e3 := by clear * - f1; omega
  replace f2 : ζ + 2 * h2 + a1 + a3 - p2 + e3 ≤ q3 + e1 := by clear * - f2; omega
  replace f3 : ζ + 2 * h3 + a1 + a2 - p3 + e1 ≤ q1 + e2 := by clear * - f3; omega
  obtain ⟨E1, s1, t1, t1'⟩ := signed (A1 \ (A2 ∪ A3)) H e1 (by omega)
  obtain ⟨E2, s2, t2, t2'⟩ := signed (A2 \ (A1 ∪ A3)) H e2 (by omega)
  obtain ⟨E3, s3, t3, t3'⟩ := signed (A3 \ (A1 ∪ A2)) H e3 (by omega)
  rw [ea1] at t1 t1'
  rw [ea2] at t2 t2'
  rw [ea3] at t3 t3'
  rw [eq1] at t1'
  rw [eq2] at t2'
  rw [eq3] at t3'
  have s1' : ∀ u ∈ E1, u ∈ A1 ∧ u ∉ A2 ∧ u ∉ A3 := fun u hu => by
    have := s1 hu; simp only [mem_sdiff, mem_union, not_or] at this; exact this
  have s2' : ∀ u ∈ E2, u ∈ A2 ∧ u ∉ A1 ∧ u ∉ A3 := fun u hu => by
    have := s2 hu; simp only [mem_sdiff, mem_union, not_or] at this; exact this
  have s3' : ∀ u ∈ E3, u ∈ A3 ∧ u ∉ A1 ∧ u ∉ A2 := fun u hu => by
    have := s3 hu; simp only [mem_sdiff, mem_union, not_or] at this; exact this
  -- the three classes
  have three : ∀ P Q R : Finset α, (∀ u ∈ P, u ∉ Q ∧ u ∉ R) → (∀ u ∈ Q, u ∉ R) →
      (P ∪ Q ∪ R).card = P.card + Q.card + R.card ∧
      ((P ∪ Q ∪ R) \ H).card = (P \ H).card + (Q \ H).card + (R \ H).card ∧
      ((P ∪ Q ∪ R) ∩ H).card = (P ∩ H).card + (Q ∩ H).card + (R ∩ H).card := by
    intro P Q R h h'
    have w1 := pwe [P ∪ Q ∪ R] [P, Q, R] (by
      intro u; have := h u; have := h' u; revert u; pws)
    have w2 := pwe [(P ∪ Q ∪ R) \ H] [P \ H, Q \ H, R \ H] (by
      intro u; have := h u; have := h' u; revert u; pws)
    have w3 := pwe [(P ∪ Q ∪ R) ∩ H] [P ∩ H, Q ∩ H, R ∩ H] (by
      intro u; have := h u; have := h' u; revert u; pws)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at w1 w2 w3
    omega
  have d1 := three (A2 ∩ A3) ((A2 \ (A1 ∪ A3)) \ E2) E3
    (fun u hu => by have := s3' u; simp only [mem_inter, mem_sdiff, mem_union] at hu ⊢; tauto)
    (fun u hu => by have := s3' u; simp only [mem_inter, mem_sdiff, mem_union] at hu ⊢; tauto)
  have d2 := three (A1 ∩ A3) ((A3 \ (A1 ∪ A2)) \ E3) E1
    (fun u hu => by have := s1' u; simp only [mem_inter, mem_sdiff, mem_union] at hu ⊢; tauto)
    (fun u hu => by have := s1' u; simp only [mem_inter, mem_sdiff, mem_union] at hu ⊢; tauto)
  have d3 := three (A1 ∩ A2) ((A1 \ (A2 ∪ A3)) \ E1) E2
    (fun u hu => by have := s2' u; simp only [mem_inter, mem_sdiff, mem_union] at hu ⊢; tauto)
    (fun u hu => by have := s2' u; simp only [mem_inter, mem_sdiff, mem_union] at hu ⊢; tauto)
  have w1 := card_sdiff_add_card_eq_card s1
  have w2 := card_sdiff_add_card_eq_card s2
  have w3 := card_sdiff_add_card_eq_card s3
  rw [ep1, eh1] at d1
  rw [ep2, eh2] at d2
  rw [ep3, eh3] at d3
  rw [eq1] at w1
  rw [eq2] at w2
  rw [eq3] at w3
  obtain ⟨d11, d12, d13⟩ := d1
  obtain ⟨d21, d22, d23⟩ := d2
  obtain ⟨d31, d32, d33⟩ := d3
  refine colour_finish g hH ((A2 ∩ A3) ∪ ((A2 \ (A1 ∪ A3)) \ E2) ∪ E3)
    ((A1 ∩ A3) ∪ ((A3 \ (A1 ∪ A2)) \ E3) ∪ E1) ((A1 ∩ A2) ∪ ((A1 \ (A2 ∪ A3)) \ E1) ∪ E2)
    (fun u v x1 x2 x3 => ?_) ζ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have := e0 u; have := e0 v; have := s1' u; have := s1' v; have := s2' u; have := s2' v
    have := s3' u; have := s3' v
    clear three s1 s2 s3 s1' s2' s3' e0
    simp only [mem_union, mem_inter, mem_sdiff]
    grind
  all_goals clear three s1 s2 s3 s1' s2' s3' e0
  all_goals
    zify at c1 c2 c3 w1 w2 w3 r1 r2 r3 hMk hM1
  · rw [d11, d21, d31]; push_cast; linarith
  · rw [d12, d13]; push_cast; linarith
  · rw [d22, d23]; push_cast; linarith
  · rw [d32, d33]; push_cast; linarith
  · rw [d11]; push_cast; linarith
  · rw [d21]; push_cast; linarith
  · rw [d31]; push_cast; linarith

end Six
