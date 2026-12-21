import Nine.Defs
import Nine.Assign
import Nine.Locate

/-!
# The 9-member theorem

If every member of `H` has `k` points and any 9 members have a transversal of size at most 2,
then `τ(H) ≤ ⌊3k/4⌋ + 18`.
-/

namespace Nine

variable {α : Type*} [DecidableEq α]

/-- The class of a point: `4·[x∈A] + 2·[x∈B] + [x∈C]`. -/
def code (A B C : Finset α) (x : α) : ℕ :=
  (if x ∈ A then 4 else 0) + (if x ∈ B then 2 else 0) + (if x ∈ C then 1 else 0)

theorem code_or (A B C : Finset α) (x y : α) (h1 : x ∈ A ∨ y ∈ A) (h2 : x ∈ B ∨ y ∈ B)
    (h3 : x ∈ C ∨ y ∈ C) : code A B C x ||| code A B C y = 7 := by
  unfold code
  by_cases a1 : x ∈ A <;> by_cases a2 : y ∈ A <;> by_cases b1 : x ∈ B <;> by_cases b2 : y ∈ B <;>
    by_cases c1 : x ∈ C <;> by_cases c2 : y ∈ C <;> simp_all

/-- The six class sizes, for three `k`-sets with empty common intersection. -/
theorem class_cards {A B C : Finset α} {k : ℕ} (hA : A.card = k) (hB : B.card = k)
    (hC : C.card = k) (h0 : ∀ x, x ∈ A → x ∈ B → x ∉ C) :
    let N := fun c => ((A ∪ B ∪ C).filter fun x => code A B C x = c).card
    N 6 = (A ∩ B).card ∧ N 5 = (A ∩ C).card ∧ N 3 = ((B \ A) ∩ C).card ∧
      N 4 + (A ∩ B).card + (A ∩ C).card = k ∧ N 2 + (A ∩ B).card + ((B \ A) ∩ C).card = k ∧
      N 1 + (A ∩ C).card + ((B \ A) ∩ C).card = k ∧
      ∀ c, c = 0 ∨ 7 ≤ c → N c = 0 := by
  intro N
  have e6 : ((A ∪ B ∪ C).filter fun x => code A B C x = 6) = A ∩ B := by
    ext x; have := h0 x
    by_cases a : x ∈ A <;> by_cases b : x ∈ B <;> by_cases c : x ∈ C <;> simp_all [code]
  have e5 : ((A ∪ B ∪ C).filter fun x => code A B C x = 5) = A ∩ C := by
    ext x; have := h0 x
    by_cases a : x ∈ A <;> by_cases b : x ∈ B <;> by_cases c : x ∈ C <;> simp_all [code]
  have e3 : ((A ∪ B ∪ C).filter fun x => code A B C x = 3) = (B \ A) ∩ C := by
    ext x; have := h0 x
    by_cases a : x ∈ A <;> by_cases b : x ∈ B <;> by_cases c : x ∈ C <;> simp_all [code]
  have e4 : ((A ∪ B ∪ C).filter fun x => code A B C x = 4) = (A \ B) \ C := by
    ext x; have := h0 x
    by_cases a : x ∈ A <;> by_cases b : x ∈ B <;> by_cases c : x ∈ C <;> simp_all [code]
  have e2 : ((A ∪ B ∪ C).filter fun x => code A B C x = 2) = (B \ A) \ C := by
    ext x; have := h0 x
    by_cases a : x ∈ A <;> by_cases b : x ∈ B <;> by_cases c : x ∈ C <;> simp_all [code]
  have e1 : ((A ∪ B ∪ C).filter fun x => code A B C x = 1) = (C \ A) \ B := by
    ext x; have := h0 x
    by_cases a : x ∈ A <;> by_cases b : x ∈ B <;> by_cases c : x ∈ C <;> simp_all [code]
  have i1 : (A \ B) ∩ C = A ∩ C := by
    ext x; have := h0 x
    by_cases a : x ∈ A <;> by_cases b : x ∈ B <;> by_cases c : x ∈ C <;> simp_all
  have i2 : (C \ A) ∩ B = (B \ A) ∩ C := by
    ext x
    by_cases a : x ∈ A <;> by_cases b : x ∈ B <;> by_cases c : x ∈ C <;> simp_all
  have s1 := Finset.card_sdiff_add_card_inter A B
  have s2 := Finset.card_sdiff_add_card_inter (A \ B) C
  have s3 := Finset.card_sdiff_add_card_inter B A
  have s4 := Finset.card_sdiff_add_card_inter (B \ A) C
  have s5 := Finset.card_sdiff_add_card_inter C A
  have s6 := Finset.card_sdiff_add_card_inter (C \ A) B
  rw [i1] at s2
  rw [i2] at s6
  rw [Finset.inter_comm B A] at s3
  rw [Finset.inter_comm C A] at s5
  refine ⟨congrArg Finset.card e6, congrArg Finset.card e5, congrArg Finset.card e3, ?_, ?_, ?_, ?_⟩
  · simp only [N, e4]; omega
  · simp only [N, e2]; omega
  · simp only [N, e1]; omega
  · intro c hc
    refine Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun x hx => ?_)
    have h := h0 x
    obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 hx
    simp only [Finset.mem_union] at hx1
    by_cases a : x ∈ A <;> by_cases b : x ∈ B <;> by_cases d : x ∈ C <;>
      simp [code, a, b, d] at hx1 hx2 h <;> omega

/-- **9-member theorem.** Let `H` be a family (of any cardinality) of `k`-element sets in which any
9 members, repetition allowed, have a transversal of size at most 2. Then `τ(H) ≤ ⌊3k/4⌋ + 18`. -/
theorem nine {H : Set (Finset α)} {k : ℕ} (hu : IsUniform H k) (hp : HasProp H 9 2) :
    Coverable H (3 * k / 4 + 18) := by
  by_contra hH
  -- first member
  obtain ⟨A, hA, -⟩ := exists_avoiding hH ∅ (by simp)
  have hAk := hu A hA
  have hk : 0 < k := by
    obtain ⟨x, y, h, -⟩ := hp.pair A [] (by simp) hA (by simp)
    rw [← hAk]
    exact Finset.card_pos.2 (h.elim (fun h => ⟨x, h⟩) fun h => ⟨y, h⟩)
  -- second member: avoids more than half of `A`
  obtain ⟨A1, hA1, cA1⟩ := Finset.exists_subset_card_eq (s := A) (n := k / 2 + 1) (by omega)
  obtain ⟨B, hB, bB⟩ := exists_avoiding hH A1 (by omega)
  have hBk := hu B hB
  have hb : 2 * (A ∩ B).card < k := by
    have h1 : A ∩ B ⊆ A \ A1 := fun x hx => by
      obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hx
      exact Finset.mem_sdiff.2 ⟨h1, bB x h2⟩
    have h2 := Finset.card_le_card h1
    have h3 := Finset.card_sdiff_add_card_eq_card hA1
    omega
  -- third member
  obtain ⟨x, hx⟩ : ∃ x, x = if 8 * (A ∩ B).card < k then 3 else 2 := ⟨_, rfl⟩
  obtain ⟨x', hx23⟩ : ∃ x', (x = 3 ∧ x' = 3 ∧ 8 * (A ∩ B).card < k) ∨ (x = 2 ∧ x' = 4) := by
    rw [hx]; split
    · next h => exact ⟨3, Or.inl ⟨rfl, rfl, h⟩⟩
    · exact ⟨4, Or.inr ⟨rfl, rfl⟩⟩
  have s1 := Finset.card_sdiff_add_card_inter A B
  have s3 := Finset.card_sdiff_add_card_inter B A
  rw [Finset.inter_comm B A] at s3
  obtain ⟨X1, hX1, cX1⟩ := Finset.exists_subset_card_eq (s := A \ B)
    (n := min (x * k / 8 + 1) (A \ B).card) (Nat.min_le_right _ _)
  obtain ⟨X3, hX3, cX3⟩ := Finset.exists_subset_card_eq (s := B \ A)
    (n := min ((x' * k - 8 * (A ∩ B).card) / 8 + 1) (B \ A).card) (Nat.min_le_right _ _)
  obtain ⟨C, hC, bC⟩ := exists_avoiding hH ((A ∩ B) ∪ X1 ∪ X3) (by
    have h1 := Finset.card_union_le ((A ∩ B) ∪ X1) X3
    have h2 := Finset.card_union_le (A ∩ B) X1
    rcases hx23 with ⟨h, h', h8⟩ | ⟨h, h'⟩ <;> subst h <;> subst h' <;> omega)
  have hCk := hu C hC
  have bC' : ∀ u ∈ C, u ∉ A ∩ B ∧ u ∉ X1 ∧ u ∉ X3 := by
    intro u hu
    have := bC u hu
    simp only [Finset.mem_union, not_or] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  have h0 : ∀ u, u ∈ A → u ∈ B → u ∉ C := fun u h1 h2 h3 =>
    (bC' u h3).1 (Finset.mem_inter.2 ⟨h1, h2⟩)
  have hy : (A ∩ C).card + X1.card ≤ (A \ B).card := by
    have h1 : A ∩ C ⊆ (A \ B) \ X1 := fun u hu => by
      obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hu
      exact Finset.mem_sdiff.2 ⟨Finset.mem_sdiff.2 ⟨h1, fun h => h0 u h1 h h2⟩, (bC' u h2).2.1⟩
    have h2 := Finset.card_le_card h1
    have h3 := Finset.card_sdiff_add_card_eq_card hX1
    omega
  have hz : ((B \ A) ∩ C).card + X3.card ≤ (B \ A).card := by
    have h1 : (B \ A) ∩ C ⊆ (B \ A) \ X3 := fun u hu => by
      obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hu
      exact Finset.mem_sdiff.2 ⟨h1, (bC' u h2).2.2⟩
    have h2 := Finset.card_le_card h1
    have h3 := Finset.card_sdiff_add_card_eq_card hX3
    omega
  obtain ⟨n6, n5, n3, n4, n2, n1, n0⟩ := class_cards hAk hBk hCk h0
  -- locate the parameters in the certificate
  obtain ⟨s, hs, m0, m1, m2, m3, hB'⟩ := locate (k := k) (b := (A ∩ B).card) (y := (A ∩ C).card)
    (z := ((B \ A) ∩ C).card) hx hb
    (by rcases hx23 with ⟨h, h', h8⟩ | ⟨h, h'⟩ <;> subst h <;> subst h' <;> omega)
    (by rcases hx23 with ⟨h, h', h8⟩ | ⟨h, h'⟩ <;> subst h <;> subst h' <;> omega) (by omega)
  have hok := cert_ok s hs
  obtain ⟨M6, M5, M3, M4, M2, M1⟩ := class_sums hok hB'
  obtain ⟨f, f1, f2⟩ := labels hok k m0 m1 m2 m3 hB'.sum (A ∪ B ∪ C) (code A B C) (by
    intro c
    by_cases hc : c = 0 ∨ 7 ≤ c
    · have := n0 c hc
      simp only at this
      rw [this]; omega
    · simp only at n1 n2 n3 n4 n5 n6 M1 M2 M3 M4 M5 M6
      have : c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
  -- six members avoiding the six blocks
  have hD : ∀ i, ∃ D ∈ H, i < 6 → ∀ u ∈ D,
      u ∉ (A ∪ B ∪ C).filter fun x => (f x).testBit i = true := by
    intro i
    by_cases hi : i < 6
    · obtain ⟨D, hD, h⟩ := exists_avoiding hH _ (f2 i hi)
      exact ⟨D, hD, fun _ => h⟩
    · exact ⟨A, hA, fun h => (hi h).elim⟩
  choose D hDH hDa using hD
  obtain ⟨u, v, hA', hL⟩ := hp.pair A (B :: C :: (List.range 6).map D) (by simp) hA (by
    intro E hE
    simp only [List.mem_cons, List.mem_map] at hE
    rcases hE with rfl | rfl | ⟨i, -, rfl⟩
    · exact hB
    · exact hC
    · exact hDH i)
  have hB2 := hL B (by simp)
  have hC2 := hL C (by simp)
  have hor := code_or A B C u v hA' hB2 hC2
  have huX : u ∈ A ∪ B ∪ C := by
    by_contra h
    simp only [Finset.mem_union, not_or] at h
    exact h0 v (hA'.resolve_left h.1.1) (hB2.resolve_left h.1.2) (hC2.resolve_left h.2)
  have hvX : v ∈ A ∪ B ∪ C := by
    by_contra h
    simp only [Finset.mem_union, not_or] at h
    exact h0 u (hA'.resolve_right h.1.1) (hB2.resolve_right h.1.2) (hC2.resolve_right h.2)
  obtain ⟨i, hi, t1, t2⟩ := f1 u huX v hvX hor
  have hmem : D i ∈ B :: C :: (List.range 6).map D := by
    simp only [List.mem_cons, List.mem_map, List.mem_range]
    exact Or.inr (Or.inr ⟨i, hi, rfl⟩)
  rcases hL (D i) hmem with h | h
  · exact hDa i hi u h (Finset.mem_filter.2 ⟨huX, t1⟩)
  · exact hDa i hi v h (Finset.mem_filter.2 ⟨hvX, t2⟩)

end Nine
