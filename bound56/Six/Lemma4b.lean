import Six.Lemma4a

/-!
Part of a formalisation of the bound `τ ≤ ⌈5k/6⌉ + 1` of L. López Sanz (project direction) and OpenAI Codex
(mathematics), "A 5/6 bound for uniform families with property (7,2)", repository
`llopez-s/erdos-644-adaptive`, folder `sixth`.  This file adapts our port of Lemmas 1-4 of F. Moreno Ruiz,
"A bound of 157/187 for property (7,2)"
(https://github.com/f3rnandomoreno/erdos-644-transversal-bounds) to the budget `5k/6`.

# Section 2, Lemma 4: minimising the middle double
-/

namespace Six

set_option maxHeartbeats 1000000

variable {α : Type*} [DecidableEq α] {C : Ctx α} {A B E P Q R W : Finset α}

/-- the lexicographic minimum of `(largest, middle)` satisfies `largest ≤ 8k/18` -/
theorem exists_small (C : Ctx α) : ∃ A B E, Good C A B E ∧ 18 * mxT A B E ≤ (8 * C.k) := by
  have hM1 := C.hM1
  have hM2 := C.hM2
  have hk := C.hk
  have ex1 : ∃ n, ∃ A B E, Good C A B E ∧ mxT A B E = n := by
    obtain ⟨A, B, E, g⟩ := exists_good C
    exact ⟨_, A, B, E, g, rfl⟩
  classical
  obtain ⟨xm, hxm, minx⟩ : ∃ xm, (∃ A B E, Good C A B E ∧ mxT A B E = xm) ∧
      ∀ P Q R, Good C P Q R → xm ≤ mxT P Q R :=
    ⟨Nat.find ex1, Nat.find_spec ex1, fun P Q R g => Nat.find_min' ex1 ⟨P, Q, R, g, rfl⟩⟩
  have ex2 : ∃ n, ∃ A B E, Good C A B E ∧ mxT A B E = xm ∧ mdT A B E = n := by
    obtain ⟨A, B, E, g, e⟩ := hxm
    exact ⟨_, A, B, E, g, e, rfl⟩
  obtain ⟨ym, hym, miny⟩ : ∃ ym, (∃ A B E, Good C A B E ∧ mxT A B E = xm ∧ mdT A B E = ym) ∧
      ∀ P Q R, Good C P Q R → mxT P Q R = xm → ym ≤ mdT P Q R :=
    ⟨Nat.find ex2, Nat.find_spec ex2, fun P Q R g e => Nat.find_min' ex2 ⟨P, Q, R, g, e, rfl⟩⟩
  obtain ⟨P0, Q0, R0, g0, ex, ey⟩ := hym
  obtain ⟨A, B, E, g, zy, yx, eX, eY⟩ := sort3 g0
  rw [ex] at eX
  rw [ey] at eY
  refine ⟨A, B, E, g, ?_⟩
  have hmx : mxT A B E = xm := by unfold mxT mx; omega
  have hmd : mdT A B E = ym := by unfold mdT md; omega
  rw [hmx]
  have hK := two_M_le g
  have hyM : ym ≤ C.M := by omega
  -- `2x + y ≤ 7k/6`
  have h217 : 6 * (2 * xm + ym) ≤ (7 * C.k) := by
    by_contra hc
    obtain ⟨R, gR, r1, r2⟩ := pair_step (x := xm) g.mA g.mB eY (by omega) hyM (by omega)
    have m1 := minx A B R gR
    have e : mxT A B R = xm ∧ mdT A B R < ym := by
      unfold mxT mx at m1 ⊢
      unfold mdT md
      omega
    have m2 := miny A B R gR e.1
    omega
  -- every smaller pair intersection obeys the same bound
  have h4 : ∀ P Q : Finset α, P ∈ C.H → Q ∈ C.H → (P ∩ Q).card < xm →
      6 * (2 * xm + (P ∩ Q).card) ≤ (7 * C.k) := by
    intro P Q hP hQ hlt
    by_contra hc
    obtain ⟨R, gR, r1, r2⟩ := pair_step (x := xm) hP hQ rfl (by omega) (by omega) (by omega)
    have m1 := minx P Q R gR
    unfold mxT mx at m1
    omega
  by_contra hbig
  rw [not_le] at hbig
  obtain ⟨x, ex'⟩ : ∃ n, (A ∩ E).card = n := ⟨_, rfl⟩
  obtain ⟨y, ey'⟩ : ∃ n, (A ∩ B).card = n := ⟨_, rfl⟩
  obtain ⟨z, ez⟩ : ∃ n, (B ∩ E).card = n := ⟨_, rfl⟩
  have hx : x = xm := by omega
  have hy : y = ym := by omega
  have hzy : z ≤ y := by omega
  subst hx hy
  obtain ⟨cA, cB, cE⟩ := g.cards
  rw [ex', ey'] at cA
  rw [ey', ez] at cB
  rw [ex', ez] at cE
  rw [ex', ey', ez] at hK
  obtain ⟨pa, hpa⟩ : ∃ n, (B \ (A ∪ E)).card = n := ⟨_, rfl⟩
  obtain ⟨pe, hpe⟩ : ∃ n, (E \ (A ∪ B)).card = n := ⟨_, rfl⟩
  obtain ⟨pc, hpc⟩ : ∃ n, (A \ (B ∪ E)).card = n := ⟨_, rfl⟩
  rw [hpc] at cA
  rw [hpa] at cB
  rw [hpe] at cE
  clear eX eY zy yx ex ey hmx hmd hyM g0
  have hyx : y < x := by omega
  by_cases hcase : (3 * C.k) + 6 * y ≤ 6 * x
  · -- query all the doubles and part of `A₀`
    obtain ⟨n, hn⟩ : ∃ n, n = min pa (C.M - (x + y + z)) := ⟨_, rfl⟩
    obtain ⟨S0, hS0, cS0⟩ := Finset.exists_subset_card_eq (s := B \ (A ∪ E)) (n := n) (by omega)
    have hsM : x + y + z ≤ C.M := by omega
    obtain ⟨W, hW, hav⟩ := C.hav ((A ∩ B) ∪ (A ∩ E) ∪ (B ∩ E) ∪ S0) (by
      have u1 := Finset.card_union_le ((A ∩ B) ∪ (A ∩ E) ∪ (B ∩ E)) S0
      have u2 := Finset.card_union_le ((A ∩ B) ∪ (A ∩ E)) (B ∩ E)
      have u3 := Finset.card_union_le (A ∩ B) (A ∩ E)
      omega)
    have h1 : ∀ u ∈ W, u ∈ A → u ∈ B → False := fun u hu a b => hav u hu (by simp [a, b])
    have h2 : ∀ u ∈ W, u ∈ B → u ∈ E → False := fun u hu a b => hav u hu (by simp [a, b])
    have h3 : ∀ u ∈ W, u ∈ A → u ∈ E → False := fun u hu a b => hav u hu (by simp [a, b])
    have hA0 := card_avoid (W := W) hS0 (fun u hu h => hav u hu (by simp [h]))
    obtain ⟨a, ea⟩ : ∃ n, ((B \ (A ∪ E)) ∩ W).card = n := ⟨_, rfl⟩
    obtain ⟨b, eb⟩ : ∃ n, ((E \ (A ∪ B)) ∩ W).card = n := ⟨_, rfl⟩
    obtain ⟨d, ed⟩ : ∃ n, ((A \ (B ∪ E)) ∩ W).card = n := ⟨_, rfl⟩
    rw [ea, cS0, hpa] at hA0
    have lb : b ≤ pe := hpe ▸ eb ▸ Finset.card_le_card Finset.inter_subset_left
    have ld' : d ≤ pc := hpc ▸ ed ▸ Finset.card_le_card Finset.inter_subset_left
    have eE : E ∩ W = (E \ (A ∪ B)) ∩ W := by
      ext u
      have := h2 u
      have := h3 u
      simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union]
      tauto
    have eA : A ∩ W = (A \ (B ∪ E)) ∩ W := by
      ext u
      have := h1 u
      have := h3 u
      simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union]
      tauto
    by_cases hx2 : 2 * x = C.k
    · -- the end point: the two smaller doubles are empty
      have hy0 : y = 0 := by omega
      have hz0 : z = 0 := by omega
      have fa : 6 * a ≤ 6 * x + (C.k) := by
        clear h4 minx miny
        omega
      obtain ⟨pm, pn, t1, t2, t3, l0, l1, l2⟩ := heavy C.M x a 0 0 (by omega) (by omega)
        (by omega) (fun _ => by omega) (by omega) (by omega)
      refine three g hW h1 h2 h3 pm pn [] [(∅, b)] [] [(∅, d)] (by rw [ex']; exact t1)
        (by rw [ey', hy0]; simp) (by rw [ez, hz0]; simp) (by rw [ea]; exact t2) (by rw [eb]; simp)
        (by rw [ed]; simp) t3 (by unfold meets; simp) (by unfold meets; simp) (fun j => ?_)
      fin_cases j <;> simp at l0 l1 l2 ⊢ <;> omega
    have q1 : 6 * (2 * x + b) ≤ (7 * C.k) := by
      have := h4 E W g.mE hW (by rw [eE, eb]; omega)
      rwa [eE, eb] at this
    have q2 : 6 * (2 * x + d) ≤ (7 * C.k) := by
      have := h4 A W g.mA hW (by rw [eA, ed]; omega)
      rwa [eA, ed] at this
    have fa : 6 * a ≤ 6 * x + (C.k) := by
      have : a + C.M ≤ C.k + x ∨ a = 0 := by
        clear q1 q2 h4 minx miny
        omega
      omega
    clear h4 minx miny hn lb ld' hA0 cS0 hS0
    exact rule3 g hW h1 h2 h3 ex' ey' ez ea eb ed (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (fun _ => by omega) (fun _ => by omega) (fun _ => by omega)
  · -- query `X₁`, `Z₁`, `C₀`, part of `A₀` and one point of `Y₁`
    rw [not_le] at hcase
    obtain ⟨w, hw⟩ : ∃ w, w + x = C.k + z := ⟨C.k + z - x, by omega⟩
    obtain ⟨n, hn⟩ : ∃ n, n + w + 1 = C.M := ⟨C.M - w - 1, by omega⟩
    obtain ⟨S0, hS0, cS0⟩ := Finset.exists_subset_card_eq (s := B \ (A ∪ E)) (n := n) (by omega)
    obtain ⟨S1, hS1, cS1⟩ := Finset.exists_subset_card_eq (s := A ∩ E) (n := 1) (by omega)
    obtain ⟨W, hW, hav⟩ := C.hav ((A ∩ B) ∪ (B ∩ E) ∪ (A \ (B ∪ E)) ∪ S0 ∪ S1) (by
      have u1 := Finset.card_union_le ((A ∩ B) ∪ (B ∩ E) ∪ (A \ (B ∪ E)) ∪ S0) S1
      have u2 := Finset.card_union_le ((A ∩ B) ∪ (B ∩ E) ∪ (A \ (B ∪ E))) S0
      have u3 := Finset.card_union_le ((A ∩ B) ∪ (B ∩ E)) (A \ (B ∪ E))
      have u4 := Finset.card_union_le (A ∩ B) (B ∩ E)
      omega)
    have h1 : ∀ u ∈ W, u ∈ A → u ∈ B → False := fun u hu a b => hav u hu (by simp [a, b])
    have h2 : ∀ u ∈ W, u ∈ B → u ∈ E → False := fun u hu a b => hav u hu (by simp [a, b])
    have h3 : ∀ u ∈ W, u ∈ A → u ∉ B → u ∉ E → False := fun u hu a b e =>
      hav u hu (by simp [a, b, e])
    have hA0 := card_avoid (W := W) hS0 (fun u hu h => hav u hu (by simp [h]))
    have hY := card_avoid (W := W) hS1 (fun u hu h => hav u hu (by simp [h]))
    clear hav
    obtain ⟨hh, eh⟩ : ∃ n, (A ∩ E ∩ W).card = n := ⟨_, rfl⟩
    obtain ⟨a, ea⟩ : ∃ n, ((B \ (A ∪ E)) ∩ W).card = n := ⟨_, rfl⟩
    obtain ⟨b, eb⟩ : ∃ n, ((E \ (A ∪ B)) ∩ W).card = n := ⟨_, rfl⟩
    rw [ea, cS0, hpa] at hA0
    rw [eh, cS1, ex'] at hY
    have ed : (A \ (B ∪ E)) ∩ W = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun u hu => ?_
      simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union, not_or] at hu
      exact h3 u hu.2 hu.1.1 hu.1.2.1 hu.1.2.2
    have eAW : A ∩ W = A ∩ E ∩ W := by
      ext u
      have := h1 u
      have := h3 u
      simp only [Finset.mem_inter]
      tauto
    have eBW : B ∩ W = (B \ (A ∪ E)) ∩ W := by
      ext u
      have := h1 u
      have := h2 u
      simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union]
      tauto
    have eEW : E ∩ W = (A ∩ E ∩ W) ∪ ((E \ (A ∪ B)) ∩ W) := by
      ext u
      have := h2 u
      simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union]
      tauto
    have cEW : (E ∩ W).card ≤ hh + b := by
      rw [eEW, ← eh, ← eb]
      exact Finset.card_union_le _ _
    -- minimality on the good triple `A B W`
    have gW : Good C A B W := ⟨g.mA, g.mB, hW, fun u a b w => h1 u w a b⟩
    have m1 := minx A B W gW
    unfold mxT mx at m1
    rw [ey', eAW, eh, eBW, ea] at m1
    have hax : x ≤ a := by omega
    have sum := card_four (P := A ∩ E) (Q := B \ (A ∪ E)) (R := E \ (A ∪ B))
      (S := A \ (B ∪ E)) (W := W) (fun u hu => by
        simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union]; tauto)
    rw [eh, ea, eb, C.hu W hW] at sum
    have fa : 6 * a + 6 * x + 6 * y ≤ (7 * C.k) := by
      have : a + x + y + C.M ≤ 2 * C.k + 1 := by
        clear m1 h4 minx miny cEW sum
        omega
      omega
    have hEW : 6 * x ≤ (3 * C.k) ∨ 6 * (2 * x + (hh + b)) ≤ (7 * C.k) := by
      by_cases hx97 : 6 * x ≤ (3 * C.k)
      · exact Or.inl hx97
      · have eEW' : (E ∩ W).card = hh + b := by
          rw [eEW, Finset.card_union_of_disjoint, eh, eb]
          rw [Finset.disjoint_left]
          intro u u1 u2
          simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union, not_or] at u1 u2
          exact u2.1.2.1 u1.1.1
        have := h4 E W g.mE hW (by omega)
        rw [eEW'] at this
        exact Or.inr this
    -- the assignment
    obtain ⟨c0, hc0⟩ : ∃ n, n = ((B \ (A ∪ E)) \ W).card := ⟨_, rfl⟩
    have cA0 := (card_part (W := W) g).2
    rw [← hc0, ea, ey', ez] at cA0
    have cY := (card_part (W := W) g).1
    rw [eh, ex'] at cY
    clear h4 minx miny m1 hA0 cS0 hS0 cS1 hS1 hn hw hK cEW
    have t1 : hh + y + b ≤ C.M := by
      clear hEW fa
      omega
    have t2 : 2 * x + a ≤ 2 * C.M := by
      clear hEW sum t1
      omega
    have tt : C.k + 2 * x + hh + b ≤ 3 * C.M := by
      clear fa t1 t2
      omega
    obtain ⟨yh, hyh⟩ : ∃ n, hh + n = x := ⟨x - hh, by omega⟩
    obtain ⟨r1, hr1⟩ : ∃ n, hh + y + b + n = C.M := ⟨C.M - (hh + y + b), by omega⟩
    obtain ⟨a1, a2, r2, r3, ha, hr2, hr3⟩ : ∃ a1 a2 r2 r3 : ℕ, a1 + a2 = a ∧ x + a1 + r2 = C.M ∧
        x + a2 + r3 = C.M := by
      obtain ⟨a1, a2, e, l1, l2⟩ := split2 a (C.M - x) (C.M - x) (by
        clear hEW sum t1 tt
        omega)
      exact ⟨a1, a2, C.M - x - a1, C.M - x - a2, e, by omega, by omega⟩
    have room : z + c0 ≤ r1 + r2 + r3 := by
      clear hEW sum t1 t2 fa hax
      omega
    obtain ⟨u1, u2, u3, eu, l1, l2, l3⟩ := split3 z r1 r2 r3 (by omega)
    obtain ⟨w1, w2, w3, ew, m1, m2, m3⟩ := split3 c0 (r1 - u1) (r2 - u2) (r3 - u3) (by
      clear hEW sum t1 t2 tt fa hax cY cA0 hc0
      omega)
    clear hEW sum t1 t2 tt fa hax room
    refine four g hW h1 h2 [({0, 1, 2}, hh)] [({1, 2}, yh)] [({0}, y)]
      [({0}, u1), ({1}, u2), ({2}, u3)]
      [({1}, a1), ({2}, a2)] [({0}, w1), ({1}, w2), ({2}, w3)]
      [({0}, b)] [] ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by rw [ed]; simp) (by unfold meets; simp)
      (by unfold meets; simp) (by unfold meets; simp) (by unfold meets; simp)
      (by unfold meets; simp) (by unfold meets; simp) (by unfold meets; simp) (fun j => ?_)
    iterate 7
      simp only [tot_cons, tot_nil]
      clear cA0 m1 m2 m3 l1 l2 l3 hr1 hr2 hr3
      omega
    clear cY cA0 ew eu
    fin_cases j <;> simp [ld] <;> omega

end Six
