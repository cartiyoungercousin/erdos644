import Paper156977.Three

/-!
# Section 9: the adaptive threshold, the last query and the contradiction
-/

namespace Paper156977

set_option maxHeartbeats 8000000

variable {α : Type*} [DecidableEq α]

/-- the seven cuts of Lemma 12 for the reply to the last query, in point counts.
`Ee = 1009 |B∪E∪W| - 1694 k`, `uc, vc, vc'` the numbers of points left out of the doubles. -/
theorem cuts9 (k M x0 b d Ee qB qE qW uc vc vc' h1 h2 h3 a2 a3 : ℕ)
    (hM1 : 847 * k + 1009 ≤ 1009 * M)
    (h3' : 324 * k + 3 * Ee < 1009 * x0) (h2' : 1009 * x0 + Ee < 412 * k)
    (hE : 1009 * (x0 + b + d) + Ee = 1333 * k) (hd : 1009 * d < 523 * k) (hb : b + x0 ≤ k)
    (eB : qB + x0 + b = k) (eE : qE + x0 + d = k) (eW : qW + b + d = k)
    (U : 2018 * uc + Ee ≤ 1009 * x0 + 2017)
    (V : 4036 * vc + 2018 * qE ≤ 324 * k + 1009 * x0 + Ee + 2018 * qB)
    (V' : 4036 * vc' + 2018 * qB ≤ 324 * k + 1009 * x0 + Ee + 2018 * qE)
    (g1 : h1 ≤ uc) (g2 : h2 ≤ vc) (g3 : h3 ≤ vc') (g23 : 1009 * (h2 + h3) ≤ 324 * k)
    (ga2 : a2 ≤ qB) (ga3 : a3 ≤ qE) :
    h1 + h2 + h3 + 0 + a2 + a3 + 3 * k ≤ 3 * M + x0 + d + b ∧
    2 * h1 + a2 + a3 + k ≤ 2 * M ∧ 2 * h2 + 0 + a3 + k ≤ 2 * M ∧
    2 * h3 + 0 + a2 + k ≤ 2 * M ∧
    2 * h2 + 2 * h3 + 2 * 0 + a2 + a3 + qW + 2 * k ≤ 4 * M ∧
    2 * h1 + 2 * h3 + 0 + 2 * a2 + a3 + qB + 2 * k ≤ 4 * M ∧
    2 * h1 + 2 * h2 + 0 + a2 + 2 * a3 + qE + 2 * k ≤ 4 * M := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- **Section 9.** A good triple `B E W` as produced by Lemma 11, together with the gap of
Lemma 4 (at least `y0`), is impossible. -/
theorem sec9 (C : Ctx α) {B E W : Finset α} (g : Good C B E W) {x0 b d Ee y0 : ℕ}
    (ex : (B ∩ E).card = x0) (eb : (B ∩ W).card = b) (ed : (E ∩ W).card = d)
    (h1 : 361 * C.k < 1009 * x0) (h2 : 1009 * x0 + Ee < 412 * C.k)
    (hm : 1009 * x0 + Ee + 324 * C.k < 2018 * y0)
    (h3 : 324 * C.k + 3 * Ee < 1009 * x0) (hE : 1009 * (x0 + b + d) + Ee = 1333 * C.k)
    (hb : b + x0 ≤ C.k) (hd : 1009 * d < 523 * C.k)
    (gap : ∀ P Q : Finset α, P ∈ C.H → Q ∈ C.H → 324 * C.k < 1009 * (P ∩ Q).card →
      y0 ≤ (P ∩ Q).card) : False := by
  have hM1 := C.hM1
  have hM2 := C.hM2
  have hk := C.hk
  obtain ⟨cB, cE, cW⟩ := g.cards
  obtain ⟨qB, eqB⟩ : ∃ n, (B \ (E ∪ W)).card = n := ⟨_, rfl⟩
  obtain ⟨qE, eqE⟩ : ∃ n, (E \ (B ∪ W)).card = n := ⟨_, rfl⟩
  obtain ⟨qW, eqW⟩ : ∃ n, (W \ (B ∪ E)).card = n := ⟨_, rfl⟩
  rw [eqB, ex, eb] at cB
  rw [eqE, ex, ed] at cE
  rw [eqW, eb, ed] at cW
  obtain ⟨uc, huc⟩ : ∃ n, n = (1009 * x0 - Ee + 2017) / 2018 := ⟨_, rfl⟩
  obtain ⟨vc, hvc⟩ : ∃ n, n = (324 * C.k + 1009 * x0 + Ee + 2018 * qB - 2018 * qE) / 4036 := ⟨_, rfl⟩
  obtain ⟨vc', hvc'⟩ : ∃ n, n = (324 * C.k + 1009 * x0 + Ee + 2018 * qE - 2018 * qB) / 4036 :=
    ⟨_, rfl⟩
  have U1 : 1009 * x0 ≤ 2018 * uc + Ee := by omega
  have U2 : 2018 * uc + Ee ≤ 1009 * x0 + 2017 := by omega
  have pos1 : 2018 * qE ≤ 324 * C.k + 1009 * x0 + Ee + 2018 * qB := by omega
  have pos2 : 2018 * qB ≤ 324 * C.k + 1009 * x0 + Ee + 2018 * qE := by omega
  have V1 : 4036 * vc + 2018 * qE ≤ 324 * C.k + 1009 * x0 + Ee + 2018 * qB := by omega
  have V2 : 324 * C.k + 1009 * x0 + Ee + 2018 * qB ≤ 4036 * vc + 2018 * qE + 4035 := by omega
  have V1' : 4036 * vc' + 2018 * qB ≤ 324 * C.k + 1009 * x0 + Ee + 2018 * qE := by omega
  have V2' : 324 * C.k + 1009 * x0 + Ee + 2018 * qE ≤ 4036 * vc' + 2018 * qB + 4035 := by omega
  clear huc hvc hvc'
  have luc : uc ≤ x0 := by omega
  have lvc : vc ≤ d := by omega
  have lvc' : vc' ≤ b := by omega
  have qsize : x0 + C.k ≤ C.M + uc + vc + vc' := by omega
  obtain ⟨Lu, u1, u2⟩ := Finset.exists_subset_card_eq (s := B ∩ E) (n := uc) (by omega)
  obtain ⟨Lv, v1, v2⟩ := Finset.exists_subset_card_eq (s := E ∩ W) (n := vc) (by omega)
  obtain ⟨Lv', w1, w2⟩ := Finset.exists_subset_card_eq (s := B ∩ W) (n := vc') (by omega)
  obtain ⟨R, hR, hav⟩ := C.hav (((B ∩ E) \ Lu) ∪ ((E ∩ W) \ Lv) ∪ ((B ∩ W) \ Lv') ∪
      (W \ (B ∪ E))) (by
    have s1 := Finset.card_union_le (((B ∩ E) \ Lu) ∪ ((E ∩ W) \ Lv) ∪ ((B ∩ W) \ Lv'))
      (W \ (B ∪ E))
    have s2 := Finset.card_union_le (((B ∩ E) \ Lu) ∪ ((E ∩ W) \ Lv)) ((B ∩ W) \ Lv')
    have s3 := Finset.card_union_le ((B ∩ E) \ Lu) ((E ∩ W) \ Lv)
    have d1 := Finset.card_sdiff_add_card_eq_card u1
    have d2 := Finset.card_sdiff_add_card_eq_card v1
    have d3 := Finset.card_sdiff_add_card_eq_card w1
    omega)
  -- traces of the reply
  have in1 : B ∩ E ∩ R ⊆ Lu := by
    intro u hu
    rw [Finset.mem_inter] at hu
    by_contra h
    exact hav u hu.2 (by simp only [Finset.mem_union, Finset.mem_sdiff]; tauto)
  have in2 : W ∩ E ∩ R ⊆ Lv := by
    intro u hu
    simp only [Finset.mem_inter] at hu
    by_contra h
    have : u ∈ (E ∩ W) \ Lv := Finset.mem_sdiff.2 ⟨Finset.mem_inter.2 ⟨hu.1.2, hu.1.1⟩, h⟩
    exact hav u hu.2 (by simp only [Finset.mem_union]; tauto)
  have in3 : W ∩ B ∩ R ⊆ Lv' := by
    intro u hu
    simp only [Finset.mem_inter] at hu
    by_contra h
    have : u ∈ (B ∩ W) \ Lv' := Finset.mem_sdiff.2 ⟨Finset.mem_inter.2 ⟨hu.1.2, hu.1.1⟩, h⟩
    exact hav u hu.2 (by simp only [Finset.mem_union]; tauto)
  have g1 := u2 ▸ Finset.card_le_card in1
  have g2 := v2 ▸ Finset.card_le_card in2
  have g3 := w2 ▸ Finset.card_le_card in3
  have miss : (W \ (B ∪ E)) ∩ R = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun u hu => ?_
    rw [Finset.mem_inter] at hu
    exact hav u hu.2 (Finset.mem_union_right _ hu.1)
  have ga1 : ((W \ (B ∪ E)) ∩ R).card = 0 := by rw [miss, Finset.card_empty]
  have eRW : R ∩ W ⊆ (W ∩ E ∩ R) ∪ (W ∩ B ∩ R) := by
    intro u hu
    rw [Finset.mem_inter] at hu
    by_cases hB : u ∈ B
    · exact Finset.mem_union_right _ (by simp [hu.1, hu.2, hB])
    by_cases hE : u ∈ E
    · exact Finset.mem_union_left _ (by simp [hu.1, hu.2, hE])
    have : u ∈ (W \ (B ∪ E)) ∩ R := by simp [hu.1, hu.2, hB, hE]
    rw [miss] at this
    simp at this
  have cRW : (R ∩ W).card ≤ (W ∩ E ∩ R).card + (W ∩ B ∩ R).card :=
    le_trans (Finset.card_le_card eRW) (Finset.card_union_le _ _)
  have small : 1009 * (R ∩ W).card ≤ 324 * C.k := by
    by_contra h
    have := gap R W hR g.mE (by omega)
    omega
  have sep : (W ∩ E ∩ R).card + (W ∩ B ∩ R).card ≤ (R ∩ W).card := by
    have s1 : (W ∩ E ∩ R) ∪ (W ∩ B ∩ R) ⊆ R ∩ W := by
      intro u hu
      simp only [Finset.mem_union, Finset.mem_inter] at hu ⊢
      tauto
    have s2 : Disjoint (W ∩ E ∩ R) (W ∩ B ∩ R) := by
      rw [Finset.disjoint_left]
      intro u a b
      simp only [Finset.mem_inter] at a b
      exact g.e u b.1.2 a.1.2 a.1.1
    rw [← Finset.card_union_of_disjoint s2]
    exact Finset.card_le_card s1
  have eWE : (W ∩ E).card = d := by rw [Finset.inter_comm, ed]
  have eWB : (W ∩ B).card = b := by rw [Finset.inter_comm, eb]
  have eqB' : (B \ (W ∪ E)).card = qB := by rw [Finset.union_comm, eqB]
  have eqE' : (E \ (W ∪ B)).card = qE := by rw [Finset.union_comm, eqE]
  have ga2 : ((B \ (W ∪ E)) ∩ R).card ≤ qB := eqB' ▸ Finset.card_le_card Finset.inter_subset_left
  have ga3 : ((E \ (W ∪ B)) ∩ R).card ≤ qE := eqE' ▸ Finset.card_le_card Finset.inter_subset_left
  obtain ⟨c24, c251, c252, c253, c261, c262, c263⟩ := cuts9 C.k C.M x0 b d Ee qB qE qW uc vc vc'
    (B ∩ E ∩ R).card (W ∩ E ∩ R).card (W ∩ B ∩ R).card ((B \ (W ∪ E)) ∩ R).card
    ((E \ (W ∪ B)) ∩ R).card hM1 h3 h2 hE hd hb cB cE cW U2 V1 V1' g1 g2 g3 (by omega) ga2 ga3
  refine lemma12 (A1 := W) (A2 := B) (A3 := E) (H := R) g.rot' hR rfl rfl rfl ga1 rfl rfl eqW
    ?_ c251 c252 c253 c261 (by rw [eqB']; exact c262) (by rw [eqE']; exact c263)
  rw [ex, eWE, eWB]
  exact c24

end Paper156977
