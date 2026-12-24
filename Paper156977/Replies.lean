import Paper156977.Lemma4

/-!
# Section 3: replies in opposite orientations (inequalities (5) and Lemma 5)
-/

namespace Paper156977

set_option maxHeartbeats 8000000

variable {α : Type*} [DecidableEq α] {C : Ctx α} {B F E R : Finset α}

/-- The chosen triple in one of its two orientations: in local notation `X = B∩E`, `Y = B∩F`,
`Z = F∩E`, and `{|X|, |Y|}` are the two largest doubles. -/
structure Ori (C : Ctx α) (B F E : Finset α) : Prop where
  g : Good C B F E
  zle : (F ∩ E).card ≤ min (B ∩ E).card (B ∩ F).card
  xy : 1009 * (2 * max (B ∩ E).card (B ∩ F).card + min (B ∩ E).card (B ∩ F).card) ≤ 1171 * C.k
  ylb : 685 * C.k < 2018 * min (B ∩ E).card (B ∩ F).card
  zw : 1009 * (F ∩ E).card + 523 * C.k < 1009 * ((B ∩ E).card + (B ∩ F).card)
  min : ∀ P Q S : Finset α, Good C P Q S → 3027 * mxT P Q S ≤ 1370 * C.k →
    Min.min (B ∩ E).card (B ∩ F).card ≤ mdT P Q S ∧
      (mdT P Q S = Min.min (B ∩ E).card (B ∩ F).card →
        max (B ∩ E).card (B ∩ F).card ≤ mxT P Q S)

theorem Chosen.ori1 {G : Finset α} (h : Chosen C B G E) : Ori C B G E := by
  have h1 := h.zy
  have h2 := h.yx
  have e1 : max (B ∩ E).card (B ∩ G).card = (B ∩ E).card := by omega
  have e2 : Min.min (B ∩ E).card (B ∩ G).card = (B ∩ G).card := by omega
  refine ⟨h.g, by omega, by rw [e1, e2]; exact h.xy, by rw [e2]; exact h.ylb,
    by have := h.zw; omega, fun P Q S g s => by rw [e1, e2]; exact h.min P Q S g s⟩

theorem Chosen.ori2 {G : Finset α} (h : Chosen C B G E) : Ori C B E G := by
  have h1 := h.zy
  have h2 := h.yx
  have e1 : max (B ∩ G).card (B ∩ E).card = (B ∩ E).card := by omega
  have e2 : Min.min (B ∩ G).card (B ∩ E).card = (B ∩ G).card := by omega
  have e3 : (E ∩ G).card = (G ∩ E).card := by rw [Finset.inter_comm]
  refine ⟨h.g.swap23, by omega, by rw [e1, e2]; exact h.xy, by rw [e2]; exact h.ylb,
    by have := h.zw; omega, fun P Q S g s => by rw [e1, e2]; exact h.min P Q S g s⟩

/-- the minimality argument of (5): an edge `R` missing `Y` with `|B∩R| < i` has `|F∩R| ≥ i` -/
theorem min_arg (o : Ori C B F E) (hR : R ∈ C.H) (hm : ∀ u ∈ R, u ∈ B → u ∈ F → False)
    (h1 : (B ∩ R).card < (B ∩ E).card)
    (h2 : 1009 * ((B ∩ F).card + (F ∩ R).card + (B ∩ E).card) < 1208 * C.k)
    (h3 : 1009 * (F ∩ R).card ≤ 685 * C.k) :
    (B ∩ E).card ≤ (F ∩ R).card ∧
      1009 * (B ∩ R).card + 523 * C.k < 1009 * ((B ∩ F).card + (F ∩ R).card) := by
  have gR : Good C B F R := ⟨o.g.mA, o.g.mB, hR, fun u a b c => hm u c a b⟩
  have xy := o.xy
  have ylb := o.ylb
  have l2 := two_arms_lt gR
  have mm := o.min B F R gR
  unfold mxT mx mdT md at mm
  obtain ⟨i, ei⟩ : ∃ n, (B ∩ E).card = n := ⟨_, rfl⟩
  obtain ⟨l, el⟩ : ∃ n, (B ∩ F).card = n := ⟨_, rfl⟩
  obtain ⟨h, eh⟩ : ∃ n, (B ∩ R).card = n := ⟨_, rfl⟩
  obtain ⟨c, ec⟩ : ∃ n, (F ∩ R).card = n := ⟨_, rfl⟩
  rw [ei, el, eh, ec] at mm
  rw [ei, el] at xy ylb ⊢
  rw [eh, ei] at h1
  rw [el, ec, ei] at h2
  rw [ec] at h3 ⊢
  rw [el, eh, ec] at l2
  rw [eh]
  have l2' := l2 (by omega) (by omega) h3
  clear l2
  have hic : i ≤ c := by
    by_contra hc
    have small : 3027 * Max.max l (Max.max h c) ≤ 1370 * C.k := by omega
    obtain ⟨m1, m2⟩ := mm small
    omega
  exact ⟨hic, by omega⟩

/-- the first reply `G` of an orientation -/
structure Reply (C : Ctx α) (B F E R : Finset α) : Prop where
  mR : R ∈ C.H
  hF : ∀ u ∈ R, u ∈ B → u ∈ F → False
  hD : ∀ u ∈ R, u ∈ B → u ∉ F → u ∉ E → False
  hZ : (F ∩ E ∩ R).card ≤ C.k + 1 + (F ∩ E).card - (C.M + (B ∩ E).card)
  hh : (B ∩ R).card < (B ∩ E).card
  hc1 : (B ∩ E).card ≤ (F ∩ R).card
  hc2 : (F ∩ R).card + C.M + (B ∩ E).card + (B ∩ F).card ≤ 2 * C.k + 1
  hh2 : 1009 * (B ∩ R).card + 523 * C.k < 1009 * ((B ∩ F).card + (F ∩ R).card)

theorem exists_reply (o : Ori C B F E) : ∃ R, Reply C B F E R := by
  have hM1 := C.hM1
  have hM2 := C.hM2
  have hk := C.hk
  have xy := o.xy
  have ylb := o.ylb
  have zle := o.zle
  have g := o.g
  obtain ⟨cB, cF, cE⟩ := g.cards
  obtain ⟨i, ei⟩ : ∃ n, (B ∩ E).card = n := ⟨_, rfl⟩
  obtain ⟨l, el⟩ : ∃ n, (B ∩ F).card = n := ⟨_, rfl⟩
  obtain ⟨z, ez⟩ : ∃ n, (F ∩ E).card = n := ⟨_, rfl⟩
  obtain ⟨pb, epb⟩ : ∃ n, (B \ (F ∪ E)).card = n := ⟨_, rfl⟩
  obtain ⟨pf, epf⟩ : ∃ n, (F \ (B ∪ E)).card = n := ⟨_, rfl⟩
  rw [ei, el] at xy ylb
  rw [ei, el, ez] at zle
  rw [epb, el, ei] at cB
  rw [epf, el, ez] at cF
  obtain ⟨gp, hgp⟩ : ∃ n, n = C.k + 1 + z - (C.M + i) := ⟨_, rfl⟩
  obtain ⟨gn, hgn⟩ : ∃ n, n = C.M + i - (C.k + 1 + z) := ⟨_, rfl⟩
  have f1 : C.k + 1 ≤ C.M + i := by omega
  have f2 : C.M + i + l ≤ 2 * C.k + 1 := by omega
  have f3 : gp ≤ z := by omega
  have f4 : gn ≤ pf := by omega
  have f5 : 1 ≤ i := by omega
  obtain ⟨Zq, hZq, cZq⟩ := Finset.exists_subset_card_eq (s := F ∩ E) (n := z - gp) (by omega)
  obtain ⟨Uq, hUq, cUq⟩ := Finset.exists_subset_card_eq (s := F \ (B ∪ E)) (n := gn) (by omega)
  obtain ⟨Xq, hXq, cXq⟩ := Finset.exists_subset_card_eq (s := B ∩ E) (n := 1) (by omega)
  obtain ⟨R, hR, hav⟩ := C.hav ((B ∩ F) ∪ (B \ (F ∪ E)) ∪ Zq ∪ Uq ∪ Xq) (by
    have u1 := Finset.card_union_le ((B ∩ F) ∪ (B \ (F ∪ E)) ∪ Zq ∪ Uq) Xq
    have u2 := Finset.card_union_le ((B ∩ F) ∪ (B \ (F ∪ E)) ∪ Zq) Uq
    have u3 := Finset.card_union_le ((B ∩ F) ∪ (B \ (F ∪ E))) Zq
    have u4 := Finset.card_union_le (B ∩ F) (B \ (F ∪ E))
    omega)
  have hF : ∀ u ∈ R, u ∈ B → u ∈ F → False := fun u hu a b => hav u hu (by simp [a, b])
  have hD : ∀ u ∈ R, u ∈ B → u ∉ F → u ∉ E → False := fun u hu a b c =>
    hav u hu (by simp [a, b, c])
  have cz := card_avoid (W := R) hZq (fun u hu h => hav u hu (by simp [h]))
  have cu := card_avoid (W := R) hUq (fun u hu h => hav u hu (by simp [h]))
  have cx := card_avoid (W := R) hXq (fun u hu h => hav u hu (by simp [h]))
  rw [cZq, ez] at cz
  rw [cUq, epf] at cu
  rw [cXq, ei] at cx
  have eBR : B ∩ R = B ∩ E ∩ R := by
    ext u
    have := hF u
    have := hD u
    simp only [Finset.mem_inter]
    tauto
  have eFR : F ∩ R = (F ∩ E ∩ R) ∪ ((F \ (B ∪ E)) ∩ R) := by
    ext u
    have := hF u
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
    tauto
  have cFR : (F ∩ R).card ≤ (F ∩ E ∩ R).card + ((F \ (B ∪ E)) ∩ R).card := by
    rw [eFR]; exact Finset.card_union_le _ _
  have hh : (B ∩ R).card < i := by rw [eBR]; omega
  have hz : (F ∩ E ∩ R).card ≤ gp := by omega
  have hc2 : (F ∩ R).card + C.M + i + l ≤ 2 * C.k + 1 := by omega
  have mm := min_arg o hR hF (by rw [ei]; exact hh) (by rw [el, ei]; omega) (by omega)
  exact ⟨R, hR, hF, hD, by rw [ez, ei, ← hgp]; exact hz, by rw [ei]; exact hh, mm.1,
    by rw [ei, el]; exact hc2, mm.2⟩

/-! ## Lemma 5: `g > 0` -/

theorem lemma5 (o : Ori C B F E) (hyx : (B ∩ F).card ≤ (B ∩ E).card) :
    1009 * (B ∩ E).card < 162 * C.k + 1009 * (F ∩ E).card := by
  by_contra hc
  rw [not_lt] at hc
  have hM1 := C.hM1
  have hM2 := C.hM2
  have hk := C.hk
  obtain ⟨R, r⟩ := exists_reply o
  have xy := o.xy
  have ylb := o.ylb
  have zle := o.zle
  have g := o.g
  obtain ⟨cB, cF, cE⟩ := g.cards
  have hZ := r.hZ
  have hZ0 : (F ∩ E ∩ R).card = 0 := by
    obtain ⟨j, ej⟩ : ∃ n, (F ∩ E ∩ R).card = n := ⟨_, rfl⟩
    rw [ej] at hZ ⊢
    omega
  rw [Finset.card_eq_zero] at hZ0
  have miss : ∀ u ∈ R, u ∈ F → u ∈ E → False := by
    intro u hu a b
    have : u ∈ F ∩ E ∩ R := by simp [a, b, hu]
    simp [hZ0] at this
  have hF := r.hF
  have hD := r.hD
  have eBR : B ∩ E ∩ R = B ∩ R := by
    ext u
    have := hF u
    have := hD u
    simp only [Finset.mem_inter]
    tauto
  have eFR : (F \ (B ∪ E)) ∩ R = F ∩ R := by
    ext u
    have := hF u
    have := miss u
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
    tauto
  have eDR : (B \ (F ∪ E)) ∩ R = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun u hu => ?_
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union, not_or] at hu
    exact hD u hu.2 hu.1.1 hu.1.2.1 hu.1.2.2
  have hh := r.hh
  have hc1 := r.hc1
  have hc2 := r.hc2
  have hh2 := r.hh2
  obtain ⟨x, ex⟩ : ∃ n, (B ∩ E).card = n := ⟨_, rfl⟩
  obtain ⟨y, ey⟩ : ∃ n, (B ∩ F).card = n := ⟨_, rfl⟩
  obtain ⟨z, ez⟩ : ∃ n, (F ∩ E).card = n := ⟨_, rfl⟩
  obtain ⟨h, eh⟩ : ∃ n, (B ∩ R).card = n := ⟨_, rfl⟩
  obtain ⟨c, ec⟩ : ∃ n, (F ∩ R).card = n := ⟨_, rfl⟩
  obtain ⟨b, eb⟩ : ∃ n, ((E \ (B ∪ F)) ∩ R).card = n := ⟨_, rfl⟩
  have lb : b ≤ (E \ (B ∪ F)).card := eb ▸ Finset.card_le_card Finset.inter_subset_left
  have sum := card_four (P := B ∩ E) (Q := F \ (B ∪ E)) (R := E \ (B ∪ F))
    (S := B \ (F ∪ E)) (W := R) (fun u hu => by
      simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union]; tauto)
  rw [eBR, eFR, eDR, eh, ec, eb, C.hu R r.mR, Finset.card_empty] at sum
  rw [ex, ey] at xy ylb
  rw [ex, ey, ez] at zle
  rw [ex, ez] at hc
  rw [eh, ex] at hh
  rw [ex, ec] at hc1
  rw [ec, ex, ey] at hc2
  rw [eh, ey, ec] at hh2
  rw [ex, ez] at cE
  obtain ⟨pe, epe⟩ : ∃ n, (E \ (B ∪ F)).card = n := ⟨_, rfl⟩
  rw [epe] at cE lb
  have eh' : (B ∩ E ∩ R).card = h := by rw [eBR, eh]
  have ea' : ((F \ (B ∪ E)) ∩ R).card = c := by rw [eFR, ec]
  have ed' : ((B \ (F ∪ E)) ∩ R).card = 0 := by rw [eDR, Finset.card_empty]
  clear hZ hZ0 miss
  have h1 : ∀ u ∈ R, u ∈ F → u ∈ E → False := by
    intro u hu a b
    have e : (F \ (B ∪ E)) ∩ R = F ∩ R := eFR
    have : u ∈ F ∩ R := by simp [a, hu]
    rw [← e] at this
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union, not_or] at this
    exact this.1.2.2 b
  by_cases hcase : y + z + h ≤ C.M
  · refine rowII g r.mR hF h1 eh' ex ey ez ea' eb ed' (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
  · refine rowIII g r.mR hF h1 eh' ex ey ez ea' eb ed' (by omega) (by omega) (by omega)
      (by omega)

end Paper156977
