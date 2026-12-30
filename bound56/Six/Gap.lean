import Six.Tools

/-!
# The two gaps for the size of a pairwise intersection

Part of a formalisation of the bound `τ ≤ ⌈5k/6⌉ + 1` of L. López Sanz (project direction) and OpenAI Codex
(mathematics), "A 5/6 bound for uniform families with property (7,2)", repository
`llopez-s/erdos-644-adaptive`, folder `sixth` (end of Lemma "min", and Lemma "band").  The Lean text is ours.
-/

namespace Six

open Finset

set_option maxHeartbeats 2000000

variable {α : Type*} [DecidableEq α] {Γ : Ctx α} {B C E P Q R W : Finset α}

/-- the triple is a minimum: a good triple whose doubles are all at most `8k/18` has two doubles `≥ y` -/
theorem Chosen.two (hc : Chosen Γ B C E) (g : Good Γ P Q R) (h1 : 18 * (P ∩ Q).card ≤ 8 * Γ.k)
    (h2 : 18 * (P ∩ R).card ≤ 8 * Γ.k) (h3 : 18 * (Q ∩ R).card ≤ 8 * Γ.k) :
    ((B ∩ C).card ≤ (P ∩ Q).card ∨ (B ∩ C).card ≤ (P ∩ R).card) ∧
    ((B ∩ C).card ≤ (P ∩ Q).card ∨ (B ∩ C).card ≤ (Q ∩ R).card) ∧
    ((B ∩ C).card ≤ (P ∩ R).card ∨ (B ∩ C).card ≤ (Q ∩ R).card) := by
  have := (hc.min P Q R g (by unfold mxT mx; omega)).1
  unfold mdT md at this
  omega

theorem upper_gap (hc : Chosen Γ B C E) (hP : P ∈ Γ.H) (hQ : Q ∈ Γ.H) :
    6 * (P ∩ Q).card + 12 * (B ∩ C).card ≤ 7 * Γ.k ∨ 8 * Γ.k < 18 * (P ∩ Q).card := by
  by_contra hcon
  rw [not_or, not_le, not_lt] at hcon
  obtain ⟨h1, h2⟩ := hcon
  have hM1 := Γ.hM1
  have hylb := hc.ylb
  have hxy := hc.xy
  have hyx := hc.yx
  obtain ⟨R, gR, r1, r2⟩ := cut_step hP hQ rfl (by omega)
  have := hc.two gR h2 (by omega) (by omega)
  omega

theorem band (hc : Chosen Γ B C E) (hP : P ∈ Γ.H) (hQ : Q ∈ Γ.H) :
    18 * (P ∩ Q).card + 36 * (B ∩ C).card ≤ 19 * Γ.k ∨ (B ∩ C).card ≤ (P ∩ Q).card := by
  by_contra hcon
  rw [not_or, not_le, not_le] at hcon
  obtain ⟨h1, h2⟩ := hcon
  have hM1 := Γ.hM1
  have hM2 := Γ.hM2
  have hylb := hc.ylb
  have hxy := hc.xy
  have hyx := hc.yx
  have h3 : ¬ 2 * Γ.k < 6 * (P ∩ Q).card := fun h => absurd (hc.gap P Q hP hQ h) (by omega)
  have cP := Γ.hu P hP
  have cQ := Γ.hu Q hQ
  obtain ⟨y, ey⟩ : ∃ n, (B ∩ C).card = n := ⟨_, rfl⟩
  obtain ⟨p, ep⟩ : ∃ n, (P ∩ Q).card = n := ⟨_, rfl⟩
  have dP := card_sdiff_add_card_inter P Q
  have dQ := card_sdiff_add_card_inter Q P
  rw [inter_comm Q P] at dQ
  rw [ep, cP] at dP
  rw [ep, cQ] at dQ
  -- the amounts left out of the request
  obtain ⟨u0, hu0⟩ : ∃ n, n = 8 * Γ.k / 18 := ⟨_, rfl⟩
  obtain ⟨v0, hv0⟩ : ∃ n, n = (13 * Γ.k - 18 * p) / 18 := ⟨_, rfl⟩
  rw [ey] at hylb hxy hyx h1 h2
  rw [ep] at h1 h2 h3
  -- a reply, with a set `Y` of points taken first
  have ask : ∀ Y : Finset α, ∃ R, Good Γ P Q R ∧ (P ∩ R).card ≤ u0 ∧ (Q ∩ R).card ≤ v0 ∧
      6 * (P ∩ R).card + 12 * y ≤ 7 * Γ.k ∧ y ≤ (P ∩ R).card ∧ y ≤ (Q ∩ R).card ∧
      ((((P \ Q) ∩ Y) ∩ R).card = 0 ∨ (((P \ Q) ∩ Y) ∩ R).card + (Γ.k - p - u0) ≤ ((P \ Q) ∩ Y).card) ∧
      ((((Q \ P) ∩ Y) ∩ R).card = 0 ∨ (((Q \ P) ∩ Y) ∩ R).card + (Γ.k - p - v0) ≤ ((Q \ P) ∩ Y).card) := by
    intro Y
    obtain ⟨S1, a1, a2, a3⟩ := prio (P \ Q) ((P \ Q) ∩ Y) (Γ.k - p - u0) inter_subset_left (by omega)
    obtain ⟨S2, b1, b2, b3⟩ := prio (Q \ P) ((Q \ P) ∩ Y) (Γ.k - p - v0) inter_subset_left (by omega)
    obtain ⟨R, hR, hav⟩ := Γ.hav ((P ∩ Q) ∪ S1 ∪ S2) (by
      have := card_union_le ((P ∩ Q) ∪ S1) S2
      have := card_union_le (P ∩ Q) S1
      omega)
    have g : Good Γ P Q R := ⟨hP, hQ, hR, fun x h1 h2 h3 => hav x h3 (by simp [h1, h2])⟩
    have k1 := prio_avoid (W := R) inter_subset_left a1 a3 (fun x hx h => hav x hx (by simp [h]))
    have k2 := prio_avoid (W := R) inter_subset_left b1 b3 (fun x hx h => hav x hx (by simp [h]))
    have e1 : (P \ Q) ∩ R = P ∩ R := by
      ext x; have := g.e x; simp only [mem_inter, mem_sdiff]; tauto
    have e2 : (Q \ P) ∩ R = Q ∩ R := by
      ext x; have := g.e x; simp only [mem_inter, mem_sdiff]; tauto
    rw [e1, a2] at k1
    rw [e2, b2] at k2
    have l1 : (P ∩ R).card ≤ u0 := by omega
    have l2 : (Q ∩ R).card ≤ v0 := by omega
    have tw := hc.two g (by omega) (by omega) (by omega)
    have ug := upper_gap hc hP hR
    rw [ey] at tw ug
    exact ⟨R, g, l1, l2, by omega, by omega, by omega, k1.2, k2.2⟩
  obtain ⟨R, gR, r1, r2, r3, r4, r5, -, -⟩ := ask ∅
  obtain ⟨W, gW, w1, w2, w3, w4, w5, w6, w7⟩ := ask R
  have cR := Γ.hu R gR.mE
  have eR := gR.e
  have eW := gW.e
  obtain ⟨b, eb⟩ : ∃ n, (P ∩ R).card = n := ⟨_, rfl⟩
  obtain ⟨d, ed⟩ : ∃ n, (Q ∩ R).card = n := ⟨_, rfl⟩
  obtain ⟨b', eb'⟩ : ∃ n, (P ∩ W).card = n := ⟨_, rfl⟩
  obtain ⟨d', ed'⟩ : ∃ n, (Q ∩ W).card = n := ⟨_, rfl⟩
  obtain ⟨u, eu⟩ : ∃ n, (((P \ Q) ∩ R) ∩ W).card = n := ⟨_, rfl⟩
  obtain ⟨v, ev⟩ : ∃ n, (((Q \ P) ∩ R) ∩ W).card = n := ⟨_, rfl⟩
  have e1 : (P \ Q) ∩ R = P ∩ R := by
    ext x; have := eR x; simp only [mem_inter, mem_sdiff]; tauto
  have e2 : (Q \ P) ∩ R = Q ∩ R := by
    ext x; have := eR x; simp only [mem_inter, mem_sdiff]; tauto
  rw [eu] at w6
  rw [ev] at w7
  rw [e1, eb] at w6 
  rw [e2, ed] at w7
  rw [e1] at eu
  rw [e2] at ev
  have cRW := pw [R ∩ W, P ∩ R, Q ∩ R] [R, P ∩ R ∩ W, Q ∩ R ∩ W] (by
    intro x; have := eR x; revert x; pws)
  have k1 := card_union_le (P ∩ Q) (R ∩ W)
  have k2 := card_union_le (P ∩ R) (Q ∩ W)
  have k3 := card_union_le (Q ∩ R) (P ∩ W)
  obtain ⟨F, hF⟩ : ∃ F, F = (P ∪ Q) \ ((P ∩ Q) ∪ R ∪ W) := ⟨_, rfl⟩
  have cF := pw [F, P ∩ Q, P ∩ Q, P ∩ R, Q ∩ R, P ∩ W, Q ∩ W] [P, Q, P ∩ R ∩ W, Q ∩ R ∩ W] (by
    subst hF
    intro x; have := eR x; have := eW x; revert x; pws)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at cRW cF
  rw [cR, eb, ed, eu, ev] at cRW
  rw [ep, eb, ed, eb', ed', cP, cQ, eu, ev] at cF
  rw [ep] at k1
  rw [eb, ed'] at k2
  rw [ed, eb'] at k3
  rw [eb] at r1 r3 r4
  rw [ed] at r2 r5
  rw [eb'] at w1 w3 w4
  rw [ed'] at w2 w5
  refine Γ.cover3 [P, Q, R, W] ((P ∩ Q) ∪ (R ∩ W)) ((P ∩ R) ∪ (Q ∩ W)) ((Q ∩ R) ∪ (P ∩ W)) ∅ F
    (by simp) (by simp) (by simp [hP, hQ, gR.mE, gW.mE]) (by omega) (by omega) (by omega)
    (by simp; omega) (by simp; omega) (fun x y h => ?_)
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at h
  subst hF
  have := eR x
  have := eR y
  have := eW x
  have := eW y
  simp only [mem_union, mem_inter, mem_sdiff, notMem_empty]
  grind

end Six
