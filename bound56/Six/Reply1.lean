import Six.Gap

/-!
# The first reply `R` to the minimising triple `B, C, E`

Part of a formalisation of the bound `τ ≤ ⌈5k/6⌉ + 1` of L. López Sanz (project direction) and OpenAI Codex
(mathematics), "A 5/6 bound for uniform families with property (7,2)", repository
`llopez-s/erdos-644-adaptive`, folder `sixth` (Section "A reply to the minimizing triple").  The Lean text is ours.
-/

namespace Six

open Finset

set_option maxHeartbeats 2000000

variable {α : Type*} [DecidableEq α] {Γ : Ctx α} {B C E R : Finset α}

/-- what is known of the first reply: `x = |BE|`, `y = |BC|`, `z = |CE|`, `h = |BR|`, `c = |CR|`,
`g = |CER|`, `a = |(E ∖ (B ∪ C))R|` -/
structure Rep1 (Γ : Ctx α) (B C E R : Finset α) (x y z h c g a : ℕ) : Prop where
  m : R ∈ Γ.H
  missY : ∀ u ∈ R, u ∈ B → u ∈ C → False
  missD : ∀ u ∈ R, u ∈ B → u ∉ E → False
  eh : (B ∩ R).card = h
  ec : (C ∩ R).card = c
  eg : (C ∩ E ∩ R).card = g
  ea : ((E \ (B ∪ C)) ∩ R).card = a
  zlo : 6 * x < Γ.k + 6 * z
  hlt : 6 * h + 3 * Γ.k < 6 * y + 6 * c
  cx : x ≤ c
  cle : c + y + z ≤ Γ.k + g
  gle : 6 * g + 6 * x ≤ 6 * z + Γ.k
  ale : a + x + z ≤ Γ.k
  sum : h + c + a ≤ Γ.k

theorem exists_rep1 (hc : Chosen Γ B C E) : ∃ R h c g a,
    Rep1 Γ B C E R (B ∩ E).card (B ∩ C).card (C ∩ E).card h c g a := by
  have hM1 := Γ.hM1
  have hM2 := Γ.hM2
  have hylb := hc.ylb
  have hxy := hc.xy
  have hyx := hc.yx
  have hzy := hc.zy
  have hzw := hc.zw
  have cg := hc.g.cards
  have hk := Γ.hk
  have mB := hc.g.mA
  have mC := hc.g.mB
  have mE := hc.g.mE
  have e0 := hc.g.e
  have cB := Γ.hu B mB
  have cC := Γ.hu C mC
  have cE := Γ.hu E mE
  obtain ⟨x, ex⟩ : ∃ n, (B ∩ E).card = n := ⟨_, rfl⟩
  obtain ⟨y, ey⟩ : ∃ n, (B ∩ C).card = n := ⟨_, rfl⟩
  obtain ⟨z, ez⟩ : ∃ n, (C ∩ E).card = n := ⟨_, rfl⟩
  rw [ex, ey, ez] at cg
  rw [ey] at hylb
  rw [ex, ey] at hxy hyx
  rw [ey, ez] at hzy
  rw [ex, ey, ez] at hzw
  rw [ex, ey, ez]
  obtain ⟨cg1, cg2, cg3⟩ := cg
  have hk7 : 7 ≤ Γ.k := by
    by_contra hcon
    have : Γ.k = 1 ∨ Γ.k = 2 ∨ Γ.k = 3 ∨ Γ.k = 4 ∨ Γ.k = 5 ∨ Γ.k = 6 := by omega
    rcases this with h | h | h | h | h | h <;> rw [h] at hxy hylb <;> omega
  -- the request
  obtain ⟨r, hr⟩ : ∃ r, r + 1 + Γ.k = Γ.M + x := ⟨Γ.M + x - 1 - Γ.k, by omega⟩
  obtain ⟨S1, a1, a2⟩ := exists_subset_card_eq (s := C ∩ E) (n := min r z) (by omega)
  obtain ⟨S2, b1, b2⟩ := exists_subset_card_eq (s := C \ (B ∪ E)) (n := r - z) (by omega)
  obtain ⟨S3, c1, c2⟩ := exists_subset_card_eq (s := B ∩ E) (n := 1) (by omega)
  obtain ⟨R, hR, hav⟩ := Γ.hav (((((B ∩ C) ∪ (B \ (C ∪ E))) ∪ S1) ∪ S2) ∪ S3) (by
    have u1 := card_union_le ((((B ∩ C) ∪ (B \ (C ∪ E))) ∪ S1) ∪ S2) S3
    have u2 := card_union_le (((B ∩ C) ∪ (B \ (C ∪ E))) ∪ S1) S2
    have u3 := card_union_le ((B ∩ C) ∪ (B \ (C ∪ E))) S1
    have u4 := card_union_le (B ∩ C) (B \ (C ∪ E))
    omega)
  have missY : ∀ u ∈ R, u ∈ B → u ∈ C → False := fun u hu a b => hav u hu (by simp [a, b])
  have missD : ∀ u ∈ R, u ∈ B → u ∉ E → False := fun u hu a b => by
    by_cases h : u ∈ C
    · exact missY u hu a h
    · exact hav u hu (by simp [a, b, h])
  have k1 := card_avoid (W := R) a1 (fun u hu h => hav u hu (by simp [h]))
  have k2 := card_avoid (W := R) b1 (fun u hu h => hav u hu (by simp [h]))
  have k3 := card_avoid (W := R) c1 (fun u hu h => hav u hu (by simp [h]))
  have cR := Γ.hu R hR
  clear hav
  have eBR : B ∩ E ∩ R = B ∩ R := by
    ext u; have := missD u; simp only [mem_inter]; tauto
  have eCR := pw [C ∩ R] [C ∩ E ∩ R, (C \ (B ∪ E)) ∩ R] (by intro u; have := missY u; revert u; pws)
  have eR := pw [B ∩ R, C ∩ R, (E \ (B ∪ C)) ∩ R] [R] (by
    intro u; have := missY u; revert u; pws)
  have ea' : ((E \ (B ∪ C)) ∩ R).card ≤ (E \ (B ∪ C)).card := card_le_card inter_subset_left
  have eg' : (C ∩ E ∩ R).card ≤ (C ∩ R).card :=
    card_le_card (fun u hu => by simp only [mem_inter] at hu ⊢; tauto)
  have eb' : ((C \ (B ∪ E)) ∩ R).card ≤ (C \ (B ∪ E)).card := card_le_card inter_subset_left
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at eCR eR
  obtain ⟨h, eh⟩ : ∃ n, (B ∩ R).card = n := ⟨_, rfl⟩
  obtain ⟨c, ec⟩ : ∃ n, (C ∩ R).card = n := ⟨_, rfl⟩
  obtain ⟨g, eg⟩ : ∃ n, (C ∩ E ∩ R).card = n := ⟨_, rfl⟩
  obtain ⟨a, ea⟩ : ∃ n, ((E \ (B ∪ C)) ∩ R).card = n := ⟨_, rfl⟩
  rw [eBR, eh, ex, c2] at k3
  rw [eg, ez, a2] at k1
  rw [b2] at k2
  rw [ec, eg] at eCR
  rw [ec, eg] at eg'
  rw [eh, ec, ea, cR] at eR
  rw [ea] at ea'
  have gR : Good Γ B C R := ⟨mB, mC, hR, fun u a b c => missY u c a b⟩
  have cle : c + y + z ≤ Γ.k + g := by omega
  have cle' : 6 * c + 6 * x + 6 * y ≤ 7 * Γ.k := by omega
  have cx : x ≤ c := by
    by_contra hcon
    have m := hc.min B C R gR (by unfold mxT mx; omega)
    unfold mdT md mxT mx at m
    rw [ey, ex, eh, ec] at m
    have t := two_arms_lt gR
    rw [ey, eh, ec] at t
    have t := t (by omega) (by omega) (by omega)
    omega
  have hlt : 6 * h + 3 * Γ.k < 6 * y + 6 * c := by
    have := two_arms_lt gR
    rw [ey, eh, ec] at this
    have := this (by omega) (by omega) (by omega)
    omega
  have zlo : 6 * x < Γ.k + 6 * z := by
    by_contra hcon
    -- then `R` misses `C ∩ E` too
    have hg0 : g = 0 := by omega
    have missZ : ∀ u ∈ R, u ∈ C → u ∈ E → False := by
      intro u h1 h2 h3
      have : u ∈ C ∩ E ∩ R := by simp [h1, h2, h3]
      rw [hg0, card_eq_zero] at eg
      simp [eg] at this
    have ed : (B \ (C ∪ E)) ∩ R = ∅ := by
      refine eq_empty_of_forall_notMem fun u hu => ?_
      simp only [mem_inter, mem_sdiff, mem_union, not_or] at hu
      exact missD u hu.2 hu.1.1 hu.1.2.2
    have ec' : ((C \ (B ∪ E)) ∩ R).card = c := by
      rw [← ec]
      congr 1
      ext u; have := missZ u; have := missY u; simp only [mem_inter, mem_sdiff, mem_union]; tauto
    by_cases h1 : y + z + h ≤ Γ.M
    · exact rowII hc.g hR missY missZ (hh := h) (p := x) (q := y) (r := z) (a := c) (b := a) (d := 0)
        (by rw [eBR]; exact eh) ex ey ez ec' ea (by rw [ed]; rfl) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)
    · exact rowIII hc.g hR missY missZ (hh := h) (p := x) (q := y) (r := z) (a := c) (b := a) (d := 0)
        (by rw [eBR]; exact eh) ex ey ez ec' ea (by rw [ed]; rfl) (by omega) (by omega) (by omega)
        (by omega)
  exact ⟨R, h, c, g, a, hR, missY, missD, eh, ec, eg, ea, zlo, hlt, cx, cle, by omega, by omega,
    by omega⟩

end Six
