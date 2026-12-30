import Six.Reply2

/-!
# Comparison (C4): a fifth edge after two replies avoiding `B ∩ E`

Part of a formalisation of the bound `τ ≤ ⌈5k/6⌉ + 1` of L. López Sanz (project direction) and OpenAI Codex
(mathematics), "A 5/6 bound for uniform families with property (7,2)", repository
`llopez-s/erdos-644-adaptive`, folder `sixth` (Lemma "yard").  The Lean text is ours.
-/

namespace Six

open Finset

set_option maxHeartbeats 2000000

variable {α : Type*} [DecidableEq α] {Γ : Ctx α} {B C E R W : Finset α}
  {x y z h c g a b V Y Z J L : ℕ}

/-- the cover used once the reply `H` is known -/
theorem c4_cover (q : Conf Γ B C E R W x y z h c g a b V Y Z J L) {H : Finset α} (hH : H ∈ Γ.H)
    (mCW : ∀ u ∈ H, u ∈ C → u ∈ W → False) {b' d' i' : ℕ}
    (eb' : (B ∩ H).card = b') (ed' : (E ∩ H).card = d') (ei' : (B ∩ E ∩ H).card = i')
    (h1 : Y + d' ≤ Γ.M) (h2 : z + V + b' ≤ Γ.M)
    (h3 : y + z + V + d' + i' + ((B \ (C ∪ E)) ∩ (W ∪ H)).card ≤ 2 * Γ.M) : False := by
  have e0 := q.ch.g.e
  have mX := q.missX
  have mU := q.missU
  have u1 := card_union_le (B ∩ C ∩ W) (E ∩ H)
  have u2 := card_union_le ((C ∩ E) ∪ ((E \ (B ∪ C)) ∩ W)) (B ∩ H)
  have u3 := card_union_le (C ∩ E) ((E \ (B ∪ C)) ∩ W)
  rw [q.eY, ed'] at u1
  rw [eb'] at u2
  rw [q.ez, q.eV] at u3
  have k1 := pw [((B ∩ C) \ (W ∪ H)) ∪ (((B \ (C ∪ E)) ∩ W) \ H), B ∩ C ∩ W, B ∩ H]
    [B ∩ C, B ∩ E ∩ H, (B \ (C ∪ E)) ∩ (W ∪ H)] (by
    intro u; have := e0 u; have := mCW u; revert u; pwc)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at k1
  rw [q.eY, eb', q.ey, ei'] at k1
  refine Γ.cover2 [B, C, E, W, H] ((B ∩ C ∩ W) ∪ (E ∩ H))
    ((C ∩ E) ∪ ((E \ (B ∪ C)) ∩ W) ∪ (B ∩ H)) (((B ∩ C) \ (W ∪ H)) ∪ (((B \ (C ∪ E)) ∩ W) \ H))
    (by simp) (by simp) (by simp [q.ch.g.mA, q.ch.g.mB, q.ch.g.mE, q.m, hH]) (by omega) (by omega)
    (by omega) (fun u v hh => ?_)
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hh
  have := e0 u; have := e0 v; have := mCW u; have := mCW v
  have := mX u; have := mX v; have := mU u; have := mU v
  simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
  grind

theorem c4 (q : Conf Γ B C E R W x y z h c g a b V Y Z J L) (h1 : 6 * (V + Z + z) ≤ 4 * Γ.k)
    (h2 : 6 * (z + V + Y) ≤ 6 * x + 3 * Γ.k)
    (h3 : 6 * (z + V) + 3 * y + 3 * b ≤ 3 * x + 3 * Y + 4 * Γ.k) : False := by
  have hM1 := Γ.hM1
  have hM2 := Γ.hM2
  have hxy := q.ch.xy
  have hylb := q.ch.ylb
  have hyx := q.ch.yx
  have hzw := q.ch.zw
  have cg := q.ch.g.cards
  rw [q.ex, q.ey] at hxy hyx
  rw [q.ey] at hylb
  rw [q.ex, q.ey, q.ez] at hzw cg
  obtain ⟨cg1, cg2, cg3⟩ := cg
  have zlo := q.r1.zlo
  have Y2 := q.Y2
  have bD := q.bD
  have Zx := q.Zx
  have edw := q.edw
  have e0 := q.ch.g.e
  have mX := q.missX
  have mU := q.missU
  have mB := q.ch.g.mA
  have mC := q.ch.g.mB
  have mE := q.ch.g.mE
  have cB := Γ.hu B mB
  have cE := Γ.hu E mE
  have ecw := q.ecw
  have mk : Γ.M ≤ Γ.k := q.ch.leK
  have yY : Y ≤ b := by omega
  by_cases hs : Γ.M ≤ x + Y + Z
  · obtain ⟨s0, hs0⟩ : ∃ n, n + Y + Z = Γ.M := ⟨Γ.M - Y - Z, by
      have : Y + Z ≤ Γ.M := by linarith
      clear * - this; omega⟩
    obtain ⟨S, a1, a2⟩ := exists_subset_card_eq (s := B ∩ E) (n := s0) (by rw [q.ex]; linarith)
    obtain ⟨H, hH, hav⟩ := Γ.hav ((C ∩ W) ∪ S) (by
      have := card_union_le (C ∩ W) S
      omega)
    have mCW : ∀ u ∈ H, u ∈ C → u ∈ W → False := fun u h1 h2 h3 => hav u h1 (by simp [h2, h3])
    have mS : ∀ u ∈ H, u ∉ S := fun u h1 h2 => hav u h1 (by simp [h2])
    clear hav
    have k1 := card_avoid (W := H) a1 mS
    have k2 := pw [B ∩ H, S, B ∩ C ∩ W] [B] (by
      intro u; have := mCW u; have := mS u; have := e0 u; have := @a1 u
      simp only [mem_inter] at this
      revert u; pwc)
    have k3 := pw [E ∩ H, S, C ∩ E ∩ W] [E] (by
      intro u; have := mCW u; have := mS u; have := e0 u; have := @a1 u
      simp only [mem_inter] at this
      revert u; pwc)
    have k4 : ((B \ (C ∪ E)) ∩ (W ∪ H)).card ≤ (B \ (C ∪ E)).card := card_le_card inter_subset_left
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at k2 k3
    rw [a2, q.eY, cB] at k2
    rw [a2, q.eZ, cE] at k3
    rw [a2, q.ex] at k1
    exact c4_cover q hH mCW rfl rfl rfl (by linarith) (by linarith) (by linarith)
  · obtain ⟨ξ, hξ, hξ', hξ0⟩ : ∃ n, z + V + Γ.k ≤ n + x + Y + Γ.M ∧ n + 2 * Z ≤ 2 * Γ.M ∧
        (n = 0 ∨ n + x + Y + Γ.M = z + V + Γ.k) := by
      refine ⟨z + V + Γ.k - (x + Y + Γ.M), by omega, ?_, by omega⟩
      have : z + V + Γ.k + 2 * Z ≤ x + Y + Γ.M + 2 * Γ.M := by linarith
      have : 2 * Z ≤ 2 * Γ.M := by linarith
      omega
    have f1 : ξ + x + Y + Z ≤ Γ.M := by
      rcases hξ0 with h | h
      · rw [h]; clear * - hs; omega
      · linarith
    obtain ⟨m0, hm0⟩ : ∃ n, n + ξ + x + Y + Z = Γ.M :=
      ⟨Γ.M - (ξ + x + Y + Z), by clear * - f1; omega⟩
    have f2 : 2 * Y + Γ.k + ξ ≤ 2 * Γ.M := by
      rcases hξ0 with h | h <;> linarith
    have d1 := pwe [B \ (E ∪ (C ∩ W)), B ∩ E, B ∩ C ∩ W] [B] (by
      intro u; have := e0 u; revert u; pwc)
    have d2 := pwe [E \ (B ∪ (C ∩ W)), B ∩ E, C ∩ E ∩ W] [E] (by
      intro u; have := e0 u; revert u; pwc)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at d1 d2
    rw [q.ex, q.eY, cB] at d1
    rw [q.ex, q.eZ, cE] at d2
    obtain ⟨S1, a1, a2, a3⟩ := prio (B \ (E ∪ (C ∩ W))) ((B \ (C ∪ E)) \ W) ξ
      (fun u hu => by simp only [mem_sdiff, mem_union, mem_inter] at hu ⊢; tauto) (by linarith)
    obtain ⟨S2, b1, b2⟩ := exists_subset_card_eq (s := E \ (B ∪ (C ∩ W)))
      (n := m0) (by linarith)
    obtain ⟨H, hH, hav⟩ := Γ.hav (((B ∩ E) ∪ (C ∩ W)) ∪ S1 ∪ S2) (by
      have := card_union_le (((B ∩ E) ∪ (C ∩ W)) ∪ S1) S2
      have := card_union_le ((B ∩ E) ∪ (C ∩ W)) S1
      have := card_union_le (B ∩ E) (C ∩ W)
      have := q.ex
      linarith)
    have mCW : ∀ u ∈ H, u ∈ C → u ∈ W → False := fun u h1 h2 h3 => hav u h1 (by simp [h2, h3])
    have mBE : ∀ u ∈ H, u ∈ B → u ∈ E → False := fun u h1 h2 h3 => hav u h1 (by simp [h2, h3])
    have mS1 : ∀ u ∈ H, u ∉ S1 := fun u h1 h2 => hav u h1 (by simp [h2])
    have mS2 : ∀ u ∈ H, u ∉ S2 := fun u h1 h2 => hav u h1 (by simp [h2])
    clear hav
    have k1 := card_avoid (W := H) a1 mS1
    have k2 := card_avoid (W := H) b1 mS2
    have g1 : B \ (E ∪ (C ∩ W)) ∩ H = B ∩ H := by
      ext u; have := mCW u; have := mBE u; simp only [mem_inter, mem_sdiff, mem_union]; tauto
    have g2 : E \ (B ∪ (C ∩ W)) ∩ H = E ∩ H := by
      ext u; have := mCW u; have := mBE u; simp only [mem_inter, mem_sdiff, mem_union]; tauto
    have g3 : B ∩ E ∩ H = ∅ := by
      refine eq_empty_of_forall_notMem fun u hu => ?_
      simp only [mem_inter] at hu
      exact mBE u hu.2 hu.1.1 hu.1.2
    rw [g1, a2] at k1
    rw [g2, b2] at k2
    have w1 := card_sdiff_add_card_inter (B \ (C ∪ E)) W
    -- the points of the private part of `B` in `W ∪ H`
    have key : ((B \ (C ∪ E)) ∩ (W ∪ H)).card + ξ ≤ (B \ (C ∪ E)).card ∨
        (((B \ (C ∪ E)) ∩ (W ∪ H)).card ≤ ((B \ (C ∪ E)) ∩ W).card ∧
          ((B \ (C ∪ E)) \ W).card ≤ ξ) := by
      rcases a3 with h | h
      · right
        refine ⟨card_le_card fun u hu => ?_, a2 ▸ card_le_card h⟩
        have := mS1 u
        have := @h u
        simp only [mem_inter, mem_sdiff, mem_union] at hu this ⊢
        tauto
      · left
        rw [← a2]
        have := pw [(B \ (C ∪ E)) ∩ (W ∪ H), S1] [B \ (C ∪ E)] (by
          intro u; have := mS1 u; have := @h u
          simp only [mem_sdiff, mem_union] at this
          revert u; pwc)
        simpa using this
    refine c4_cover q hH mCW rfl rfl (i' := 0) (by rw [g3]; exact card_empty) (by linarith) (by linarith) ?_
    rcases key with h | ⟨h, h'⟩
    · linarith
    · rcases hξ0 with h0 | h0 <;> linarith

end Six
