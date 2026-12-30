import Six.Reply2

/-!
# Comparisons (C1)-(C8) except (C4)

Part of a formalisation of the bound `τ ≤ ⌈5k/6⌉ + 1` of L. López Sanz (project direction) and OpenAI Codex
(mathematics), "A 5/6 bound for uniform families with property (7,2)", repository
`llopez-s/erdos-644-adaptive`, folder `sixth` (Section "Comparing replies").  The Lean text is ours; the
fractional assignment for (C3) is replaced by an explicit integer one.
-/

namespace Six

open Finset

set_option maxHeartbeats 4000000

variable {α : Type*} [DecidableEq α] {Γ : Ctx α} {B C E R W : Finset α}
  {x y z h c g a b V Y Z J L : ℕ}

/-- unfold the covering condition and finish by cases -/
macro "covs" : tactic => `(tactic| (
  simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.notMem_empty]
  grind))

theorem c1 (q : Conf Γ B C E R W x y z h c g a b V Y Z J L) (h1 : y + a + g ≤ Γ.M)
    (h2 : y + a + 2 * g + h + b + Z ≤ 2 * Γ.M) : False := by
  have hM1 := Γ.hM1
  have hxy := q.ch.xy
  have hylb := q.ch.ylb
  have hyx := q.ch.yx
  rw [q.ex, q.ey] at hxy hyx
  rw [q.ey] at hylb
  have e0 := q.ch.g.e
  have mY := q.r1.missY
  have mD := q.r1.missD
  have mX := q.missX
  have mU := q.missU
  have mR := q.missR
  have u1 := card_union_le ((B ∩ C) ∪ ((E \ (B ∪ C)) ∩ R)) (C ∩ E ∩ R)
  have u2 := card_union_le (B ∩ C) ((E \ (B ∪ C)) ∩ R)
  have u3 := card_union_le ((B ∩ C ∩ W) ∪ (B ∩ R)) (C ∩ E ∩ W)
  have u4 := card_union_le (B ∩ C ∩ W) (B ∩ R)
  rw [q.ey, q.r1.ea] at u2
  rw [q.r1.eg] at u1
  rw [q.eY, q.r1.eh] at u4
  rw [q.eZ] at u3
  have edw := q.edw
  have Y2 := q.Y2
  have Zx := q.Zx
  have hlt := q.r1.hlt
  have cle := q.r1.cle
  have gle := q.r1.gle
  have hc' := q.r1.zlo
  have hzw := q.ch.zw
  rw [q.ex, q.ey, q.ez] at hzw
  by_cases hd : y + a + g + (b - Y) ≤ Γ.M
  · have u5 := card_union_le ((B ∩ C) ∪ ((E \ (B ∪ C)) ∩ R) ∪ (C ∩ E ∩ R)) ((B \ (C ∪ E)) ∩ W)
    refine Γ.cover2 [B, C, E, R, W]
      ((B ∩ C) ∪ ((E \ (B ∪ C)) ∩ R) ∪ (C ∩ E ∩ R) ∪ ((B \ (C ∪ E)) ∩ W))
      ((B ∩ C ∩ W) ∪ (B ∩ R) ∪ (C ∩ E ∩ W)) ∅ (by simp) (by simp)
      (by simp [q.ch.g.mA, q.ch.g.mB, q.ch.g.mE, q.r1.m, q.m]) (by omega) (by omega)
      (by simp only [card_empty]; omega) (fun u v hh => ?_)
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hh
    have := e0 u; have := e0 v; have := mY u; have := mY v; have := mD u; have := mD v
    have := mX u; have := mX v; have := mU u; have := mU v; have := mR u; have := mR v
    covs
  · have u5 := card_union_le ((B ∩ C ∩ W) ∪ (B ∩ R) ∪ (C ∩ E ∩ W)) (C ∩ E ∩ R)
    rw [q.r1.eg] at u5
    refine Γ.cover2 [B, C, E, R, W]
      ((B ∩ C) ∪ ((E \ (B ∪ C)) ∩ R) ∪ (C ∩ E ∩ R))
      ((B ∩ C ∩ W) ∪ (B ∩ R) ∪ (C ∩ E ∩ W) ∪ (C ∩ E ∩ R)) ((B \ (C ∪ E)) ∩ W) (by simp) (by simp)
      (by simp [q.ch.g.mA, q.ch.g.mB, q.ch.g.mE, q.r1.m, q.m]) (by omega) (by omega)
      (by omega) (fun u v hh => ?_)
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hh
    have := e0 u; have := e0 v; have := mY u; have := mY v; have := mD u; have := mD v
    have := mX u; have := mX v; have := mU u; have := mU v; have := mR u; have := mR v
    covs

theorem c2 (q : Conf Γ B C E R W x y z h c g a b V Y Z J L) (h1 : y + g + b + J ≤ Γ.M + Y)
    (h2 : y + g + b + h + Z + a ≤ 2 * Γ.M) (h3 : Y + h + Z ≤ Γ.M) : False := by
  have e0 := q.ch.g.e
  have mY := q.r1.missY
  have mD := q.r1.missD
  have mX := q.missX
  have mU := q.missU
  have mR := q.missR
  have u1 := card_union_le ((B ∩ C) ∪ ((E \ (B ∪ C)) ∩ R ∩ W)) (C ∩ E ∩ R)
  have u2 := card_union_le (B ∩ C) ((E \ (B ∪ C)) ∩ R ∩ W)
  have u3 := card_union_le ((B ∩ C ∩ W) ∪ (B ∩ R)) (C ∩ E ∩ W)
  have u4 := card_union_le (B ∩ C ∩ W) (B ∩ R)
  have u5 := card_union_le ((B ∩ C) ∪ ((E \ (B ∪ C)) ∩ R ∩ W) ∪ (C ∩ E ∩ R)) ((B \ (C ∪ E)) ∩ W)
  have u6 := card_sdiff_add_card_inter ((E \ (B ∪ C)) ∩ R) W
  rw [q.eJ, q.r1.ea] at u6
  rw [q.ey, q.eJ] at u2
  rw [q.r1.eg] at u1
  rw [q.eY, q.r1.eh] at u4
  rw [q.eZ] at u3
  have edw := q.edw
  refine Γ.cover2 [B, C, E, R, W]
    ((B ∩ C) ∪ ((E \ (B ∪ C)) ∩ R ∩ W) ∪ (C ∩ E ∩ R) ∪ ((B \ (C ∪ E)) ∩ W))
    ((B ∩ C ∩ W) ∪ (B ∩ R) ∪ (C ∩ E ∩ W)) (((E \ (B ∪ C)) ∩ R) \ W) (by simp) (by simp)
    (by simp [q.ch.g.mA, q.ch.g.mB, q.ch.g.mE, q.r1.m, q.m]) (by omega) (by omega)
    (by omega) (fun u v hh => ?_)
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hh
  have := e0 u; have := e0 v; have := mY u; have := mY v; have := mD u; have := mD v
  have := mX u; have := mX v; have := mU u; have := mU v; have := mR u; have := mR v
  covs

theorem c3 (q : Conf Γ B C E R W x y z h c g a b V Y Z J L) (h1 : 3 * (y + Y) ≤ 2 * Γ.k) : False := by
  have hM1 := Γ.hM1
  have hxy := q.ch.xy
  have hylb := q.ch.ylb
  have hyx := q.ch.yx
  have hzw := q.ch.zw
  have cg := q.ch.g.cards
  rw [q.ex, q.ey] at hxy hyx
  rw [q.ey] at hylb
  rw [q.ex, q.ey, q.ez] at hzw cg
  have zlo := q.r1.zlo
  have e0 := q.ch.g.e
  have mX := q.missX
  have mU := q.missU
  have u0 := card_sdiff_add_card_inter (B ∩ C) W
  rw [q.eY, q.ey] at u0
  have ex := q.ex
  have eY := q.eY
  have ey := q.ey
  have ez := q.ez
  have mB := q.ch.g.mA
  have mC := q.ch.g.mB
  have mE := q.ch.g.mE
  have mW := q.m
  clear q
  obtain ⟨cg1, cg2, cg3⟩ := cg
  obtain ⟨v, ev⟩ : ∃ n, (E \ (B ∪ C)).card = n := ⟨_, rfl⟩
  rw [ev] at cg3
  obtain ⟨ξ, hξ⟩ : ∃ n, n = x + z + Y - Γ.M := ⟨_, rfl⟩
  obtain ⟨ν, hν⟩ : ∃ n, n = ξ + y + v - Γ.M := ⟨_, rfl⟩
  obtain ⟨X2, a1, a2⟩ := exists_subset_card_eq (s := B ∩ E) (n := ξ) (by omega)
  obtain ⟨V2, b1, b2⟩ := exists_subset_card_eq (s := E \ (B ∪ C)) (n := ν) (by omega)
  have a3 := card_sdiff_add_card_eq_card a1
  have b3 := card_sdiff_add_card_eq_card b1
  have u1 := card_union_le (((B ∩ E) \ X2) ∪ (C ∩ E) ∪ (B ∩ C ∩ W)) V2
  have u2 := card_union_le (((B ∩ E) \ X2) ∪ (C ∩ E)) (B ∩ C ∩ W)
  have u3 := card_union_le ((B ∩ E) \ X2) (C ∩ E)
  have u4 := card_union_le (X2 ∪ (C ∩ E)) V2
  have u5 := card_union_le X2 (C ∩ E)
  have u6 := card_union_le (X2 ∪ (B ∩ C)) ((E \ (B ∪ C)) \ V2)
  have u7 := card_union_le X2 (B ∩ C)
  have u8 := card_union_le ((B ∩ C) \ W) (B \ (C ∪ E))
  refine Γ.cover3 [B, C, E, W] (((B ∩ E) \ X2) ∪ (C ∩ E) ∪ (B ∩ C ∩ W) ∪ V2)
    (X2 ∪ (C ∩ E) ∪ V2) (X2 ∪ (B ∩ C) ∪ ((E \ (B ∪ C)) \ V2)) (((B ∩ C) \ W) ∪ (B \ (C ∪ E))) ∅
    (by simp) (by simp) (by simp [mB, mC, mE, mW]) (by omega) (by omega)
    (by omega) (by omega) (by simp only [card_empty]; omega) (fun u v hh => ?_)
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hh
  have := e0 u; have := e0 v; have := mX u; have := mX v; have := mU u; have := mU v
  have := @a1 u; have := @a1 v; have := @b1 u; have := @b1 v
  simp only [mem_inter, mem_union, mem_sdiff] at *
  covs

theorem c5 (q : Conf Γ B C E R W x y z h c g a b V Y Z J L) (h1 : 6 * (z + Y + Z) ≤ 4 * Γ.k) :
    False := by
  have hM1 := Γ.hM1
  have hxy := q.ch.xy
  have hylb := q.ch.ylb
  have hyx := q.ch.yx
  have hzw := q.ch.zw
  have cg := q.ch.g.cards
  rw [q.ex, q.ey] at hxy hyx
  rw [q.ey] at hylb
  rw [q.ex, q.ey, q.ez] at hzw cg
  have zlo := q.r1.zlo
  have Y2 := q.Y2
  have e0 := q.ch.g.e
  have mX := q.missX
  have mU := q.missU
  have u0 := card_sdiff_add_card_inter (B ∩ C) W
  rw [q.eY, q.ey] at u0
  have u1 := card_union_le ((B ∩ E) ∪ (B ∩ C ∩ W)) (C ∩ E ∩ W)
  have u2 := card_union_le (B ∩ E) (B ∩ C ∩ W)
  have u3 := card_union_le ((C ∩ E) ∪ (B \ (C ∪ E))) (B ∩ C ∩ W)
  have u4 := card_union_le (C ∩ E) (B \ (C ∪ E))
  have u5 := card_union_le (B ∩ C) (E \ (B ∪ C))
  rw [q.ex, q.eY] at u2
  rw [q.eZ] at u1
  rw [q.eY] at u3
  rw [q.ez] at u4
  rw [q.ey] at u5
  refine Γ.cover3 [B, C, E, W] ((B ∩ E) ∪ (B ∩ C ∩ W) ∪ (C ∩ E ∩ W))
    ((C ∩ E) ∪ (B \ (C ∪ E)) ∪ (B ∩ C ∩ W)) ((B ∩ C) ∪ (E \ (B ∪ C))) ((B ∩ C) \ W) ∅
    (by simp) (by simp) (by simp [q.ch.g.mA, q.ch.g.mB, q.ch.g.mE, q.m]) (by omega) (by omega)
    (by omega) (by omega) (by simp only [card_empty]; omega) (fun u v hh => ?_)
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hh
  have := e0 u; have := e0 v; have := mX u; have := mX v; have := mU u; have := mU v
  covs

theorem c6 (q : Conf Γ B C E R W x y z h c g a b V Y Z J L) (h1 : y + V + Z ≤ Γ.M)
    (h2 : z + b ≤ Γ.M) (h3 : 12 * (Y + Z) ≤ 6 * x + 3 * Γ.k) : False := by
  have hM1 := Γ.hM1
  have hxy := q.ch.xy
  have hyx := q.ch.yx
  have cg := q.ch.g.cards
  rw [q.ex, q.ey] at hxy hyx
  rw [q.ex, q.ey, q.ez] at cg
  have e0 := q.ch.g.e
  have mX := q.missX
  have mU := q.missU
  have edw := q.edw
  have w1 := card_sdiff_add_card_inter (B \ (C ∪ E)) W
  have w2 := card_sdiff_add_card_inter (E \ (B ∪ C)) W
  rw [q.eV] at w2
  have u1 := card_union_le (B ∩ C ∩ W) (C ∩ E ∩ W)
  have u3 := card_union_le ((C ∩ E) ∪ ((B \ (C ∪ E)) ∩ W)) (B ∩ C ∩ W)
  have u4 := card_union_le (C ∩ E) ((B \ (C ∪ E)) ∩ W)
  have u5 := card_union_le ((B ∩ C) ∪ ((E \ (B ∪ C)) ∩ W)) (C ∩ E ∩ W)
  have u6 := card_union_le (B ∩ C) ((E \ (B ∪ C)) ∩ W)
  have u7 := card_union_le ((B ∩ E) ∪ ((B \ (C ∪ E)) \ W)) ((E \ (B ∪ C)) \ W)
  have u8 := card_union_le (B ∩ E) ((B \ (C ∪ E)) \ W)
  rw [q.eY, q.eZ] at u1
  rw [q.eY] at u3
  rw [q.ez] at u4
  rw [q.ey, q.eV] at u6
  rw [q.eZ] at u5
  rw [q.ex] at u8
  refine Γ.cover3 [B, C, E, W] ((B ∩ C ∩ W) ∪ (C ∩ E ∩ W))
    ((C ∩ E) ∪ ((B \ (C ∪ E)) ∩ W) ∪ (B ∩ C ∩ W)) ((B ∩ C) ∪ ((E \ (B ∪ C)) ∩ W) ∪ (C ∩ E ∩ W))
    ∅ ((B ∩ E) ∪ ((B \ (C ∪ E)) \ W) ∪ ((E \ (B ∪ C)) \ W))
    (by simp) (by simp) (by simp [q.ch.g.mA, q.ch.g.mB, q.ch.g.mE, q.m]) (by omega) (by omega)
    (by omega) (by simp only [card_empty]; omega) (by simp only [card_empty]; omega) (fun u v hh => ?_)
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hh
  have := e0 u; have := e0 v; have := mX u; have := mX v; have := mU u; have := mU v
  covs

theorem c7 (q : Conf Γ B C E R W x y z h c g a b V Y Z J L) (h1 : c + b ≤ Γ.M)
    (h2 : Y + h + Z ≤ Γ.M) (h3 : J + L + y ≤ Γ.M)
    (h4 : Y + Γ.k + b + Z + y ≤ 3 * Γ.M) : False := by
  have e0 := q.ch.g.e
  have mY := q.r1.missY
  have mD := q.r1.missD
  have mX := q.missX
  have mU := q.missU
  have mR := q.missR
  have cR := Γ.hu R q.r1.m
  have k1 := pwe [R \ (B ∪ C ∪ W), B ∩ R, C ∩ R, R ∩ W] [R] (by
    intro u; have := mX u; have := mU u; have := mR u; have := mY u; have := mD u; revert u; pws)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at k1
  rw [q.r1.eh, q.r1.ec, q.erw, cR] at k1
  have u1 := card_union_le (C ∩ R) (B ∩ W)
  have u2 := card_union_le (B ∩ R) (C ∩ W)
  have u3 := card_union_le (R ∩ W) (B ∩ C)
  rw [q.r1.ec, q.eb] at u1
  rw [q.r1.eh, q.ecw] at u2
  rw [q.erw, q.ey] at u3
  refine Γ.cover3 [B, C, R, W] ((C ∩ R) ∪ (B ∩ W)) ((B ∩ R) ∪ (C ∩ W)) ((R ∩ W) ∪ (B ∩ C)) ∅
    (R \ (B ∪ C ∪ W))
    (by simp) (by simp) (by simp [q.ch.g.mA, q.ch.g.mB, q.r1.m, q.m]) (by omega) (by omega)
    (by omega) (by simp only [card_empty]; omega) (by simp only [card_empty]; omega) (fun u v hh => ?_)
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hh
  have := e0 u; have := e0 v; have := mY u; have := mY v; have := mD u; have := mD v
  have := mX u; have := mX v; have := mU u; have := mU v; have := mR u; have := mR v
  covs

theorem c8 (q : Conf Γ B C E R W x y z h c g a b V Y Z J L) (h1 : b + J + L + y ≤ Γ.M + Y)
    (h2 : Y + h + Z ≤ Γ.M) (h3 : 2 * b + J + L + y + c ≤ 2 * Γ.M + Y)
    (h4 : Γ.k + 2 * b + y + Z ≤ 3 * Γ.M) : False := by
  have e0 := q.ch.g.e
  have mY := q.r1.missY
  have mD := q.r1.missD
  have mX := q.missX
  have mU := q.missU
  have mR := q.missR
  have cR := Γ.hu R q.r1.m
  have edw := q.edw
  have k1 := pwe [R \ (B ∪ C ∪ W), B ∩ R, C ∩ R, R ∩ W] [R] (by
    intro u; have := mX u; have := mU u; have := mR u; have := mY u; have := mD u; revert u; pws)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at k1
  rw [q.r1.eh, q.r1.ec, q.erw, cR] at k1
  have u1 := card_union_le ((R ∩ W) ∪ (B ∩ C)) ((B \ (C ∪ E)) ∩ W)
  have u2 := card_union_le (B ∩ R) (C ∩ W)
  have u3 := card_union_le (R ∩ W) (B ∩ C)
  rw [q.r1.eh, q.ecw] at u2
  rw [q.erw, q.ey] at u3
  have eb := q.eb
  have ec := q.r1.ec
  have hM1 := Γ.hM1
  have Y2 := q.Y2
  have bD := q.bD
  have hylb := q.ch.ylb
  have hyx := q.ch.yx
  rw [q.ex, q.ey] at hyx
  rw [q.ey] at hylb
  refine Γ.cover3 [B, C, R, W] ((R ∩ W) ∪ (B ∩ C) ∪ ((B \ (C ∪ E)) ∩ W)) (B ∩ W) 
    ((B ∩ R) ∪ (C ∩ W)) (C ∩ R)
    (R \ (B ∪ C ∪ W))
    (by simp) (by simp) (by simp [q.ch.g.mA, q.ch.g.mB, q.r1.m, q.m]) (by omega) (by omega)
    (by omega) (by omega) (by omega) (fun u v hh => ?_)
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hh
  have := e0 u; have := e0 v; have := mY u; have := mY v; have := mD u; have := mD v
  have := mX u; have := mX v; have := mU u; have := mU v; have := mR u; have := mR v
  covs

end Six
