import Six.Colour

/-!
# Condition (C9): one reply with two forced contacts

Part of a formalisation of the bound `τ ≤ ⌈5k/6⌉ + 1` of L. López Sanz (project direction) and OpenAI Codex
(mathematics), "A 5/6 bound for uniform families with property (7,2)", repository
`llopez-s/erdos-644-adaptive`, folder `sixth` (Lemma "extra").  The Lean text is ours.
-/

namespace Six

open Finset

set_option maxHeartbeats 2000000

variable {α : Type*} [DecidableEq α] {Γ : Ctx α} {B C E R W : Finset α}
  {x y z h c g a b V Y Z J L : ℕ}

/-- first contact -/
theorem c9_first (q : Conf Γ B C E R W x y z h c g a b V Y Z J L) {H : Finset α} (hH : H ∈ Γ.H)
    (mZ : ∀ u ∈ H, u ∈ C → u ∈ E → False) {hx hy bH cH eH : ℕ}
    (e1 : (B ∩ E ∩ H).card = hx) (e2 : (B ∩ C ∩ H).card = hy) (e3 : (B ∩ H).card = bH)
    (e4 : (C ∩ H).card = cH) (e5 : (E ∩ H).card = eH)
    (h1 : x + cH ≤ Γ.M) (h2 : y + eH ≤ Γ.M) (h3 : z + bH ≤ Γ.M)
    (h4 : 3 * Γ.k + 2 * (hx + hy) ≤ 3 * Γ.M + x + y + z) : False := by
  have e0 := q.ch.g.e
  have cB := Γ.hu B q.ch.g.mA
  have cC := Γ.hu C q.ch.g.mB
  have cE := Γ.hu E q.ch.g.mE
  have u1 := card_union_le (B ∩ E) (C ∩ H)
  have u2 := card_union_le (B ∩ C) (E ∩ H)
  have u3 := card_union_le (C ∩ E) (B ∩ H)
  have k1 := pw [(B \ (C ∪ E ∪ H)) ∪ (C \ (B ∪ E ∪ H)) ∪ (E \ (B ∪ C ∪ H)), B ∩ H, C ∩ H, E ∩ H,
      B ∩ E, B ∩ E, B ∩ C, B ∩ C, C ∩ E, C ∩ E]
    [B, C, E, B ∩ E ∩ H, B ∩ C ∩ H, B ∩ E ∩ H, B ∩ C ∩ H] (by
    intro u; have := e0 u; have := mZ u; revert u; pwc)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at k1
  rw [cB, cC, cE, e1, e2, e3, e4, e5, q.ex, q.ey, q.ez] at k1
  rw [q.ex, e4] at u1
  rw [q.ey, e5] at u2
  rw [q.ez, e3] at u3
  refine Γ.cover3 [B, C, E, H] ((B ∩ E) ∪ (C ∩ H)) ((B ∩ C) ∪ (E ∩ H)) ((C ∩ E) ∪ (B ∩ H)) ∅
    ((B \ (C ∪ E ∪ H)) ∪ (C \ (B ∪ E ∪ H)) ∪ (E \ (B ∪ C ∪ H)))
    (by simp) (by simp) (by simp [q.ch.g.mA, q.ch.g.mB, q.ch.g.mE, hH]) (by linarith) (by linarith)
    (by linarith) (by simp only [card_empty]; linarith) (by simp only [card_empty]; linarith)
    (fun u v hh => ?_)
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hh
  have := e0 u; have := e0 v; have := mZ u; have := mZ v
  clear u1 u2 u3 k1 e0 mZ
  simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, notMem_empty]
  grind

/-- second contact -/
theorem c9_second (q : Conf Γ B C E R W x y z h c g a b V Y Z J L) {H : Finset α} (hH : H ∈ Γ.H)
    (mZ : ∀ u ∈ H, u ∈ C → u ∈ E → False) {bH eH : ℕ} (e3 : (B ∩ H).card = bH)
    (e5 : (E ∩ H).card = eH) (h2 : y + eH ≤ Γ.M) (h3 : z + bH ≤ Γ.M)
    (h4 : Γ.k + y + bH ≤ 2 * Γ.M) : False := by
  have e0 := q.ch.g.e
  have mX := q.missX
  have mU := q.missU
  have cE := Γ.hu E q.ch.g.mE
  have u2 := card_union_le (B ∩ C) (E ∩ H)
  have u3 := card_union_le (C ∩ E) (B ∩ H)
  have k1 := pw [E \ (C ∪ H), C ∩ E, E ∩ H] [E] (by
    intro u; have := mZ u; revert u; pwc)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at k1
  rw [cE, e5, q.ez] at k1
  rw [q.ey, e5] at u2
  rw [q.ez, e3] at u3
  refine Γ.cover2 [B, C, E, W, H] ((C ∩ E) ∪ (B ∩ H)) ((B ∩ C) ∪ (E ∩ H)) (E \ (C ∪ H))
    (by simp) (by simp) (by simp [q.ch.g.mA, q.ch.g.mB, q.ch.g.mE, q.m, hH]) (by linarith)
    (by linarith) (by linarith) (fun u v hh => ?_)
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hh
  have := e0 u; have := e0 v; have := mZ u; have := mZ v
  have := mX u; have := mX v; have := mU u; have := mU v
  clear u2 u3 k1 e0 mZ mX mU
  simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
  grind

theorem c9 (q : Conf Γ B C E R W x y z h c g a b V Y Z J L) (i1 : 6 * y ≤ 3 * Y + 2 * Γ.k)
    (i2 : 2 * y ≤ b + V + Z) (i3 : 2 * x + 6 * y ≤ 3 * Γ.k) (i4 : 3 * y ≤ x + Y + V + Z)
    (i5 : z + Y + Γ.k ≤ 3 * y + b + V) (i6 : 6 * y + 3 * z ≤ 2 * Γ.k + 3 * b)
    (i7 : y ≤ V + Z) (i8 : 6 * x + 12 * y ≤ 4 * Γ.k + 3 * (b + V + Z)) : False := by
  have hM1 := Γ.hM1
  have hM2 := Γ.hM2
  have hxy := q.ch.xy
  have hylb := q.ch.ylb
  have hyx := q.ch.yx
  have hzy := q.ch.zy
  have hzw := q.ch.zw
  rw [q.ex, q.ey] at hxy hyx
  rw [q.ey] at hylb
  rw [q.ez, q.ey] at hzy
  rw [q.ex, q.ey, q.ez] at hzw
  obtain ⟨cg1, cg2, cg3⟩ := q.ch.g.cards
  rw [q.ex, q.ey] at cg1
  rw [q.ex, q.ez] at cg3
  have zlo := q.r1.zlo
  have edw := q.edw
  have ed := q.ed
  have e0 := q.ch.g.e
  have mX := q.missX
  have mU := q.missU
  have mB := q.ch.g.mA
  have mC := q.ch.g.mB
  have mE := q.ch.g.mE
  have cB := Γ.hu B mB
  have cE := Γ.hu E mE
  have cW := Γ.hu W q.m
  have hMk := q.ch.leK
  -- the amounts left unqueried
  obtain ⟨tx, tx1, tx2⟩ : ∃ t, 6 * t + 6 * y + Γ.k ≤ 6 * x + 6 * z ∧ 6 * x + 6 * z ≤ 6 * t + 6 * y + Γ.k + 5 :=
    ⟨(6 * x + 6 * z - (6 * y + Γ.k)) / 6, by clear * - zlo hyx hylb; omega, by clear * - zlo hyx hylb; omega⟩
  obtain ⟨ty, ty1, ty2⟩ : ∃ t, 3 * t + 2 * Γ.k ≤ 6 * y ∧ 6 * y ≤ 3 * t + 2 * Γ.k + 2 :=
    ⟨(6 * y - 2 * Γ.k) / 3, by clear * - hylb; omega, by clear * - hylb; omega⟩
  obtain ⟨TX, a1, a2⟩ := exists_subset_card_eq (s := B ∩ E) (n := tx) (by rw [q.ex]; linarith)
  obtain ⟨TY, b1, b2⟩ := exists_subset_card_eq (s := B ∩ C ∩ W) (n := ty) (by rw [q.eY]; linarith)
  have b1' : TY ⊆ B ∩ C := b1.trans inter_subset_left
  have a3 := card_sdiff_add_card_eq_card a1
  have b3 := card_sdiff_add_card_eq_card b1'
  rw [q.ex, a2] at a3
  rw [q.ey, b2] at b3
  obtain ⟨H, hH, hav⟩ := Γ.hav ((C ∩ E) ∪ ((B ∩ E) \ TX) ∪ ((B ∩ C) \ TY)) (by
    have w1 := card_union_le ((C ∩ E) ∪ ((B ∩ E) \ TX)) ((B ∩ C) \ TY)
    have w2 := card_union_le (C ∩ E) ((B ∩ E) \ TX)
    have w3 := q.ez
    have key : 6 * (((B ∩ E) \ TX).card + ((B ∩ C) \ TY).card + z) < 6 * (Γ.M + 1) := by linarith
    clear * - key w1 w2 w3
    omega)
  have mZ : ∀ u ∈ H, u ∈ C → u ∈ E → False := fun u h1 h2 h3 => hav u h1 (by simp [h2, h3])
  have mTX : ∀ u ∈ H, u ∈ B → u ∈ E → u ∈ TX := fun u h1 h2 h3 => by
    by_contra h4; exact hav u h1 (by simp [h2, h3, h4])
  have mTY : ∀ u ∈ H, u ∈ B → u ∈ C → u ∈ TY := fun u h1 h2 h3 => by
    by_contra h4; exact hav u h1 (by simp [h2, h3, h4])
  have mTW : ∀ u ∈ H, u ∈ B → u ∈ C → u ∈ W := fun u h1 h2 h3 => by
    have := b1 (mTY u h1 h2 h3); simp only [mem_inter] at this; exact this.2
  clear hav
  obtain ⟨hx, ehx⟩ : ∃ n, (B ∩ E ∩ H).card = n := ⟨_, rfl⟩
  obtain ⟨hy, ehy⟩ : ∃ n, (B ∩ C ∩ H).card = n := ⟨_, rfl⟩
  obtain ⟨bH, ebH⟩ : ∃ n, (B ∩ H).card = n := ⟨_, rfl⟩
  obtain ⟨cH, ecH⟩ : ∃ n, (C ∩ H).card = n := ⟨_, rfl⟩
  obtain ⟨eH, eeH⟩ : ∃ n, (E ∩ H).card = n := ⟨_, rfl⟩
  have lx : hx ≤ tx := by
    rw [← ehx, ← a2]
    exact card_le_card fun u hu => by simp only [mem_inter] at hu; exact mTX u hu.2 hu.1.1 hu.1.2
  have ly : hy ≤ ty := by
    rw [← ehy, ← b2]
    exact card_le_card fun u hu => by simp only [mem_inter] at hu; exact mTY u hu.2 hu.1.1 hu.1.2
  have k1 := pw [B ∩ H] [B ∩ E ∩ H, B ∩ C ∩ H, B \ (C ∪ E)] (by pwc)
  have k2 := pw [E ∩ H] [B ∩ E ∩ H, E \ (B ∪ C)] (by
    intro u; have := mZ u; revert u; pwc)
  -- the traces on the triple `B, E, W`
  obtain ⟨h1, eh1⟩ : ∃ n, (E ∩ W ∩ H).card = n := ⟨_, rfl⟩
  obtain ⟨h2, eh2⟩ : ∃ n, (B ∩ W ∩ H).card = n := ⟨_, rfl⟩
  obtain ⟨p1, ep1⟩ : ∃ n, ((B \ (E ∪ W)) ∩ H).card = n := ⟨_, rfl⟩
  obtain ⟨p2, ep2⟩ : ∃ n, ((E \ (B ∪ W)) ∩ H).card = n := ⟨_, rfl⟩
  obtain ⟨p3, ep3⟩ : ∃ n, ((W \ (B ∪ E)) ∩ H).card = n := ⟨_, rfl⟩
  have k3 := pwe [B ∩ W ∩ H, B ∩ E ∩ H, (B \ (E ∪ W)) ∩ H] [B ∩ H] (by
    intro u; have := mX u; revert u; pwc)
  have k4 := pwe [E ∩ W ∩ H, B ∩ E ∩ H, (E \ (B ∪ W)) ∩ H] [E ∩ H] (by
    intro u; have := mX u; revert u; pwc)
  have k5 := pw [E ∩ W ∩ H, B ∩ W ∩ H, B ∩ E ∩ H, (B \ (E ∪ W)) ∩ H, (E \ (B ∪ W)) ∩ H,
      (W \ (B ∪ E)) ∩ H, C ∩ H] [H, B ∩ C ∩ H] (by
    intro u; have := mX u; have := mZ u; have := mU u; revert u; pwc)
  have k6 := pw [B ∩ W ∩ H] [B ∩ C ∩ H, (B \ (C ∪ E)) ∩ W] (by
    intro u; have := mX u; revert u; pwc)
  have k7 := pw [(B \ (E ∪ W)) ∩ H, (B \ (C ∪ E)) ∩ W] [B \ (C ∪ E)] (by
    intro u; have := mTW u; revert u; pwc)
  have k8 := pw [(E \ (B ∪ W)) ∩ H, (E \ (B ∪ C)) ∩ W] [E \ (B ∪ C)] (by
    intro u; have := mZ u; revert u; pwc)
  have k9 := pw [(W \ (B ∪ E)) ∩ H, B ∩ W, E ∩ W] [W] (by
    intro u; have := mX u; revert u; pwc)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at k1 k2 k3 k4 k5 k6 k7 k8 k9
  rw [ebH, ehx, ehy] at k1
  rw [eeH, ehx] at k2
  rw [eh2, ehx, ep1, ebH] at k3
  rw [eh1, ehx, ep2, eeH] at k4
  rw [eh1, eh2, ehx, ep1, ep2, ep3, ecH, ehy, Γ.hu H hH] at k5
  rw [eh2, ehy] at k6
  rw [ep1] at k7
  rw [ep2, q.eV] at k8
  rw [ep3, q.eb, ed, cW] at k9
  have f2 : y + eH ≤ Γ.M := by linarith
  have f3 : z + bH ≤ Γ.M := by linarith
  have g1 : Γ.M + 1 ≤ x + cH := by
    by_contra hcon
    exact c9_first q hH mZ ehx ehy ebH ecH eeH (by clear * - hcon; omega) f2 f3 (by linarith)
  have g2 : 2 * Γ.M + 1 ≤ Γ.k + y + bH := by
    by_contra hcon
    exact c9_second q hH mZ ebH eeH f2 f3 (by clear * - hcon; omega)
  have gT : Good Γ B E W := ⟨mB, mE, q.m, fun u a b c => mX u c a b⟩
  have ex := q.ex
  have eb := q.eb
  clear e0 mX mU mZ mTX mTY mTW a1 b1 b1' q
  exact colour gT hH hMk ed eb ex eh1 eh2 ehx ep1 ep2 ep3 (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)

end Six
