import Six.Reply1

/-!
# The second reply `W`

Part of a formalisation of the bound `τ ≤ ⌈5k/6⌉ + 1` of L. López Sanz (project direction) and OpenAI Codex
(mathematics), "A 5/6 bound for uniform families with property (7,2)", repository
`llopez-s/erdos-644-adaptive`, folder `sixth` (Section "Comparing replies").  The Lean text is ours.
-/

namespace Six

open Finset

set_option maxHeartbeats 2000000

variable {α : Type*} [DecidableEq α] {Γ : Ctx α} {B C E R W : Finset α}

/-- an equality between sums of cardinals that holds at every point -/
theorem pwe (L R : List (Finset α))
    (h : ∀ x, (L.map fun S => ind S x).sum = (R.map fun S => ind S x).sum) :
    (L.map card).sum = (R.map card).sum :=
  le_antisymm (pw L R fun x => (h x).le) (pw R L fun x => (h x).ge)

/-- `pws` after forgetting the context -/
macro "pwc" : tactic => `(tactic| (
  intro xx
  clear * - xx
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ind, Finset.mem_union, Finset.mem_inter,
    Finset.mem_sdiff]
  grind))

/-- the two replies: sizes and what is missed -/
structure Conf (Γ : Ctx α) (B C E R W : Finset α) (x y z h c g a b V Y Z J L : ℕ) : Prop where
  ch : Chosen Γ B C E
  r1 : Rep1 Γ B C E R x y z h c g a
  ex : (B ∩ E).card = x
  ey : (B ∩ C).card = y
  ez : (C ∩ E).card = z
  m : W ∈ Γ.H
  missX : ∀ u ∈ W, u ∈ B → u ∈ E → False
  missU : ∀ u ∈ W, u ∈ C → u ∉ B → u ∉ E → False
  missR : ∀ u ∈ W, u ∈ C → u ∈ E → u ∈ R → False
  eb : (B ∩ W).card = b
  eV : ((E \ (B ∪ C)) ∩ W).card = V
  eY : (B ∩ C ∩ W).card = Y
  eZ : (C ∩ E ∩ W).card = Z
  eJ : ((E \ (B ∪ C)) ∩ R ∩ W).card = J
  eL : ((R ∩ W) \ (B ∪ C ∪ E)).card = L
  ed : (E ∩ W).card = V + Z
  ecw : (C ∩ W).card = Y + Z
  erw : (R ∩ W).card = J + L
  edw : ((B \ (C ∪ E)) ∩ W).card + Y = b
  Y2 : 3 * Y ≤ Γ.k
  bD : b + x + y ≤ Y + Γ.k
  Vv : V + x + z ≤ Γ.k
  Zx : 6 * Z + Γ.k ≤ 6 * x
  eps : 2 * Γ.M + x + b + V + Z ≤ 3 * Γ.k
  Ja : J ≤ a
  JV : J ≤ V
  Jlo : V + a + x + z ≤ Γ.k + J
  L1 : L + h + c + a ≤ Γ.k
  L2 : L + b + V + Z ≤ Γ.k

theorem exists_conf (hc : Chosen Γ B C E) : ∃ R W h c g a b V Y Z J L,
    Conf Γ B C E R W (B ∩ E).card (B ∩ C).card (C ∩ E).card h c g a b V Y Z J L := by
  have hM1 := Γ.hM1
  have hM2 := Γ.hM2
  have hylb := hc.ylb
  have hxy := hc.xy
  have hyx := hc.yx
  have hzy := hc.zy
  have hzw := hc.zw
  have mB := hc.g.mA
  have mC := hc.g.mB
  have mE := hc.g.mE
  have e0 := hc.g.e
  have cB := Γ.hu B mB
  have cC := Γ.hu C mC
  have cE := Γ.hu E mE
  obtain ⟨cg1, cg2, cg3⟩ := hc.g.cards
  obtain ⟨R, h, c, g, a, r⟩ := exists_rep1 hc
  have eg := r.eg
  have zlo := r.zlo
  have gle := r.gle
  have cR := Γ.hu R r.m
  obtain ⟨x, ex⟩ : ∃ n, (B ∩ E).card = n := ⟨_, rfl⟩
  obtain ⟨y, ey⟩ : ∃ n, (B ∩ C).card = n := ⟨_, rfl⟩
  obtain ⟨z, ez⟩ : ∃ n, (C ∩ E).card = n := ⟨_, rfl⟩
  rw [ex, ey, ez] at r
  rw [ey, ex] at cg1
  rw [ey, ez] at cg2
  rw [ex, ez] at cg3
  rw [ey] at hylb
  rw [ex, ey] at hxy hyx
  rw [ey, ez] at hzy
  rw [ex, ey, ez] at hzw
  rw [ex, ez] at zlo gle
  -- the request
  obtain ⟨m1, hm1, hm1'⟩ : ∃ m, 3 * y ≤ 3 * m + Γ.k ∧ 3 * m + Γ.k ≤ 3 * y + 2 :=
    ⟨(3 * y - Γ.k + 2) / 3, by omega, by omega⟩
  obtain ⟨m2, hm2, hm2'⟩ : ∃ m, 6 * z + Γ.k ≤ 6 * m + 6 * x ∧ 6 * m + 6 * x ≤ 6 * z + Γ.k + 5 :=
    ⟨(6 * z + Γ.k - 6 * x + 5) / 6, by omega, by omega⟩
  obtain ⟨S1, a1, a2⟩ := exists_subset_card_eq (s := B ∩ C) (n := m1) (by omega)
  obtain ⟨S2, b0, b1, b2⟩ := exists_subsuperset_card_eq (s := C ∩ E ∩ R) (t := C ∩ E) (n := m2)
    inter_subset_left (by omega) (by omega)
  obtain ⟨W, hW, hav⟩ := Γ.hav (((B ∩ E) ∪ (C \ (B ∪ E))) ∪ S1 ∪ S2) (by
    have u2 := card_union_le (((B ∩ E) ∪ (C \ (B ∪ E))) ∪ S1) S2
    have u3 := card_union_le ((B ∩ E) ∪ (C \ (B ∪ E))) S1
    have u4 := card_union_le (B ∩ E) (C \ (B ∪ E))
    omega)
  have missX : ∀ u ∈ W, u ∈ B → u ∈ E → False := fun u hu a b => hav u hu (by simp [a, b])
  have missU : ∀ u ∈ W, u ∈ C → u ∉ B → u ∉ E → False := fun u hu a b c =>
    hav u hu (by simp [a, b, c])
  have missR : ∀ u ∈ W, u ∈ C → u ∈ E → u ∈ R → False := fun u hu a b c =>
    hav u hu (mem_union_right _ (b0 (by simp [a, b, c])))
  have k1 := card_avoid (W := W) a1 (fun u hu h => hav u hu (by simp [h]))
  have k2 := card_avoid (W := W) b1 (fun u hu h => hav u hu (by simp [h]))
  clear hav
  have cW := Γ.hu W hW
  have gW : Good Γ B E W := ⟨mB, mE, hW, fun u a b c => missX u c a b⟩
  have h2M := two_M_le gW
  have mY := r.missY
  have mD := r.missD
  have ed := pwe [E ∩ W] [(E \ (B ∪ C)) ∩ W, C ∩ E ∩ W] (by
    intro u; have := missX u; revert u; pws)
  have ecw := pwe [C ∩ W] [B ∩ C ∩ W, C ∩ E ∩ W] (by
    intro u; have := missX u; have := missU u; revert u; pws)
  have erw := pwe [R ∩ W] [(E \ (B ∪ C)) ∩ R ∩ W, (R ∩ W) \ (B ∪ C ∪ E)] (by
    intro u; have := missX u; have := missU u; have := missR u; have := mY u; have := mD u
    revert u; pws)
  have edw := pwe [(B \ (C ∪ E)) ∩ W, B ∩ C ∩ W] [B ∩ W] (by
    intro u; have := missX u; have := e0 u; revert u; pws)
  have p1 := pw [(E \ (B ∪ C)) ∩ W, (E \ (B ∪ C)) ∩ R] [E \ (B ∪ C), (E \ (B ∪ C)) ∩ R ∩ W]
    (by pws)
  have p2 := pw [(R ∩ W) \ (B ∪ C ∪ E), B ∩ R, C ∩ R, (E \ (B ∪ C)) ∩ R] [R]
    (by intro u; have := mY u; revert u; pws)
  have p3 := pw [(R ∩ W) \ (B ∪ C ∪ E), B ∩ W, (E \ (B ∪ C)) ∩ W, C ∩ E ∩ W] [W]
    (by intro u; have := missX u; revert u; pws)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at ed ecw erw edw p1 p2 p3
  have q1 : ((B \ (C ∪ E)) ∩ W).card ≤ (B \ (C ∪ E)).card := card_le_card inter_subset_left
  have q2 : ((E \ (B ∪ C)) ∩ W).card ≤ (E \ (B ∪ C)).card := card_le_card inter_subset_left
  have q3 : ((E \ (B ∪ C)) ∩ R ∩ W).card ≤ ((E \ (B ∪ C)) ∩ R).card := card_le_card inter_subset_left
  have q4 : ((E \ (B ∪ C)) ∩ R ∩ W).card ≤ ((E \ (B ∪ C)) ∩ W).card :=
    card_le_card (fun u hu => by simp only [mem_inter] at hu ⊢; tauto)
  have eh := r.eh
  have ec := r.ec
  have ea := r.ea
  rw [ed] at h2M
  rw [ex, ey, ez]
  refine ⟨R, W, h, c, g, a, _, _, _, _, _, _, hc, r, ex, ey, ez, hW, missX, missU, missR,
    rfl, rfl, rfl, rfl, rfl, rfl, ed, ecw, erw, edw, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- `k ≥ 7`, so a request has at most `k` points -/
theorem Chosen.leK (hc : Chosen Γ B C E) : Γ.M ≤ Γ.k := by
  have hM2 := Γ.hM2
  have hylb := hc.ylb
  have hxy := hc.xy
  have hyx := hc.yx
  have hk := Γ.hk
  have hk7 : 7 ≤ Γ.k := by
    by_contra hcon
    have : Γ.k = 1 ∨ Γ.k = 2 ∨ Γ.k = 3 ∨ Γ.k = 4 ∨ Γ.k = 5 ∨ Γ.k = 6 := by omega
    rcases this with h | h | h | h | h | h <;> rw [h] at hxy hylb <;> omega
  clear hylb hxy hyx
  omega

/-! ## the list of possible sizes -/

/-- what the two gaps say about the size `q` of an intersection of two members -/
def Spec (k y q : ℕ) : Prop :=
  (3 * q ≤ k ∨ y ≤ q) ∧ (18 * q + 36 * y ≤ 19 * k ∨ y ≤ q) ∧ (6 * q + 12 * y ≤ 7 * k ∨ 8 * k < 18 * q)

theorem spec (hc : Chosen Γ B C E) {P Q : Finset α} {q : ℕ} (hP : P ∈ Γ.H) (hQ : Q ∈ Γ.H)
    (h : (P ∩ Q).card = q) : Spec Γ.k (B ∩ C).card q := by
  subst h
  refine ⟨?_, band hc hP hQ, upper_gap hc hP hQ⟩
  by_cases h : 2 * Γ.k < 6 * (P ∩ Q).card
  · exact Or.inr (hc.gap P Q hP hQ h)
  · exact Or.inl (by omega)

end Six
