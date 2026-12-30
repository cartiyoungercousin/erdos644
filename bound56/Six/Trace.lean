import Six.Colour
import Mathlib.Data.Rat.Floor

/-!
# Cutting the trace of `C` on the triple `E, B, W`

Part of a formalisation of the bound `τ ≤ ⌈5k/6⌉ + 1` of L. López Sanz (project direction) and OpenAI Codex
(mathematics), "A 5/6 bound for uniform families with property (7,2)", repository
`llopez-s/erdos-644-adaptive`, folder `sixth` (Lemma "trace", only for the third choice of cuts).
The Lean text is ours.  Sizes are not scaled: `n = k / 6` below is the unit of the paper.
-/

namespace Six

open Finset

set_option maxHeartbeats 2000000

variable {α : Type*} [DecidableEq α] {Γ : Ctx α} {B C E R W : Finset α}
  {x y z h c g a b V Y Z J L : ℕ}

/-- the reply to integral cuts `t, v, w, e`: what is known about its traces -/
theorem trace_int (q : Conf Γ B C E R W x y z h c g a b V Y Z J L) {t v w e : ℕ} (ht : t ≤ b)
    (hv : Z ≤ v) (hv' : v ≤ V + Z) (hw : w ≤ x) (he : e + Y ≤ y) (hM : t + v + w + z + e ≤ Γ.M + Z) :
    ∃ h1 h2 h3 a1 a2 a3 u uP uQ : ℕ, h1 + t ≤ b ∧ h2 + v ≤ V + Z ∧ h3 + w ≤ x ∧
      a1 + x + V + z ≤ Γ.k ∧ a2 + x + b + e ≤ Γ.k ∧ a3 + b + V + Z ≤ Γ.k ∧
      h1 + h2 + h3 + a1 + a2 + a3 + u ≤ Γ.k + uP + uQ ∧ uP ≤ h1 ∧ (uP = 0 ∨ uP + t ≤ Y) ∧
      uQ + Y + e ≤ y ∧ Spec Γ.k y (h2 + h3 + a1) ∧
      (18 * (h2 + h3 + a1) ≤ 8 * Γ.k → y ≤ u ∧ (18 * u ≤ 8 * Γ.k → y ≤ h2 + h3 + a1 ∧
        6 * z + 3 * Γ.k < 6 * (h2 + h3 + a1 + u))) ∧
      ¬ (h1 + h2 + h3 + a1 + a2 + a3 + 3 * Γ.k ≤ 3 * Γ.M + b + (V + Z) + x ∧
        2 * h1 + a2 + a3 + Γ.k ≤ 2 * Γ.M ∧ 2 * h2 + a1 + a3 + Γ.k ≤ 2 * Γ.M ∧
        2 * h3 + a1 + a2 + Γ.k ≤ 2 * Γ.M ∧
        2 * h2 + 2 * h3 + 2 * a1 + a2 + a3 + 3 * Γ.k ≤ 4 * Γ.M + (V + Z) + x ∧
        2 * h1 + 2 * h3 + 2 * a2 + a1 + a3 + 3 * Γ.k ≤ 4 * Γ.M + b + x ∧
        2 * h1 + 2 * h2 + 2 * a3 + a1 + a2 + 3 * Γ.k ≤ 4 * Γ.M + b + (V + Z)) := by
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
  have hylb := q.ch.ylb
  have hzw := q.ch.zw
  have hyx := q.ch.yx
  have hxy := q.ch.xy
  rw [q.ex, q.ey, q.ez] at hzw
  rw [q.ey] at hylb
  rw [q.ex, q.ey] at hyx hxy
  have cq := card_sdiff_add_card_inter (B ∩ C) W
  rw [q.eY, q.ey] at cq
  obtain ⟨S1, a1, a2, a3⟩ := prio (B ∩ W) (B ∩ C ∩ W) t
    (fun u hu => by simp only [mem_inter] at hu ⊢; tauto) (by rw [q.eb]; exact ht)
  obtain ⟨S2, b0, b1, b2⟩ := exists_subsuperset_card_eq (s := C ∩ E ∩ W) (t := E ∩ W) (n := v)
    (fun u hu => by simp only [mem_inter] at hu ⊢; tauto) (by rw [q.eZ]; exact hv)
    (by rw [q.ed]; exact hv')
  obtain ⟨S3, c1, c2⟩ := exists_subset_card_eq (s := B ∩ E) (n := w) (by rw [q.ex]; exact hw)
  obtain ⟨S4, d1, d2⟩ := exists_subset_card_eq (s := (B ∩ C) \ W) (n := e) (by omega)
  have cz := card_sdiff_add_card_inter (C ∩ E) W
  rw [q.eZ, q.ez] at cz
  obtain ⟨H, hH, hav⟩ := Γ.hav (S1 ∪ S2 ∪ S3 ∪ S4 ∪ ((C ∩ E) \ W)) (by
    have w1 := card_union_le (S1 ∪ S2 ∪ S3 ∪ S4) ((C ∩ E) \ W)
    have w2 := card_union_le (S1 ∪ S2 ∪ S3) S4
    have w3 := card_union_le (S1 ∪ S2) S3
    have w4 := card_union_le S1 S2
    clear * - w1 w2 w3 w4 a2 b2 c2 d2 cz hM
    omega)
  have k1 := prio_avoid (W := H) (fun u hu => by simp only [mem_inter] at hu ⊢; tauto) a1 a3
    (fun u hu h => hav u hu (by simp [h]))
  have k2 := card_avoid (W := H) b1 (fun u hu h => hav u hu (by simp [h]))
  have k3 := card_avoid (W := H) c1 (fun u hu h => hav u hu (by simp [h]))
  have k4 := card_avoid (W := H) d1 (fun u hu h => hav u hu (by simp [h]))
  have mZ : ∀ u ∈ H, u ∈ C → u ∈ E → False := by
    intro u h1 h2 h3
    by_cases h4 : u ∈ W
    · exact hav u h1 (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _
        (b0 (by simp [h2, h3, h4]))))))
    · exact hav u h1 (by simp [h2, h3, h4])
  have mS4 : ∀ u ∈ H, u ∉ S4 := fun u hu h => hav u hu (by simp [h])
  clear hav
  obtain ⟨h1, eh1⟩ : ∃ n, (B ∩ W ∩ H).card = n := ⟨_, rfl⟩
  obtain ⟨h2, eh2⟩ : ∃ n, (E ∩ W ∩ H).card = n := ⟨_, rfl⟩
  obtain ⟨h3, eh3⟩ : ∃ n, (B ∩ E ∩ H).card = n := ⟨_, rfl⟩
  obtain ⟨p1, ep1⟩ : ∃ n, ((E \ (B ∪ W)) ∩ H).card = n := ⟨_, rfl⟩
  obtain ⟨p2, ep2⟩ : ∃ n, ((B \ (E ∪ W)) ∩ H).card = n := ⟨_, rfl⟩
  obtain ⟨p3, ep3⟩ : ∃ n, ((W \ (E ∪ B)) ∩ H).card = n := ⟨_, rfl⟩
  obtain ⟨u, eu⟩ : ∃ n, (C ∩ H).card = n := ⟨_, rfl⟩
  obtain ⟨uP, euP⟩ : ∃ n, (B ∩ C ∩ W ∩ H).card = n := ⟨_, rfl⟩
  obtain ⟨uQ, euQ⟩ : ∃ n, (((B ∩ C) \ W) ∩ H).card = n := ⟨_, rfl⟩
  have eEH := pwe [E ∩ H] [E ∩ W ∩ H, B ∩ E ∩ H, (E \ (B ∪ W)) ∩ H] (by
    intro u; have := mX u; revert u; pwc)
  have l1 := pw [(E \ (B ∪ W)) ∩ H, B ∩ E, E ∩ W, (C ∩ E) \ W] [E] (by
    intro u; have := mX u; have := mZ u; have := e0 u; revert u; pwc)
  have l2 := pw [(B \ (E ∪ W)) ∩ H, B ∩ E, B ∩ W, S4] [B] (by
    intro u; have := mX u; have := e0 u; have := mS4 u; have := @d1 u
    simp only [mem_sdiff, mem_inter] at this; revert u; pwc)
  have l3 := pw [(W \ (E ∪ B)) ∩ H, B ∩ W, E ∩ W] [W] (by
    intro u; have := mX u; revert u; pwc)
  have l4 := pw [B ∩ W ∩ H, E ∩ W ∩ H, B ∩ E ∩ H, (E \ (B ∪ W)) ∩ H, (B \ (E ∪ W)) ∩ H,
      (W \ (E ∪ B)) ∩ H, C ∩ H] [H, B ∩ C ∩ W ∩ H, ((B ∩ C) \ W) ∩ H] (by
    intro u; have := mX u; have := mZ u; have := mU u; revert u; pwc)
  have l5 : (B ∩ C ∩ W ∩ H).card ≤ (B ∩ W ∩ H).card :=
    card_le_card (fun u hu => by simp only [mem_inter] at hu ⊢; tauto)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at eEH l1 l2 l3 l4
  rw [eh2, eh3, ep1, ← add_assoc] at eEH
  rw [ep1, q.ex, q.ed, cE] at l1
  rw [ep2, q.ex, q.eb, d2, cB] at l2
  rw [ep3, q.eb, q.ed, cW] at l3
  rw [eh1, eh2, eh3, ep1, ep2, ep3, eu, euP, euQ, Γ.hu H hH] at l4
  rw [euP, eh1] at l5
  rw [eh1, a2, q.eb, euP, q.eY] at k1
  rw [eh2, b2, q.ed] at k2
  rw [eh3, c2, q.ex] at k3
  rw [euQ, d2] at k4
  have sp := spec q.ch mE hH eEH
  rw [q.ey] at sp
  have gT : Good Γ E B W := ⟨mE, mB, q.m, fun u a b c => mX u c b a⟩
  have gC : Good Γ C E H := ⟨mC, mE, hH, fun u a b c => mZ u c a b⟩
  have ex' : (E ∩ B).card = x := by rw [inter_comm]; exact q.ex
  have eh3' : (E ∩ B ∩ H).card = h3 := by rw [inter_comm E B]; exact eh3
  refine ⟨h1, h2, h3, p1, p2, p3, u, uP, uQ, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, l5, k1.2, by linarith, sp, fun hu => ?_, fun hh => ?_⟩
  · have hz : z < y ∧ 3 * z ≤ Γ.k := ⟨by linarith, by
      have : 6 * z < 2 * Γ.k + 6 := by linarith
      by_contra hcon
      have h' : Γ.k + 1 ≤ 3 * z := by clear * - hcon; omega
      linarith⟩
    have tw := fun hu' : 18 * u ≤ 8 * Γ.k => q.ch.two gC (by rw [q.ez]; linarith)
      (by rw [eu]; exact hu') (by rw [eEH]; linarith)
    rw [q.ey, q.ez, eu, eEH] at tw
    refine ⟨?_, fun hu' => ?_⟩
    · by_contra hcon
      have := tw (by linarith)
      clear * - this hcon hz
      omega
    · have t' := tw hu'
      have hw1 : y ≤ h2 + h3 + p1 := by clear * - t' hz; omega
      have hw2 : y ≤ u := by clear * - t' hz; omega
      refine ⟨hw1, ?_⟩
      have ta := two_arms_lt gC
      rw [q.ez, eu, eEH] at ta
      have ta := ta (by linarith) (by linarith) (by linarith)
      generalize h2 + h3 + p1 = w1 at *
      clear * - ta hw1 hw2 hylb hz
      omega
  · obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := hh
    exact colour gT hH hMk q.eb q.ed ex' eh1 eh2 eh3' ep1 ep2 ep3 (by linarith) o2 o3 o4 o5 o6 o7

/-- **The trace lemma** for the ordered triple `E, B, W` and the earlier edge `C`.
`e` is the cut in `(B ∩ C) ∖ W`; `ε` is `8n - |BW| - |EW| - |BE|`; `G` is at most the gain. -/
theorem trace (q : Conf Γ B C E R W x y z h c g a b V Y Z J L) {n ε t v w e G Th : ℚ}
    (hn : 6 * n = Γ.k) (hε : ε = 8 * n - b - V - Z - x)
    (t0 : 0 ≤ t) (ht : t ≤ b) (hv : (Z : ℚ) ≤ v) (hv' : v ≤ V + Z) (w0 : 0 ≤ w) (hw : w ≤ x)
    (e0 : 0 ≤ e) (he : e + Y ≤ y) (tot : t + v + w + z + e = 5 * n + Z)
    (W1 : b + ε ≤ 2 * t + e) (W2 : (V + Z : ℚ) + ε ≤ 2 * v + (z - Z))
    (W3 : (x : ℚ) + ε ≤ 2 * w + (z - Z) + e) (capA : 3 * (t + e) ≤ 5 * n)
    (G0 : 0 ≤ G) (G1 : G ≤ Y - n - ε + e) (G2 : G ≤ e + t - n - ε)
    (hTh : Th ≤ y ∨ Th ≤ 3 * n + z - y)
    (s1 : 7 * n - 2 * y ≤ 4 * n + Y - b - ε + e ∨ 8 * n ≤ 3 * (4 * n + Y - b - ε + e))
    (s2 : 3 * (v + (z - Z) + (V + Z) - 4 * n) ≤ 8 * n - 3 * y + 3 * G) (s2' : v - w ≤ Th - 2 * n + G)
    (s3 : 3 * (w + (z - Z) + e + x - 4 * n) ≤ 8 * n - 3 * y + 3 * G)
    (s3' : w - v ≤ Th - 2 * n - e + G) : False := by
  have hM1 : (5 * Γ.k + 6 : ℚ) ≤ 6 * Γ.M := by exact_mod_cast Γ.hM1
  -- integral cuts
  obtain ⟨t', t1, t2⟩ : ∃ m : ℕ, t ≤ m ∧ (m : ℚ) < t + 1 := ⟨⌈t⌉₊, Nat.le_ceil t, Nat.ceil_lt_add_one t0⟩
  obtain ⟨w', w1, w2⟩ : ∃ m : ℕ, w ≤ m ∧ (m : ℚ) < w + 1 := ⟨⌈w⌉₊, Nat.le_ceil w, Nat.ceil_lt_add_one w0⟩
  obtain ⟨e', e1, e2⟩ : ∃ m : ℕ, (m : ℚ) ≤ e ∧ e < m + 1 := ⟨⌊e⌋₊, Nat.floor_le e0, Nat.lt_floor_add_one e⟩
  have Z0 : (0 : ℚ) ≤ Z := Nat.cast_nonneg Z
  have v0 : 0 ≤ v := Z0.trans hv
  obtain ⟨v₁, v1, v2⟩ : ∃ m : ℕ, v ≤ m ∧ (m : ℚ) < v + 1 := ⟨⌈v⌉₊, Nat.le_ceil v, Nat.ceil_lt_add_one v0⟩
  have intl : ∀ m l : ℕ, (m : ℚ) < l + 1 → m ≤ l := fun m l hm => by
    have : m < l + 1 := by exact_mod_cast hm
    omega
  have intl' : ∀ m l : ℕ, (m : ℚ) ≤ l → m ≤ l := fun m l hm => by exact_mod_cast hm
  have ht' : t' ≤ b := intl _ _ (by linarith)
  have hw' : w' ≤ x := intl _ _ (by linarith)
  have he' : e' + Y ≤ y := intl' _ _ (by push_cast; linarith)
  -- the second cut takes what is left
  obtain ⟨v', hv1, hv2, hv3⟩ : ∃ v' : ℕ, v' ≤ v₁ ∧ t' + v' + w' + z + e' ≤ Γ.M + Z ∧
      (v' = v₁ ∨ t' + v' + w' + z + e' = Γ.M + Z) := by
    have key : t' + w' + z + e' ≤ Γ.M + Z := intl _ _ (by push_cast; linarith)
    rcases le_total (t' + v₁ + w' + z + e') (Γ.M + Z) with h | h
    · exact ⟨v₁, le_rfl, h, Or.inl rfl⟩
    · exact ⟨Γ.M + Z - (t' + w' + z + e'), by omega, by omega, Or.inr (by omega)⟩
  have hv3' : v ≤ v' ∨ (t' + v' + w' + z + e' : ℚ) = Γ.M + Z := by
    rcases hv3 with h | h
    · left; rw [h]; exact v1
    · right; exact_mod_cast h
  have v'1 : (v' : ℚ) < v + 1 := lt_of_le_of_lt (by exact_mod_cast hv1) v2
  -- losses
  have loss1 : v + e ≤ v' + e' + 1 := by rcases hv3' with h | h <;> linarith
  have loss2 : v + w ≤ v' + w' := by rcases hv3' with h | h <;> linarith
  have loss3 : t + v ≤ t' + v' := by rcases hv3' with h | h <;> linarith
  have loss4 : v < v' + 1 := by rcases hv3' with h | h <;> linarith
  clear hv3 hv3'
  have hZv : Z ≤ v' := intl _ _ (by linarith)
  have hvd : v' ≤ V + Z := intl _ _ (by push_cast; linarith)
  obtain ⟨h1, h2, h3, a1, a2, a3, u, uP, uQ, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, sp, hu, no⟩ :=
    trace_int q ht' hZv hvd hw' he' hv2
  have hylb : (2 * n : ℚ) < y := by
    have := q.ch.ylb
    rw [q.ey] at this
    have : (4 * Γ.k : ℚ) < 12 * y := by exact_mod_cast this
    linarith
  clear intl intl' hv1 hv2
  have nn : ∀ m : ℕ, (0 : ℚ) ≤ m := fun m => Nat.cast_nonneg m
  have r9' : (uP : ℚ) = 0 ∨ (uP : ℚ) + t' ≤ Y := by exact_mod_cast r9
  have p1 := nn h1
  have p2 := nn h2
  have p3 := nn h3
  have hcast : (Γ.k : ℚ) = 6 * n := hn.symm
  -- the size of the trace on the first edge
  have sp3 : (6 * (h2 + h3 + a1) + 12 * y : ℚ) ≤ 7 * Γ.k ∨ (8 * Γ.k : ℚ) < 18 * (h2 + h3 + a1) := by
    exact_mod_cast sp.2.2
  have hu1 : (18 * (h2 + h3 + a1) : ℚ) ≤ 8 * Γ.k → (y : ℚ) ≤ u ∧ ((18 * u : ℚ) ≤ 8 * Γ.k →
      (y : ℚ) ≤ h2 + h3 + a1 ∧ (6 * z + 3 * Γ.k : ℚ) < 6 * (h2 + h3 + a1 + u)) := by
    exact_mod_cast hu
  clear hu sp r9
  have eε : (ε : ℚ) + b + V + Z + x = 8 * n := by linarith
  zify at r1 r2 r3 r4 r5 r6 r7 r8 r10
  have r1 : (h1 + t' : ℚ) ≤ b := by exact_mod_cast r1
  have r2 : (h2 + v' : ℚ) ≤ V + Z := by exact_mod_cast r2
  have r3 : (h3 + w' : ℚ) ≤ x := by exact_mod_cast r3
  have r4 : (a1 + x + V + z : ℚ) ≤ 6 * n := by rw [← hcast]; exact_mod_cast r4
  have r5 : (a2 + x + b + e' : ℚ) ≤ 6 * n := by rw [← hcast]; exact_mod_cast r5
  have r6 : (a3 + b + V + Z : ℚ) ≤ 6 * n := by rw [← hcast]; exact_mod_cast r6
  have r7 : (h1 + h2 + h3 + a1 + a2 + a3 + u : ℚ) ≤ 6 * n + uP + uQ := by
    rw [← hcast]; exact_mod_cast r7
  have r8 : (uP : ℚ) ≤ h1 := by exact_mod_cast r8
  have r10 : (uQ + Y + e' : ℚ) ≤ y := by exact_mod_cast r10
  rw [hcast] at sp3 hu1 hM1
  have w1U : (18 * (h2 + h3 + a1) : ℚ) ≤ 8 * (6 * n) := by linarith
  obtain ⟨uy, hu2⟩ := hu1 w1U
  have w1M : (h2 + h3 + a1 : ℚ) ≤ 7 * n - 2 * y := by
    rcases sp3 with h | h
    · linarith
    · exact absurd w1U (not_le.2 h)
  -- the trace on the union
  have uPb : (uP : ℚ) ≤ Y - n - ε + e - G := by
    rcases r9' with h | h
    · rw [h]; linarith
    · linarith
  have sT : (h1 + h2 + h3 + a1 + a2 + a3 : ℚ) ≤ 5 * n - ε + y - u - G + 1 := by linarith
  refine no ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : (h1 + h2 + h3 + a1 + a2 + a3 + 3 * Γ.k : ℚ) ≤ 3 * Γ.M + b + (V + Z) + x := by
      rw [hcast]; linarith
    exact_mod_cast this
  · have : (2 * h1 + a2 + a3 + Γ.k : ℚ) ≤ 2 * Γ.M := by rw [hcast]; linarith
    exact_mod_cast this
  · have : (2 * h2 + a1 + a3 + Γ.k : ℚ) ≤ 2 * Γ.M := by rw [hcast]; linarith
    exact_mod_cast this
  · have : (2 * h3 + a1 + a2 + Γ.k : ℚ) ≤ 2 * Γ.M := by rw [hcast]; linarith
    exact_mod_cast this
  · have : (2 * h2 + 2 * h3 + 2 * a1 + a2 + a3 + 3 * Γ.k : ℚ) ≤ 4 * Γ.M + (V + Z) + x := by
      rw [hcast]
      have : (h2 + h3 + a1 : ℚ) ≤ 4 * n + Y - b - ε + e := by rcases s1 with h | h <;> linarith
      linarith
    exact_mod_cast this
  · have : (2 * h1 + 2 * h3 + 2 * a2 + a1 + a3 + 3 * Γ.k : ℚ) ≤ 4 * Γ.M + b + x := by
      rw [hcast]
      by_contra hcon
      rw [not_le] at hcon
      have uU : (18 * u : ℚ) ≤ 8 * (6 * n) := by linarith
      obtain ⟨o1, o2⟩ := hu2 uU
      rcases hTh with h | h <;> linarith
    exact_mod_cast this
  · have : (2 * h1 + 2 * h2 + 2 * a3 + a1 + a2 + 3 * Γ.k : ℚ) ≤ 4 * Γ.M + b + (V + Z) := by
      rw [hcast]
      by_contra hcon
      rw [not_le] at hcon
      have uU : (18 * u : ℚ) ≤ 8 * (6 * n) := by linarith
      obtain ⟨o1, o2⟩ := hu2 uU
      rcases hTh with h | h <;> linarith
    exact_mod_cast this

end Six
