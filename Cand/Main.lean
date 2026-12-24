import Cand.Req
import Cand.Cover

/-!
# Soundness of the whole checker, of the cutting into pieces, and the root state
-/

namespace Cand

open Finset

variable {α : Type*} [DecidableEq α] {S : Sys α}

mutual
theorem check_sound (pats : List Pat) (hpats : pats.all patOK = true) :
    ∀ (c : Cert) (st : St), check pats c st = true → Sound S st
  | .leaf es bs, st, h => by
    rw [check] at h
    intro E v hI
    exact hI.refute h hI.rows
  | .split e a b, st, h => by
    rw [check, Bool.and_eq_true, Bool.and_eq_true] at h
    exact split_sound h.1.1 (check_sound pats hpats a _ h.1.2) (check_sound pats hpats b _ h.2)
  | .proj ci mask c, st, h => by
    rw [check] at h
    split at h
    · exact absurd h Bool.false_ne_true
    · rename_i cl hcl
      rw [Bool.and_eq_true] at h
      have ih : Sound S { st with cls := st.cls ++ [⟨mask, projAtoms cl.atoms mask⟩] } :=
        check_sound pats hpats c _ h.2
      intro E v hI
      refine ih E v ⟨hI.mem, hI.bnd, hI.vT, hI.vx, hI.vy, hI.nv, hI.nm, hI.bc, fun c' hc' => ?_, hI.rows⟩
      rcases List.mem_append.1 hc' with h' | h'
      · exact hI.cl c' h'
      · rw [List.mem_singleton] at h'; subst h'
        exact proj_ok (hI.cl cl (List.mem_of_getElem? hcl)) h.1
  | .req ci keep items L beta obls c, st, h => by
    rw [check] at h
    split at h
    · exact absurd h Bool.false_ne_true
    · rename_i cl hcl
      rw [Bool.and_eq_true, Bool.and_eq_true] at h
      exact req_sound hcl h.1.1 (Nat.le_of_ble_eq_true h.1.2) (check_sound pats hpats c _ h.2)
  | .gap ci a b c0 c1, st, h => by
    rw [check] at h
    split at h
    · exact absurd h Bool.false_ne_true
    · rename_i cl hcl
      rw [Bool.and_eq_true, Bool.and_eq_true] at h
      exact gap_sound hcl h.1.1 (check_sound pats hpats c0 _ h.1.2) (check_sound pats hpats c1 _ h.2)
  | .tri ci a b d c0 c1 c2 c3 c4 c5, st, h => by
    rw [check] at h
    split at h
    · exact absurd h Bool.false_ne_true
    · rename_i cl hcl
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
      exact tri_sound hcl h1 (check_sound pats hpats c0 _ h2) (check_sound pats hpats c1 _ h3)
        (check_sound pats hpats c2 _ h4) (check_sound pats hpats c3 _ h5)
        (check_sound pats hpats c4 _ h6) (check_sound pats hpats c5 _ h7)
  | .cov ci ms pid cs, st, h => by
    rw [check] at h
    split at h
    · rename_i cl P hcl hP
      rw [Bool.and_eq_true] at h
      refine cov_sound hcl (List.all_eq_true.1 hpats P (List.mem_of_getElem? hP)) h.1 ?_
      exact fun u hu => checkL_sound pats hpats cs st _ h.2 _ (List.mem_map_of_mem hu)
    · exact absurd h Bool.false_ne_true

theorem checkL_sound (pats : List Pat) (hpats : pats.all patOK = true) :
    ∀ (cs : Certs) (st : St) (rs : List Ex), checkL pats cs st rs = true →
      ∀ r ∈ rs, Sound S (st.add [r])
  | .nil, _, [], _, _, hr => by simp at hr
  | .nil, _, _ :: _, h, _, _ => by simp [checkL] at h
  | .cons _ _, _, [], h, _, _ => by simp [checkL] at h
  | .cons c cs, st, r' :: rs, h, r, hr => by
    rw [checkL, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hr with rfl | hr
    · exact check_sound pats hpats c _ h.1
    · exact checkL_sound pats hpats cs st rs h.2 r hr
end

theorem mem_zipWith_getElem {β γ δ : Type*} (f : β → γ → δ) :
    ∀ (l : List β) (l' : List γ), l.length = l'.length → ∀ u ∈ l', ∃ c, f c u ∈ l.zipWith f l'
  | [], [], _, u, hu => by simp at hu
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h
  | a :: l, b :: l', h, u, hu => by
    rcases List.mem_cons.1 hu with rfl | hu
    · exact ⟨a, by simp⟩
    · obtain ⟨c, hc⟩ := mem_zipWith_getElem f l l' (by simpa using h) u hu
      exact ⟨c, List.mem_cons_of_mem _ hc⟩

theorem nodeK_sound (pats : List Pat) (hpats : pats.all patOK = true) (c : Cert) (st : St)
    (h : (nodeK pats c st).1 = true) (hs : ∀ p ∈ (nodeK pats c st).2, Sound S p.2) : Sound S st := by
  cases c with
  | leaf es bs =>
    intro E v hI
    exact hI.refute h hI.rows
  | split e a b =>
    exact split_sound h (hs (a, _) List.mem_cons_self)
      (hs (b, _) (List.mem_cons_of_mem _ List.mem_cons_self))
  | proj ci mask c =>
    rw [nodeK] at h hs
    split at h
    · exact absurd h Bool.false_ne_true
    · rename_i cl hcl
      rw [hcl] at hs
      have ih : Sound S { st with cls := st.cls ++ [⟨mask, projAtoms cl.atoms mask⟩] } :=
        hs (c, _) List.mem_cons_self
      intro E v hI
      refine ih E v ⟨hI.mem, hI.bnd, hI.vT, hI.vx, hI.vy, hI.nv, hI.nm, hI.bc, fun c' hc' => ?_, hI.rows⟩
      rcases List.mem_append.1 hc' with h' | h'
      · exact hI.cl c' h'
      · rw [List.mem_singleton] at h'; subst h'
        exact proj_ok (hI.cl cl (List.mem_of_getElem? hcl)) h
  | req ci keep items L beta obls c =>
    rw [nodeK] at h hs
    split at h
    · exact absurd h Bool.false_ne_true
    · rename_i cl hcl
      rw [hcl] at hs
      rw [Bool.and_eq_true] at h
      exact req_sound hcl h.1 (Nat.le_of_ble_eq_true h.2) (hs (c, _) List.mem_cons_self)
  | gap ci a b c0 c1 =>
    rw [nodeK] at h hs
    split at h
    · exact absurd h Bool.false_ne_true
    · rename_i cl hcl
      rw [hcl] at hs
      exact gap_sound hcl h (hs (c0, _) List.mem_cons_self)
        (hs (c1, _) (List.mem_cons_of_mem _ List.mem_cons_self))
  | tri ci a b d c0 c1 c2 c3 c4 c5 =>
    rw [nodeK] at h hs
    split at h
    · exact absurd h Bool.false_ne_true
    · rename_i cl hcl
      rw [hcl] at hs
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hs
      obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hs
      exact tri_sound hcl h h0 h1 h2 h3 h4 h5
  | cov ci ms pid cs =>
    rw [nodeK] at h hs
    split at h
    · rename_i cl P hcl hP
      rw [hcl, hP] at hs
      rw [Bool.and_eq_true, beq_iff_eq] at h
      refine cov_sound hcl (List.all_eq_true.1 hpats P (List.mem_of_getElem? hP)) h.1 fun u hu => ?_
      obtain ⟨c, hc⟩ := mem_zipWith_getElem (fun c v => (c, st.add [covRow P ms cl.atoms v]))
        (certsList cs) P.verts h.2 u hu
      exact hs _ hc
    · exact absurd h Bool.false_ne_true

theorem expand_sound (pats : List Pat) (hpats : pats.all patOK = true) (thr : ℕ) :
    ∀ (fuel : ℕ) (c : Cert) (st : St), (expand pats thr fuel c st).1 = true →
      (∀ p ∈ (expand pats thr fuel c st).2, check pats p.1 p.2 = true) → Sound S st
  | 0, c, st, _, h => check_sound pats hpats c st (h (c, st) (by simp [expand]))
  | fuel + 1, c, st, h1, h => by
    rw [expand] at h1 h
    by_cases hs : Nat.ble (size c) thr = true
    · rw [if_pos hs] at h
      exact check_sound pats hpats c st (h (c, st) List.mem_cons_self)
    · rw [if_neg hs] at h1 h
      dsimp only at h1 h
      rw [Bool.and_eq_true, List.all_eq_true] at h1
      refine nodeK_sound pats hpats c st h1.1 fun p hp => ?_
      have hm : expand pats thr fuel p.1 p.2 ∈
          (nodeK pats c st).2.map (fun p => expand pats thr fuel p.1 p.2) := List.mem_map.2 ⟨p, hp, rfl⟩
      exact expand_sound pats hpats thr fuel p.1 p.2 (h1.2 _ hm)
        fun q hq => h q (List.mem_flatMap.2 ⟨_, hm, hq⟩)

theorem all_of_take_drop {β : Type*} (q : β → Bool) (l : List β) (n : ℕ)
    (h : (l.take n).all q = true) (h' : (l.drop n).all q = true) : l.all q = true := by
  rw [← List.take_append_drop n l, List.all_append, h, h']; rfl

/-! ## the root -/

/-- the values of the root variables -/
def rootVal (T x y z : ℕ) : ℕ → ℤ := fun j =>
  if j = 0 then T else if j = 2 then x else if j = 3 then y else if j = 4 then z else 0

theorem root_false (hs : Sound S root) (B G E : Finset α) (hB : B ∈ S.H) (hG : G ∈ S.H) (hE : E ∈ S.H)
    (h3 : ∀ w ∈ B, w ∈ G → w ∉ E) (hx : (B ∩ E).card = S.x) (hy : (B ∩ G).card = S.y)
    (r1 : 156976 * S.k ≤ 187000 * S.T + 187000) (r2 : 187000 * S.T ≤ 156976 * S.k)
    (r3 : 2 * S.T ≤ 2 * S.y + S.k) (r4 : S.y ≤ S.x) (r5 : S.T + 2 * S.x + S.y ≤ 2 * S.k)
    (r6 : 3 * S.T + (G ∩ E).card ≤ S.x + S.y + 2 * S.k) (r7 : S.x + S.y ≤ S.k)
    (r8 : 10 * S.T ≤ S.x + 8 * S.k) : False := by
  set z := (G ∩ E).card with hz
  let F : ℕ → Finset α := fun i => if i = 0 then B else if i = 1 then G else E
  have F0 : F 0 = B := rfl
  have F1 : F 1 = G := rfl
  have F2 : F 2 = E := rfl
  have hBk : B.card = S.k := S.hu B hB
  have hGk : G.card = S.k := S.hu G hG
  have hEk : E.card = S.k := S.hu E hE
  have hzk : z ≤ S.k := hGk ▸ card_le_card inter_subset_left
  have hT : S.T ≤ S.k := by omega
  set v := rootVal S.T S.x S.y z with hv
  have v0 : v 0 = S.T := rfl
  have v2 : v 2 = S.x := rfl
  have v3 : v 3 = S.y := rfl
  have v4 : v 4 = z := rfl
  have r0 : Rep 5 v (S.k : ℤ) (Ex.var 0) (S.T : ℤ) := v0 ▸ Rep.var (by norm_num)
  have rx : Rep 5 v (S.k : ℤ) (Ex.var 2) (S.x : ℤ) := v2 ▸ Rep.var (by norm_num)
  have ry : Rep 5 v (S.k : ℤ) (Ex.var 3) (S.y : ℤ) := v3 ▸ Rep.var (by norm_num)
  have rz : Rep 5 v (S.k : ℤ) (Ex.var 4) (z : ℤ) := v4 ▸ Rep.var (by norm_num)
  have rK : Rep 5 v (S.k : ℤ) Ex.K (S.k : ℤ) := Rep.theK
  -- signatures for the clique of the three members
  have hm : ∀ i, (7 : ℕ).testBit i = true → i = 0 ∨ i = 1 ∨ i = 2 := by
    intro i hi
    have : i < 3 := by
      by_contra hc
      have h8 : 7 < 2 ^ i := lt_of_lt_of_le (by norm_num : 7 < 2 ^ 3)
        (Nat.pow_le_pow_right (by norm_num) (not_lt.1 hc))
      rw [Nat.testBit_lt_two_pow h8] at hi
      exact Bool.false_ne_true hi
    omega
  have huni : ∀ w, w ∈ uni F 7 ↔ w ∈ B ∨ w ∈ G ∨ w ∈ E := by
    intro w
    rw [mem_uni]
    constructor
    · rintro ⟨i, hi, hw⟩
      rcases hm i hi with rfl | rfl | rfl
      · exact Or.inl hw
      · exact Or.inr (Or.inl hw)
      · exact Or.inr (Or.inr hw)
    · rintro (h | h | h)
      · exact ⟨0, by decide, h⟩
      · exact ⟨1, by decide, h⟩
      · exact ⟨2, by decide, h⟩
  have hsig : ∀ w (s : ℕ), s < 8 → (sig F 7 w = s ↔
      ((w ∈ B ↔ s.testBit 0 = true) ∧ (w ∈ G ↔ s.testBit 1 = true) ∧ (w ∈ E ↔ s.testBit 2 = true))) := by
    intro w s hs8
    constructor
    · rintro rfl
      refine ⟨?_, ?_, ?_⟩
      · rw [testBit_sig, F0]; exact ⟨fun h => ⟨by decide, h⟩, fun h => h.2⟩
      · rw [testBit_sig, F1]; exact ⟨fun h => ⟨by decide, h⟩, fun h => h.2⟩
      · rw [testBit_sig, F2]; exact ⟨fun h => ⟨by decide, h⟩, fun h => h.2⟩
    · rintro ⟨h0, h1, h2⟩
      refine Nat.eq_of_testBit_eq fun i => ?_
      rw [Bool.eq_iff_iff, testBit_sig]
      by_cases hi : i < 3
      · have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases this with rfl | rfl | rfl
        · rw [F0, ← h0]; exact ⟨fun h => h.2, fun h => ⟨by decide, h⟩⟩
        · rw [F1, ← h1]; exact ⟨fun h => h.2, fun h => ⟨by decide, h⟩⟩
        · rw [F2, ← h2]; exact ⟨fun h => h.2, fun h => ⟨by decide, h⟩⟩
      · have h8 : s < 2 ^ i := lt_of_lt_of_le (by omega : s < 2 ^ 3)
          (Nat.pow_le_pow_right (by norm_num) (not_lt.1 hi))
        rw [Nat.testBit_lt_two_pow h8]
        refine iff_of_false (fun h => ?_) Bool.false_ne_true
        rcases hm i h.1 with rfl | rfl | rfl <;> omega
  -- the six cells
  have cellEq : ∀ (s : ℕ), 0 < s → s < 8 → ∀ (X : Finset α),
      (∀ w, w ∈ X ↔ ((w ∈ B ↔ s.testBit 0 = true) ∧ (w ∈ G ↔ s.testBit 1 = true) ∧
        (w ∈ E ↔ s.testBit 2 = true))) → cell F 7 s = X := by
    intro s hs0 hs8 X hX
    ext w
    rw [cell, mem_filter, mem_uni_sig, hX, ← hsig w s hs8]
    exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
  have c5 : cell F 7 5 = B ∩ E := by
    refine cellEq 5 (by norm_num) (by norm_num) _ fun w => ?_
    rw [mem_inter, show Nat.testBit 5 0 = true from rfl, show Nat.testBit 5 1 = false from rfl,
      show Nat.testBit 5 2 = true from rfl]
    have := h3 w
    simp only [iff_true, Bool.false_eq_true, iff_false]
    tauto
  have c3 : cell F 7 3 = B ∩ G := by
    refine cellEq 3 (by norm_num) (by norm_num) _ fun w => ?_
    rw [mem_inter, show Nat.testBit 3 0 = true from rfl, show Nat.testBit 3 1 = true from rfl,
      show Nat.testBit 3 2 = false from rfl]
    have := h3 w
    simp only [iff_true, Bool.false_eq_true, iff_false]
    tauto
  have c6 : cell F 7 6 = G ∩ E := by
    refine cellEq 6 (by norm_num) (by norm_num) _ fun w => ?_
    rw [mem_inter, show Nat.testBit 6 0 = false from rfl, show Nat.testBit 6 1 = true from rfl,
      show Nat.testBit 6 2 = true from rfl]
    have := h3 w
    simp only [iff_true, Bool.false_eq_true, iff_false]
    tauto
  have c1 : cell F 7 1 = B \ (B ∩ E ∪ B ∩ G) := by
    refine cellEq 1 (by norm_num) (by norm_num) _ fun w => ?_
    rw [mem_sdiff, mem_union, mem_inter, mem_inter, show Nat.testBit 1 0 = true from rfl,
      show Nat.testBit 1 1 = false from rfl, show Nat.testBit 1 2 = false from rfl]
    simp only [iff_true, Bool.false_eq_true, iff_false]
    tauto
  have c2 : cell F 7 2 = G \ (B ∩ G ∪ G ∩ E) := by
    refine cellEq 2 (by norm_num) (by norm_num) _ fun w => ?_
    rw [mem_sdiff, mem_union, mem_inter, mem_inter, show Nat.testBit 2 0 = false from rfl,
      show Nat.testBit 2 1 = true from rfl, show Nat.testBit 2 2 = false from rfl]
    simp only [iff_true, Bool.false_eq_true, iff_false]
    tauto
  have c4 : cell F 7 4 = E \ (B ∩ E ∪ G ∩ E) := by
    refine cellEq 4 (by norm_num) (by norm_num) _ fun w => ?_
    rw [mem_sdiff, mem_union, mem_inter, mem_inter, show Nat.testBit 4 0 = false from rfl,
      show Nat.testBit 4 1 = false from rfl, show Nat.testBit 4 2 = true from rfl]
    simp only [iff_true, Bool.false_eq_true, iff_false]
    tauto
  have only : ∀ (X P Q : Finset α), P ⊆ X → Q ⊆ X → Disjoint P Q →
      ((X \ (P ∪ Q)).card : ℤ) = (X.card : ℤ) - P.card - Q.card := by
    intro X P Q hP hQ hd
    have h1 := card_sdiff_add_card_eq_card (union_subset hP hQ)
    rw [card_union_of_disjoint hd] at h1
    omega
  have k1 : ((cell F 7 1).card : ℤ) = (S.k : ℤ) - S.x - S.y := by
    rw [c1, only B (B ∩ E) (B ∩ G) inter_subset_left inter_subset_left, hx, hy, hBk]
    rw [disjoint_left]
    intro w h1 h2
    rw [mem_inter] at h1 h2
    exact h3 w h1.1 h2.2 h1.2
  have k2 : ((cell F 7 2).card : ℤ) = (S.k : ℤ) - S.y - z := by
    rw [c2, only G (B ∩ G) (G ∩ E) inter_subset_right inter_subset_left, hy, ← hz, hGk]
    rw [disjoint_left]
    intro w h1 h2
    rw [mem_inter] at h1 h2
    exact h3 w h1.1 h1.2 h2.2
  have k4 : ((cell F 7 4).card : ℤ) = (S.k : ℤ) - S.x - z := by
    rw [c4, only E (B ∩ E) (G ∩ E) inter_subset_right inter_subset_right, hx, ← hz, hEk]
    rw [disjoint_left]
    intro w h1 h2
    rw [mem_inter] at h1 h2
    exact h3 w h1.1 h2.1 h1.2
  have hclq : CliqueOK F 3 5 v (S.k : ℤ) ⟨7, rootAtoms⟩ := by
    refine ⟨by norm_num, ?_, ?_, ?_, ?_, ?_⟩
    · show [5, 3, 6, 1, 2, 4].Nodup
      decide
    · intro a ha
      have : a.1 ∈ [5, 3, 6, 1, 2, 4] := List.mem_map_of_mem (f := Prod.fst) ha
      intro h0
      rw [h0] at this
      exact absurd this (by decide)
    · intro a ha
      have : a.1 ∈ [5, 3, 6, 1, 2, 4] := List.mem_map_of_mem (f := Prod.fst) ha
      have key : ∀ m ∈ [5, 3, 6, 1, 2, 4], m &&& 7 = m := by decide
      exact key _ this
    · intro w hw
      have h1 : sig F 7 w ≠ 0 := mem_uni_sig.1 hw
      have h2 : sig F 7 w ≤ 7 := sig_le F 7 w
      have h7 : sig F 7 w ≠ 7 := by
        intro h
        have := (hsig w 7 (by norm_num)).1 h
        rw [show Nat.testBit 7 0 = true from rfl, show Nat.testBit 7 1 = true from rfl,
          show Nat.testBit 7 2 = true from rfl] at this
        simp only [iff_true] at this
        exact h3 w this.1 this.2.1 this.2.2
      have : sig F 7 w ∈ [5, 3, 6, 1, 2, 4] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        omega
      obtain ⟨a, ha, e⟩ := List.mem_map.1 (show sig F 7 w ∈ rootAtoms.map Prod.fst from this)
      exact ⟨a, ha, e⟩
    · intro a ha
      simp only [rootAtoms, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
      · show Rep 5 v _ (Ex.var 2) ((cell F 7 5).card : ℤ)
        rw [c5, hx]; exact rx
      · show Rep 5 v _ (Ex.var 3) ((cell F 7 3).card : ℤ)
        rw [c3, hy]; exact ry
      · show Rep 5 v _ (Ex.var 4) ((cell F 7 6).card : ℤ)
        rw [c6, ← hz]; exact rz
      · show Rep 5 v _ ((Ex.K.sub (Ex.var 2)).sub (Ex.var 3)) ((cell F 7 1).card : ℤ)
        rw [k1]; exact (rK.sub rx).sub ry
      · show Rep 5 v _ ((Ex.K.sub (Ex.var 3)).sub (Ex.var 4)) ((cell F 7 2).card : ℤ)
        rw [k2]; exact (rK.sub ry).sub rz
      · show Rep 5 v _ ((Ex.K.sub (Ex.var 2)).sub (Ex.var 4)) ((cell F 7 4).card : ℤ)
        rw [k4]; exact (rK.sub rx).sub rz
  have hrows : ∀ e ∈ rootRows, Holds 5 v (S.k : ℤ) e := by
    intro e he
    simp only [rootRows, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine Holds.of (((r0.smul T1D).sub (rK.smul T1N)).add (Rep.const (T1D : ℤ))) ?_
      simp only [T1D, T1N]; push_cast; omega
    · refine Holds.of ((rK.smul T1N).sub (r0.smul T1D)) ?_
      simp only [T1D, T1N]; push_cast; omega
    · refine Holds.of (((ry.smul 2).sub (r0.smul 2)).add rK) ?_
      push_cast; omega
    · refine Holds.of (rx.sub ry) ?_
      omega
    · refine Holds.of ((((rK.smul 2).sub r0).sub (rx.smul 2)).sub ry) ?_
      push_cast; omega
    · refine Holds.of ((((rx.add ry).sub (r0.smul 3)).add (rK.smul 2)).sub rz) ?_
      push_cast; omega
    · refine Holds.of ((rK.sub rx).sub ry) ?_
      omega
    · refine Holds.of ((rx.sub (r0.smul 10)).add (rK.smul 8)) ?_
      push_cast; omega
  refine hs F v ?_
  refine Inv.add (S := S) (st := ⟨3, 5, [⟨7, rootAtoms⟩], []⟩) ?_ hrows
  refine ⟨fun i hi => ?_, fun j => ?_, v0, v2, v3, ⟨le_rfl, by unfold NVMAX; norm_num⟩, by norm_num,
    by rw [F0, F1]; exact hy, fun c hc => ?_, fun e he => by simp at he⟩
  · have : i = 0 ∨ i = 1 ∨ i = 2 := by
      have : i < 3 := hi
      omega
    rcases this with rfl | rfl | rfl
    · exact hB
    · exact hG
    · exact hE
  · simp only [hv, rootVal]
    split
    · exact ⟨Int.natCast_nonneg _, by exact_mod_cast hT⟩
    split
    · exact ⟨Int.natCast_nonneg _, by omega⟩
    split
    · exact ⟨Int.natCast_nonneg _, by omega⟩
    split
    · exact ⟨Int.natCast_nonneg _, by exact_mod_cast hzk⟩
    · exact ⟨le_rfl, Int.natCast_nonneg _⟩
  · rw [List.mem_singleton] at hc; subst hc
    exact hclq

end Cand
