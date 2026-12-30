import Cand.Sem

/-!
# Soundness of a request

A request takes, from the atoms of a clique, at most `M` points; some member avoids them. The new
atoms are fresh variables.
-/

namespace Cand

open Finset

variable {α : Type*} [DecidableEq α]

/-! ## signatures after adding a member -/

theorem sig_update_old {E : ℕ → Finset α} {nm cm : ℕ} (h : cm < 2 ^ nm) (W : Finset α) (z : α) :
    sig (Function.update E nm W) cm z = sig E cm z := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Bool.eq_iff_iff, testBit_sig, testBit_sig]
  refine and_congr_right fun hi => ?_
  have : i ≠ nm := by
    rintro rfl
    exact absurd (Nat.ge_two_pow_of_testBit hi) (not_le.2 h)
  rw [Function.update_of_ne this]

theorem uni_update_old {E : ℕ → Finset α} {nm cm : ℕ} (h : cm < 2 ^ nm) (W : Finset α) :
    uni (Function.update E nm W) cm = uni E cm := by
  ext z
  rw [mem_uni_sig, mem_uni_sig, sig_update_old h]

theorem cell_update_old {E : ℕ → Finset α} {nm cm : ℕ} (h : cm < 2 ^ nm) (W : Finset α) (m : ℕ) :
    cell (Function.update E nm W) cm m = cell E cm m := by
  unfold cell
  rw [uni_update_old h]
  exact filter_congr fun z _ => by rw [sig_update_old h]

theorem sig_update_new {E : ℕ → Finset α} {nm cm : ℕ} (h : cm < 2 ^ nm) (W : Finset α) (z : α) :
    sig (Function.update E nm W) (cm ||| 2 ^ nm) z = sig E cm z ||| (if z ∈ W then 2 ^ nm else 0) := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Bool.eq_iff_iff, Nat.testBit_or, Bool.or_eq_true, testBit_sig, testBit_sig, Nat.testBit_or,
    Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq]
  by_cases hi : nm = i
  · subst hi
    have h0 : cm.testBit nm = false := Nat.testBit_lt_two_pow h
    rw [Function.update_self]
    by_cases hz : z ∈ W
    · rw [if_pos hz]; simp [h0, hz]
    · rw [if_neg hz]; simp [h0, hz]
  · rw [Function.update_of_ne (Ne.symm hi)]
    have : (if z ∈ W then 2 ^ nm else 0).testBit i = false := by
      split
      · rw [Nat.testBit_two_pow]; simp [hi]
      · exact Nat.zero_testBit i
    rw [this]; simp [hi]

theorem sig_lt {E : ℕ → Finset α} {nm cm : ℕ} (h : cm < 2 ^ nm) (z : α) : sig E cm z < 2 ^ nm :=
  lt_of_le_of_lt (sig_le E cm z) h

theorem or_two_pow_testBit {s nm : ℕ} (hs : s < 2 ^ nm) (i : ℕ) :
    (s ||| 2 ^ nm).testBit i = true ↔ s.testBit i = true ∨ i = nm := by
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq, eq_comm (a := nm)]

theorem or_two_pow_ne {s t nm : ℕ} (hs : s < 2 ^ nm) (ht : t < 2 ^ nm) : s ||| 2 ^ nm ≠ t := by
  intro h
  have h1 : (s ||| 2 ^ nm).testBit nm = true := (or_two_pow_testBit hs nm).2 (Or.inr rfl)
  rw [h, Nat.testBit_lt_two_pow ht] at h1
  exact Bool.false_ne_true h1

theorem or_two_pow_inj {s t nm : ℕ} (hs : s < 2 ^ nm) (ht : t < 2 ^ nm) (h : s ||| 2 ^ nm = t ||| 2 ^ nm) :
    s = t := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  by_cases hi : i = nm
  · subst hi; rw [Nat.testBit_lt_two_pow hs, Nat.testBit_lt_two_pow ht]
  · have h1 := or_two_pow_testBit hs i
    have h2 := or_two_pow_testBit ht i
    rw [h] at h1
    rw [Bool.eq_iff_iff]
    have := h1.symm.trans h2
    simpa [hi] using this

section cells

variable {E : ℕ → Finset α} {nm cm : ℕ} (h : cm < 2 ^ nm) (W : Finset α)
include h

theorem uni_update_new : uni (Function.update E nm W) (cm ||| 2 ^ nm) = uni E cm ∪ W := by
  ext z
  rw [mem_union, mem_uni_sig, mem_uni_sig, sig_update_new h, Ne, Nat.or_eq_zero_iff, not_and_or]
  refine or_congr Iff.rfl ?_
  by_cases hz : z ∈ W
  · simp [hz]
  · simp [hz]

theorem cell_new_out {m : ℕ} (hm : m < 2 ^ nm) (hm0 : m ≠ 0) :
    cell (Function.update E nm W) (cm ||| 2 ^ nm) m = cell E cm m \ W := by
  ext z
  rw [mem_sdiff, cell, cell, mem_filter, mem_filter, mem_uni_sig, mem_uni_sig, sig_update_new h]
  by_cases hz : z ∈ W
  · rw [if_pos hz]
    constructor
    · rintro ⟨_, h2⟩
      exact absurd h2 (or_two_pow_ne (sig_lt h z) hm)
    · rintro ⟨_, h2⟩
      exact absurd hz h2
  · rw [if_neg hz, Nat.or_zero]
    exact ⟨fun h' => ⟨h', hz⟩, fun h' => h'.1⟩

theorem cell_new_in {m : ℕ} (hm : m < 2 ^ nm) (hm0 : m ≠ 0) :
    cell (Function.update E nm W) (cm ||| 2 ^ nm) (m ||| 2 ^ nm) = cell E cm m ∩ W := by
  ext z
  rw [mem_inter, cell, cell, mem_filter, mem_filter, mem_uni_sig, mem_uni_sig, sig_update_new h]
  by_cases hz : z ∈ W
  · rw [if_pos hz]
    constructor
    · rintro ⟨_, h2⟩
      have := or_two_pow_inj (sig_lt h z) hm h2
      exact ⟨⟨this ▸ hm0, this⟩, hz⟩
    · rintro ⟨⟨_, h2⟩, _⟩
      refine ⟨fun h0 => ?_, by rw [h2]⟩
      rw [Nat.or_eq_zero_iff] at h0
      exact absurd h0.2 (Nat.two_pow_pos nm).ne'
  · rw [if_neg hz, Nat.or_zero]
    constructor
    · rintro ⟨_, h2⟩
      exact absurd h2.symm (or_two_pow_ne hm (sig_lt h z))
    · rintro ⟨_, h2⟩
      exact absurd h2 hz

theorem cell_new_only :
    cell (Function.update E nm W) (cm ||| 2 ^ nm) (2 ^ nm) = W \ uni E cm := by
  ext z
  rw [mem_sdiff, cell, mem_filter, mem_uni_sig, mem_uni_sig, sig_update_new h, not_not]
  by_cases hz : z ∈ W
  · rw [if_pos hz]
    constructor
    · rintro ⟨_, h2⟩
      refine ⟨hz, ?_⟩
      have : sig E cm z ||| 2 ^ nm = 0 ||| 2 ^ nm := by rw [h2, Nat.zero_or]
      exact or_two_pow_inj (sig_lt h z) (Nat.two_pow_pos nm) this
    · rintro ⟨_, h2⟩
      rw [h2, Nat.zero_or]
      exact ⟨(Nat.two_pow_pos nm).ne', rfl⟩
  · rw [if_neg hz, Nat.or_zero]
    constructor
    · rintro ⟨_, h2⟩
      exact absurd h2 (sig_lt h z).ne
    · rintro ⟨h2, _⟩
      exact absurd h2 hz

end cells

/-! ## the new variables -/

theorem splitAll_spec (full : List ℕ) (bit : ℕ) {K : ℤ} (cardc cardw : ℕ → ℕ)
    (hw : ∀ m, cardw m ≤ cardc m) (hwK : ∀ m, (cardw m : ℤ) ≤ K) :
    ∀ (l : List (ℕ × Ex)) (nv : ℕ) (v : ℕ → ℤ), (l.map Prod.fst).Nodup →
      (∀ j, 0 ≤ v j ∧ v j ≤ K) → (∀ a ∈ l, Rep nv v K a.2 (cardc a.1)) →
      (∀ a ∈ l, a.1 ∈ full → cardw a.1 = 0) →
      let r := splitAll full bit l nv
      ∃ v' : ℕ → ℤ, (∀ j < nv, v' j = v j) ∧ (∀ j, 0 ≤ v' j ∧ v' j ≤ K) ∧ nv ≤ r.nv ∧
        (∀ p ∈ r.atoms, ∃ a ∈ l,
          (p.1 = a.1 ∧ Rep r.nv v' K p.2 ((cardc a.1 : ℤ) - cardw a.1)) ∨
          (p.1 = a.1 ||| bit ∧ a.1 ∉ full ∧ Rep r.nv v' K p.2 (cardw a.1))) ∧
        (∀ row ∈ r.rows, Holds r.nv v' K row) ∧
        (∀ p ∈ r.ws, p.1 ∈ l.map Prod.fst) ∧
        (∀ a ∈ l, Rep r.nv v' K (getA r.ws a.1) (cardw a.1)) ∧
        Rep r.nv v' K (Ex.sum (r.ws.map Prod.snd)) ((l.map (fun a => (cardw a.1 : ℤ))).sum)
  | [], nv, v, _, hv, _, _ => by
    exact ⟨v, fun _ _ => rfl, hv, le_rfl, by simp [splitAll], by simp [splitAll], by simp [splitAll],
      by simp, by simpa [splitAll, Ex.sum] using Rep.zero⟩
  | a :: l, nv, v, hnd, hv, hrep, hfull => by
    rw [List.map_cons, List.nodup_cons] at hnd
    by_cases hf : a.1 ∈ full
    · have hf' : full.contains a.1 = true := by simpa using hf
      obtain ⟨v', h1, h2, h3, h4, h5, h6, h7, h8⟩ := splitAll_spec full bit cardc cardw hw hwK l nv v
        hnd.2 hv (fun b hb => hrep b (List.mem_cons_of_mem _ hb))
        (fun b hb => hfull b (List.mem_cons_of_mem _ hb))
      have hw0 : cardw a.1 = 0 := hfull a List.mem_cons_self hf
      have hr : splitAll full bit (a :: l) nv
          = ⟨(splitAll full bit l nv).nv, a :: (splitAll full bit l nv).atoms,
              (splitAll full bit l nv).rows, (splitAll full bit l nv).ws⟩ := by
        rw [splitAll, if_pos hf']
      have hget : getA (splitAll full bit l nv).ws a.1 = Ex.zero := by
        unfold getA
        split
        · rename_i b hb
          have h9 := h6 b (List.mem_of_find?_eq_some hb)
          have h10 := List.find?_some hb
          rw [beq_iff_eq] at h10
          exact absurd (h10 ▸ h9) hnd.1
        · rfl
      intro r
      simp only [r, hr]
      refine ⟨v', h1, h2, h3, ?_, h5, fun p hp => List.mem_cons_of_mem _ (h6 p hp), ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.1 hp with rfl | hp
        · refine ⟨p, List.mem_cons_self, Or.inl ⟨rfl, ?_⟩⟩
          rw [hw0]
          simpa using (hrep p List.mem_cons_self).mono h3 h1
        · obtain ⟨b, hb, h⟩ := h4 p hp
          exact ⟨b, List.mem_cons_of_mem _ hb, h⟩
      · intro b hb
        rcases List.mem_cons.1 hb with rfl | hb
        · rw [hget, hw0]; exact Rep.zero
        · exact h7 b hb
      · rw [List.map_cons, List.sum_cons, hw0, Nat.cast_zero, zero_add]
        exact h8
    · have hf' : ¬ full.contains a.1 = true := by simpa using hf
      let v1 : ℕ → ℤ := Function.update v nv (cardw a.1)
      have hv1 : ∀ j, 0 ≤ v1 j ∧ v1 j ≤ K := by
        intro j
        by_cases hj : j = nv
        · subst hj
          simp only [v1, Function.update_self]
          exact ⟨Int.natCast_nonneg _, hwK _⟩
        · simp only [v1, Function.update_of_ne hj]; exact hv j
      have h01 : ∀ j < nv, v1 j = v j := fun j hj => Function.update_of_ne (Nat.ne_of_lt hj) _ _
      obtain ⟨v', h1, h2, h3, h4, h5, h6, h7, h8⟩ := splitAll_spec full bit cardc cardw hw hwK l (nv + 1) v1
        hnd.2 hv1 (fun b hb => (hrep b (List.mem_cons_of_mem _ hb)).mono (Nat.le_succ _) h01)
        (fun b hb => hfull b (List.mem_cons_of_mem _ hb))
      have hr : splitAll full bit (a :: l) nv
          = ⟨(splitAll full bit l (nv + 1)).nv,
              (a.1, a.2.sub (Ex.var nv)) :: (a.1 ||| bit, Ex.var nv) :: (splitAll full bit l (nv + 1)).atoms,
              a.2.sub (Ex.var nv) :: (splitAll full bit l (nv + 1)).rows,
              (a.1, Ex.var nv) :: (splitAll full bit l (nv + 1)).ws⟩ := by
        rw [splitAll, if_neg hf']
      have hnvle : nv ≤ (splitAll full bit l (nv + 1)).nv := le_trans (Nat.le_succ _) h3
      have hvnv : v' nv = cardw a.1 := by
        rw [h1 nv (Nat.lt_succ_self _)]; exact Function.update_self ..
      have hvar : Rep (splitAll full bit l (nv + 1)).nv v' K (Ex.var nv) (cardw a.1) := by
        have := Rep.var (v := v') (K := K) (n := (splitAll full bit l (nv + 1)).nv) (j := nv)
          (lt_of_lt_of_le (Nat.lt_succ_self _) h3)
        rwa [hvnv] at this
      have hold : Rep (splitAll full bit l (nv + 1)).nv v' K a.2 (cardc a.1) :=
        (hrep a List.mem_cons_self).mono hnvle fun j hj => by
          rw [h1 j (Nat.lt_succ_of_lt hj), h01 j hj]
      have hsub := hold.sub hvar
      intro r
      simp only [r, hr]
      refine ⟨v', fun j hj => by rw [h1 j (Nat.lt_succ_of_lt hj), h01 j hj], h2, hnvle, ?_, ?_, ?_, ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.1 hp with rfl | hp
        · exact ⟨a, List.mem_cons_self, Or.inl ⟨rfl, hsub⟩⟩
        rcases List.mem_cons.1 hp with rfl | hp
        · exact ⟨a, List.mem_cons_self, Or.inr ⟨rfl, hf, hvar⟩⟩
        · obtain ⟨b, hb, h⟩ := h4 p hp
          exact ⟨b, List.mem_cons_of_mem _ hb, h⟩
      · intro row hrow
        rcases List.mem_cons.1 hrow with rfl | hrow
        · exact Holds.of hsub (by have := hw a.1; omega)
        · exact h5 row hrow
      · intro p hp
        rcases List.mem_cons.1 hp with rfl | hp
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (h6 p hp)
      · intro b hb
        rcases List.mem_cons.1 hb with rfl | hb
        · have : getA ((b.1, Ex.var nv) :: (splitAll full bit l (nv + 1)).ws) b.1 = Ex.var nv := by
            simp [getA]
          rw [this]; exact hvar
        · have hne : a.1 ≠ b.1 := fun h => hnd.1 (h ▸ List.mem_map_of_mem hb)
          have : getA ((a.1, Ex.var nv) :: (splitAll full bit l (nv + 1)).ws) b.1
              = getA (splitAll full bit l (nv + 1)).ws b.1 := by
            unfold getA
            rw [List.find?_cons_of_neg (by simpa using hne)]
          rw [this]; exact h7 b hb
      · rw [List.map_cons, List.map_cons, List.sum_cons]
        exact hvar.add h8

/-- the atom masks after the split are distinct -/
theorem splitAll_nodup (full : List ℕ) {nm : ℕ} : ∀ (l : List (ℕ × Ex)) (nv : ℕ),
    (l.map Prod.fst).Nodup → (∀ a ∈ l, a.1 < 2 ^ nm) → (∀ a ∈ l, a.1 ≠ 0) →
    ((splitAll full (2 ^ nm) l nv).atoms.map Prod.fst).Nodup ∧
    ∀ p ∈ (splitAll full (2 ^ nm) l nv).atoms, ∃ a ∈ l, p.1 = a.1 ∨ p.1 = a.1 ||| 2 ^ nm
  | [], _, _, _, _ => by simp [splitAll]
  | a :: l, nv, hnd, hlt, hnz => by
    rw [List.map_cons, List.nodup_cons] at hnd
    have ha := hlt a List.mem_cons_self
    have hl : ∀ b ∈ l, b.1 < 2 ^ nm := fun b hb => hlt b (List.mem_cons_of_mem _ hb)
    have hz : ∀ b ∈ l, b.1 ≠ 0 := fun b hb => hnz b (List.mem_cons_of_mem _ hb)
    have fresh : ∀ (nv' : ℕ), (∀ p ∈ (splitAll full (2 ^ nm) l nv').atoms, ∃ b ∈ l, p.1 = b.1 ∨ p.1 = b.1 ||| 2 ^ nm) →
        a.1 ∉ (splitAll full (2 ^ nm) l nv').atoms.map Prod.fst ∧
        a.1 ||| 2 ^ nm ∉ (splitAll full (2 ^ nm) l nv').atoms.map Prod.fst := by
      intro nv' h
      constructor
      · intro hm
        obtain ⟨p, hp, h1⟩ := List.mem_map.1 hm
        obtain ⟨b, hb, h2 | h2⟩ := h p hp
        · exact hnd.1 (List.mem_map.2 ⟨b, hb, by rw [← h2, h1]⟩)
        · exact or_two_pow_ne (hl b hb) ha (h2.symm.trans h1)
      · intro hm
        obtain ⟨p, hp, h1⟩ := List.mem_map.1 hm
        obtain ⟨b, hb, h2 | h2⟩ := h p hp
        · exact or_two_pow_ne ha (hl b hb) (h1.symm.trans h2)
        · have := or_two_pow_inj (hl b hb) ha (h2.symm.trans h1)
          exact hnd.1 (List.mem_map.2 ⟨b, hb, this⟩)
    rw [splitAll]
    split
    · obtain ⟨ih1, ih2⟩ := splitAll_nodup full l nv hnd.2 hl hz
      refine ⟨?_, fun p hp => ?_⟩
      · show ((a :: (splitAll full (2 ^ nm) l nv).atoms).map Prod.fst).Nodup
        rw [List.map_cons, List.nodup_cons]
        exact ⟨(fresh nv ih2).1, ih1⟩
      · rcases List.mem_cons.1 hp with rfl | hp
        · exact ⟨p, List.mem_cons_self, Or.inl rfl⟩
        · obtain ⟨b, hb, h⟩ := ih2 p hp
          exact ⟨b, List.mem_cons_of_mem _ hb, h⟩
    · obtain ⟨ih1, ih2⟩ := splitAll_nodup full l (nv + 1) hnd.2 hl hz
      refine ⟨?_, fun p hp => ?_⟩
      · show (((a.1, a.2.sub (Ex.var nv)) :: (a.1 ||| 2 ^ nm, Ex.var nv) ::
          (splitAll full (2 ^ nm) l (nv + 1)).atoms).map Prod.fst).Nodup
        rw [List.map_cons, List.map_cons, List.nodup_cons, List.nodup_cons, List.mem_cons, not_or]
        refine ⟨⟨?_, (fresh _ ih2).1⟩, (fresh _ ih2).2, ih1⟩
        exact (or_two_pow_ne ha ha).symm
      · rcases List.mem_cons.1 hp with rfl | hp
        · exact ⟨a, List.mem_cons_self, Or.inl rfl⟩
        rcases List.mem_cons.1 hp with rfl | hp
        · exact ⟨a, List.mem_cons_self, Or.inr rfl⟩
        · obtain ⟨b, hb, h⟩ := ih2 p hp
          exact ⟨b, List.mem_cons_of_mem _ hb, h⟩

/-- every old atom is still there, in one or two pieces -/
theorem splitAll_covers (full : List ℕ) (bit : ℕ) : ∀ (l : List (ℕ × Ex)) (nv : ℕ), ∀ a ∈ l,
    (∃ p ∈ (splitAll full bit l nv).atoms, p.1 = a.1) ∧
    (a.1 ∉ full → ∃ p ∈ (splitAll full bit l nv).atoms, p.1 = a.1 ||| bit)
  | [], _, _, h => by simp at h
  | b :: l, nv, a, h => by
    rw [splitAll]
    split
    · rename_i hf
      rcases List.mem_cons.1 h with rfl | h
      · exact ⟨⟨a, List.mem_cons_self, rfl⟩, fun hn => absurd (by simpa using hf) hn⟩
      · obtain ⟨⟨p, hp, h1⟩, h2⟩ := splitAll_covers full bit l nv a h
        refine ⟨⟨p, List.mem_cons_of_mem _ hp, h1⟩, fun hn => ?_⟩
        obtain ⟨q, hq, h3⟩ := h2 hn
        exact ⟨q, List.mem_cons_of_mem _ hq, h3⟩
    · rcases List.mem_cons.1 h with rfl | h
      · exact ⟨⟨_, List.mem_cons_self, rfl⟩,
          fun _ => ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩⟩
      · obtain ⟨⟨p, hp, h1⟩, h2⟩ := splitAll_covers full bit l (nv + 1) a h
        refine ⟨⟨p, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp), h1⟩, fun hn => ?_⟩
        obtain ⟨q, hq, h3⟩ := h2 hn
        exact ⟨q, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq), h3⟩

/-! ## choosing the points to avoid -/

/-- the value of the numerator of an item (0 if the whole group is avoided) -/
def itemNum (v : ℕ → ℤ) (K : ℤ) (i : Item) : ℤ :=
  match i.part with
  | none => 0
  | some (num, _, _) => num.val v K

/-- how many points of the group of the item are avoided -/
def amount (v : ℕ → ℤ) (K : ℤ) (g : ℕ) (i : Item) : ℕ :=
  match i.part with
  | none => g
  | some (num, d, _) => min g (num.val v K / (d : ℤ)).toNat

theorem amount_le (v : ℕ → ℤ) (K : ℤ) (g : ℕ) (i : Item) : amount v K g i ≤ g := by
  unfold amount; split
  · exact le_rfl
  · exact Nat.min_le_left _ _

/-- the two inequalities of an item -/
theorem amount_bounds {d tau g : ℕ} {x : ℤ} (hd : 0 < d) (h1 : -((d * tau : ℕ) : ℤ) ≤ x)
    (h2 : -((d * tau : ℕ) : ℤ) ≤ (d : ℤ) * g - x) :
    (d : ℤ) * (min g (x / (d : ℤ)).toNat : ℕ) ≤ x + d * tau ∧
    x ≤ (d : ℤ) * (min g (x / (d : ℤ)).toNat : ℕ) + (d * tau + d - 1 : ℕ) := by
  have hd' : (0 : ℤ) < d := by exact_mod_cast hd
  have e1 := Int.mul_ediv_add_emod x (d : ℤ)
  have e2 := Int.emod_nonneg x hd'.ne'
  have e3 := Int.emod_lt_of_pos x hd'
  have hq : -(tau : ℤ) ≤ x / (d : ℤ) := by
    rw [Int.le_ediv_iff_mul_le hd']
    push_cast at h1
    linarith [mul_comm (tau : ℤ) d, neg_mul (tau : ℤ) d]
  have hc : ((d * tau + d - 1 : ℕ) : ℤ) = d * tau + d - 1 := by
    have : 1 ≤ d * tau + d := by omega
    rw [Nat.cast_sub this]; push_cast; ring
  rw [hc]
  push_cast at h1 h2
  have htau : (0 : ℤ) ≤ d * tau := mul_nonneg hd'.le (Int.natCast_nonneg _)
  have hz : (0 : ℤ) ≤ (d : ℤ) * g := mul_nonneg hd'.le (Int.natCast_nonneg _)
  rcases le_total ((x / (d : ℤ)).toNat) g with h | h
  · rw [Nat.min_eq_right h]
    rcases le_or_gt 0 (x / (d : ℤ)) with hs | hs
    · have : (((x / (d : ℤ)).toNat : ℕ) : ℤ) = x / (d : ℤ) := Int.toNat_of_nonneg hs
      rw [this]
      constructor <;> nlinarith
    · have : (x / (d : ℤ)).toNat = 0 := by omega
      rw [this]
      have : (d : ℤ) * (x / (d : ℤ)) ≤ (d : ℤ) * (-1) := mul_le_mul_of_nonneg_left (by omega) hd'.le
      push_cast
      constructor <;> nlinarith
  · rw [Nat.min_eq_left h]
    rcases le_or_gt 0 (x / (d : ℤ)) with hs | hs
    · have hg : (g : ℤ) ≤ x / (d : ℤ) := by
        have : (((x / (d : ℤ)).toNat : ℕ) : ℤ) = x / (d : ℤ) := Int.toNat_of_nonneg hs
        rw [← this]; exact_mod_cast h
      have : (d : ℤ) * g ≤ d * (x / (d : ℤ)) := mul_le_mul_of_nonneg_left hg hd'.le
      constructor <;> nlinarith
    · have : g = 0 := by omega
      subst this
      have : (d : ℤ) * (x / (d : ℤ)) ≤ (d : ℤ) * (-1) := mul_le_mul_of_nonneg_left (by omega) hd'.le
      push_cast at h2 ⊢
      constructor <;> nlinarith

/-- subsets of disjoint groups, of prescribed sizes -/
theorem choose_avoid (grp : Item → Finset α) (am : Item → ℕ) : ∀ items : List Item,
    (∀ i ∈ items, am i ≤ (grp i).card) →
    ∃ A : Finset α, A.card ≤ (items.map am).sum ∧
      ∀ i ∈ items, ∃ B ⊆ grp i, B.card = am i ∧ B ⊆ A
  | [], _ => ⟨∅, by simp, by simp⟩
  | i :: l, h => by
    obtain ⟨A, hA, hsub⟩ := choose_avoid grp am l fun j hj => h j (List.mem_cons_of_mem _ hj)
    obtain ⟨B, hB, hBc⟩ := exists_subset_card_eq (h i List.mem_cons_self)
    refine ⟨B ∪ A, ?_, fun j hj => ?_⟩
    · rw [List.map_cons, List.sum_cons]
      exact le_trans (card_union_le _ _) (by omega)
    · rcases List.mem_cons.1 hj with rfl | hj
      · exact ⟨B, hB, hBc, subset_union_left⟩
      · obtain ⟨B', h1, h2, h3⟩ := hsub j hj
        exact ⟨B', h1, h2, h3.trans subset_union_right⟩

/-! ## obligations -/

theorem checkObls_sound {S : Sys α} {st : St} {E : ℕ → Finset α} {v : ℕ → ℤ} (hI : Inv S st E v) :
    ∀ (os : List (Ex × ℕ)) (ls : List (ℕ × ℕ)), checkObls st.rows os ls = true →
      ∀ p ∈ os, ∀ x, Rep st.nv v (S.k : ℤ) p.1 x → -(p.2 : ℤ) ≤ x
  | [], _, _, _, hp, _, _ => by simp at hp
  | (e, marg) :: os, [], h, _, _, _, _ => by simp [checkObls] at h
  | (e, marg) :: os, (es, bs) :: ls, h, p, hp, x, hx => by
    rw [checkObls, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hp with rfl | hp
    · by_contra hc
      refine hI.refute h.1 fun r hr => ?_
      rcases List.mem_cons.1 hr with rfl | hr
      · refine Holds.of (hx.neg.sub (Rep.const ((marg + 1 : ℕ) : ℤ))) ?_
        push_cast at hc ⊢
        omega
      · exact hI.rows r hr
    · exact checkObls_sound hI os ls h.2 p hp x hx

/-! ## the request rule -/

variable {S : Sys α} {st : St}

theorem mem_itemRows (atoms ws : List (ℕ × Ex)) : ∀ (items : List Item) (rows : List Ex) (e : Ex),
    e ∈ items.foldl (itemRow atoms ws) rows → e ∈ rows ∨
      ∃ i ∈ items, ∃ num d tau, i.part = some (num, d, tau) ∧
        e = ((Ex.smul d ((gsize atoms i.sigs).sub (gsize ws i.sigs))).sub num.ex).add
          (Ex.const ((d * tau + d - 1 : ℕ) : ℤ))
  | [], _, _, h => Or.inl h
  | i :: l, rows, e, h => by
    rw [List.foldl_cons] at h
    rcases mem_itemRows atoms ws l _ e h with h | ⟨j, hj, h⟩
    · unfold itemRow at h
      split at h
      · exact Or.inl h
      · rename_i num d tau hp
        rcases List.mem_cons.1 h with h | h
        · exact Or.inr ⟨i, List.mem_cons_self, num, d, tau, hp, h⟩
        · exact Or.inl h
    · exact Or.inr ⟨j, List.mem_cons_of_mem _ hj, h⟩

theorem req_sound {ci : ℕ} {keep : Bool} {cl : Clq} {items : List Item} {L beta : ℕ}
    {obls : List (ℕ × ℕ)} (hcl : st.cls[ci]? = some cl) (hok : reqOK st cl items L beta obls = true)
    (hnv : (reqSt st ci keep cl items).nv ≤ NVMAX) (hs : Sound S (reqSt st ci keep cl items)) :
    Sound S st := by
  intro E v hI
  have hC := hI.cl cl (List.mem_of_getElem? hcl)
  simp only [reqOK, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hok
  obtain ⟨⟨⟨⟨hitems, hL⟩, hnums⟩, hdelta⟩, hobls⟩ := hok
  rw [itemsOK, Bool.and_eq_true, nodupB_iff, List.all_eq_true] at hitems
  obtain ⟨hnd, hhas⟩ := hitems
  rw [numsOK, List.all_eq_true] at hnums
  have hK : (0 : ℤ) ≤ (S.k : ℤ) := Int.natCast_nonneg _
  -- groups
  let cardc : ℕ → ℕ := fun m => (cell E cl.mem m).card
  let gc : Item → ℕ := fun i => (i.sigs.map cardc).sum
  let grp : Item → Finset α := fun i => (uni E cl.mem).filter (fun z => sig E cl.mem z ∈ i.sigs)
  have hsig_nd : ∀ i ∈ items, i.sigs.Nodup := by
    intro i hi
    exact (List.nodup_flatMap.1 hnd).1 i hi
  have hsig_has : ∀ i ∈ items, ∀ m ∈ i.sigs, hasA cl.atoms m = true := fun i hi m hm =>
    hhas m (List.mem_flatMap.2 ⟨i, hi, hm⟩)
  have hgrp : ∀ i ∈ items, (grp i).card = gc i := fun i hi => card_group E cl.mem i.sigs (hsig_nd i hi)
  have hgrep : ∀ i ∈ items, Rep st.nv v (S.k : ℤ) (gsize cl.atoms i.sigs) (gc i) := fun i hi =>
    gsize_rep (f := cardc) hC.val (hsig_has i hi)
  -- the obligations
  have hob := checkObls_sound hI _ _ hobls
  have hitem : ∀ i ∈ items, ∀ num d tau, i.part = some (num, d, tau) →
      0 < d ∧ d ∣ L ∧ Rep st.nv v (S.k : ℤ) num.ex (num.val v S.k) ∧
      -((d * tau : ℕ) : ℤ) ≤ num.val v S.k ∧
      -((d * tau : ℕ) : ℤ) ≤ (d : ℤ) * gc i - num.val v S.k := by
    intro i hi num d tau hp
    have h := hnums i hi
    rw [hp] at h
    simp only [Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at h
    obtain ⟨⟨hlin, hd⟩, hdiv⟩ := h
    have hrep := Lin.rep (v := v) (K := (S.k : ℤ)) hlin
    have hmem : ∀ q ∈ itemObls cl.atoms i, q ∈ oblList cl.atoms items L beta := fun q hq =>
      List.mem_append_left _ (List.mem_flatMap.2 ⟨i, hi, hq⟩)
    have hl : itemObls cl.atoms i
        = [(num.ex, d * tau), ((Ex.smul d (gsize cl.atoms i.sigs)).sub num.ex, d * tau)] := by
      rw [itemObls, hp]
    refine ⟨hd, Nat.dvd_of_mod_eq_zero hdiv, hrep, ?_, ?_⟩
    · exact hob _ (hmem _ (by rw [hl]; exact List.mem_cons_self)) _ hrep
    · exact hob _ (hmem _ (by rw [hl]; exact List.mem_cons_of_mem _ List.mem_cons_self)) _
        (((hgrep i hi).smul d).sub hrep)
  -- the amounts
  let am : Item → ℕ := fun i => amount v (S.k : ℤ) (gc i) i
  have hbudget : ∀ l : List Item, (∀ i ∈ l, i ∈ items) →
      ∃ X : ℤ, Rep st.nv v (S.k : ℤ) (budgetEx cl.atoms L l) X ∧
        X + (L : ℤ) * ((l.map am).sum : ℕ) ≤ (L : ℤ) * S.T + (L : ℤ) * (taus l : ℕ) := by
    intro l
    induction l with
    | nil =>
      intro _
      refine ⟨(L : ℤ) * v 0, (Rep.var (by have := hI.nv.1; omega)).smul L, ?_⟩
      simp [taus, hI.vT]
    | cons i l ih =>
      intro hl
      have hi := hl i List.mem_cons_self
      obtain ⟨X, hX, hXle⟩ := ih fun j hj => hl j (List.mem_cons_of_mem _ hj)
      cases hp : i.part with
      | none =>
        have hb : budgetEx cl.atoms L (i :: l)
            = (budgetEx cl.atoms L l).sub (Ex.smul L (gsize cl.atoms i.sigs)) := by
          rw [budgetEx, hp]
        have ha : am i = gc i := by simp only [am, amount, hp]
        have ht : taus (i :: l) = taus l := by simp [taus, hp]
        refine ⟨X - (L : ℤ) * gc i, hb ▸ hX.sub ((hgrep i hi).smul L), ?_⟩
        rw [List.map_cons, List.sum_cons, ha, ht]
        push_cast
        push_cast at hXle
        linarith
      | some q =>
        obtain ⟨num, d, tau⟩ := q
        obtain ⟨hd, hdvd, hrep, h1, h2⟩ := hitem i hi num d tau hp
        have hb : budgetEx cl.atoms L (i :: l)
            = (budgetEx cl.atoms L l).sub (Ex.smul (L / d) num.ex) := by
          rw [budgetEx, hp]
        have ha : am i = min (gc i) (num.val v S.k / (d : ℤ)).toNat := by simp only [am, amount, hp]
        have ht : taus (i :: l) = tau + taus l := by simp [taus, hp]
        refine ⟨X - ((L / d : ℕ) : ℤ) * num.val v S.k, hb ▸ hX.sub (hrep.smul (L / d)), ?_⟩
        rw [List.map_cons, List.sum_cons, ha, ht]
        have hb1 := (amount_bounds hd h1 h2).1
        have hLd : ((L / d : ℕ) : ℤ) * d = L := by exact_mod_cast Nat.div_mul_cancel hdvd
        have hm := mul_le_mul_of_nonneg_left hb1 (Int.natCast_nonneg (L / d))
        rw [← mul_assoc, hLd, mul_add, ← mul_assoc, hLd] at hm
        push_cast
        push_cast at hXle hm
        nlinarith [hm, hXle]
  obtain ⟨X, hX, hXle⟩ := hbudget items fun i hi => hi
  have hXge : -((L * beta : ℕ) : ℤ) ≤ X :=
    hob _ (List.mem_append_right _ List.mem_cons_self) _ hX
  have htotal : (items.map am).sum ≤ S.T + DELTA := by
    have hL' : (0 : ℤ) < L := by exact_mod_cast hL
    have : (L : ℤ) * ((items.map am).sum : ℕ) ≤ (L : ℤ) * (S.T + beta + taus items : ℕ) := by
      push_cast at hXge hXle ⊢
      nlinarith
    have := le_of_mul_le_mul_left this hL'
    have : (items.map am).sum ≤ S.T + beta + taus items := by exact_mod_cast this
    omega
  have hM : S.T + DELTA ≤ S.M := by
    have h := S.hM
    have : ETAD * (S.T + DELTA) ≤ ETAD * S.M := le_trans (by rw [Nat.mul_add]; omega) h
    exact Nat.le_of_mul_le_mul_left this (by unfold ETAD; omega)
  -- the reply
  obtain ⟨A, hA, hAsub⟩ := choose_avoid grp am items fun i hi => by
    rw [hgrp i hi]; exact amount_le _ _ _ _
  obtain ⟨W, hW, hWA⟩ := S.hav A (le_trans hA (le_trans htotal hM))
  have hWk : W.card = S.k := S.hu W hW
  let cardw : ℕ → ℕ := fun m => (cell E cl.mem m ∩ W).card
  have hcw : ∀ m, cardw m ≤ cardc m := fun m => card_le_card inter_subset_left
  have hcwK : ∀ m, (cardw m : ℤ) ≤ (S.k : ℤ) := fun m => by
    exact_mod_cast hWk ▸ card_le_card (inter_subset_right (s₁ := cell E cl.mem m) (s₂ := W))
  have hfull : ∀ a ∈ cl.atoms, a.1 ∈ fullSigs items → cardw a.1 = 0 := by
    intro a _ ha
    obtain ⟨i, hi, hm⟩ := List.mem_flatMap.1 ha
    cases hp : i.part with
    | some q => rw [hp] at hm; simp at hm
    | none =>
      rw [hp] at hm
      obtain ⟨B, hBg, hBc, hBA⟩ := hAsub i hi
      have hBeq : B = grp i := eq_of_subset_of_card_le hBg (by
        rw [hBc, hgrp i hi]; simp only [am, amount, hp, le_refl])
      refine card_eq_zero.2 (eq_empty_of_forall_notMem fun z hz => ?_)
      rw [mem_inter, cell, mem_filter] at hz
      have : z ∈ grp i := mem_filter.2 ⟨hz.1.1, by rw [hz.1.2]; exact hm⟩
      exact hWA z hz.2 (hBA (hBeq ▸ this))
  have hbit : (1 <<< st.nm : ℕ) = 2 ^ st.nm := by rw [Nat.shiftLeft_eq, one_mul]
  have hspec := splitAll_spec (fullSigs items) (2 ^ st.nm) (K := (S.k : ℤ)) cardc cardw hcw hcwK
    cl.atoms st.nv v hC.nodup hI.bnd hC.val hfull
  obtain ⟨v', h1, h2, h3, h4, h5, _, h7, h8⟩ := hspec
  -- the new state
  have hnm := hI.nm
  let E' := Function.update E st.nm W
  have hE'old : ∀ i < st.nm, E' i = E i := fun i hi => Function.update_of_ne (Nat.ne_of_lt hi) _ _
  have hclt := hC.lt
  have hsublt : ∀ a ∈ cl.atoms, a.1 < 2 ^ st.nm := fun a ha => by
    refine lt_of_le_of_lt ?_ hclt
    rw [← hC.sub a ha]; exact Nat.and_le_right
  have hsplit_nd := splitAll_nodup (fullSigs items) cl.atoms st.nv hC.nodup hsublt hC.nz
  have hout : Rep (splitAll (fullSigs items) (2 ^ st.nm) cl.atoms st.nv).nv v' (S.k : ℤ)
      (Ex.K.sub (Ex.sum ((splitAll (fullSigs items) (2 ^ st.nm) cl.atoms st.nv).ws.map Prod.snd)))
      (((W \ uni E cl.mem).card : ℕ) : ℤ) := by
    have hsum : (cl.atoms.map (fun a => (cardw a.1 : ℤ))).sum = ((W ∩ uni E cl.mem).card : ℤ) := by
      have hkey := card_filter_sig (uni E cl.mem |> fun _ => E) cl.mem (fun _ => True) cl.atoms hC.nodup
      have hE : ∀ l : List (ℕ × Ex), (l.map Prod.fst).Nodup →
          ((W ∩ uni E cl.mem).filter (fun z => ∃ a ∈ l, a.1 = sig E cl.mem z)).card
            = (l.map (fun a => cardw a.1)).sum := by
        intro l
        induction l with
        | nil => intro _; simp
        | cons a l ih =>
          intro hnd'
          rw [List.map_cons, List.nodup_cons] at hnd'
          have hs : (W ∩ uni E cl.mem).filter (fun z => ∃ b ∈ a :: l, b.1 = sig E cl.mem z)
              = (cell E cl.mem a.1 ∩ W) ∪
                (W ∩ uni E cl.mem).filter (fun z => ∃ b ∈ l, b.1 = sig E cl.mem z) := by
            ext z
            simp only [mem_union, mem_filter, mem_inter, cell, List.mem_cons, exists_eq_or_imp]
            constructor
            · rintro ⟨⟨hz, hu⟩, (h | h)⟩
              · exact Or.inl ⟨⟨hu, h.symm⟩, hz⟩
              · exact Or.inr ⟨⟨hz, hu⟩, h⟩
            · rintro (⟨⟨hu, h⟩, hz⟩ | ⟨h, h'⟩)
              · exact ⟨⟨hz, hu⟩, Or.inl h.symm⟩
              · exact ⟨h, Or.inr h'⟩
          have hd : Disjoint (cell E cl.mem a.1 ∩ W)
              ((W ∩ uni E cl.mem).filter (fun z => ∃ b ∈ l, b.1 = sig E cl.mem z)) := by
            rw [disjoint_left]
            intro z hz1 hz2
            rw [mem_inter, cell, mem_filter] at hz1
            obtain ⟨b, hb, hbz⟩ := (mem_filter.1 hz2).2
            exact hnd'.1 (List.mem_map.2 ⟨b, hb, by rw [hbz, hz1.1.2]⟩)
          rw [hs, card_union_of_disjoint hd, ih hnd'.2, List.map_cons, List.sum_cons]
      have hall : (W ∩ uni E cl.mem).filter (fun z => ∃ a ∈ cl.atoms, a.1 = sig E cl.mem z)
          = W ∩ uni E cl.mem :=
        filter_true_of_mem fun z hz => hC.cover z (mem_inter.1 hz).2
      rw [← hall, hE cl.atoms hC.nodup]
      exact (cast_sum_map cl.atoms (fun a => cardw a.1)).symm
    have h := (Rep.theK (n := (splitAll (fullSigs items) (2 ^ st.nm) cl.atoms st.nv).nv) (v := v')
      (K := (S.k : ℤ))).sub h8
    have e : (S.k : ℤ) - (cl.atoms.map (fun a => (cardw a.1 : ℤ))).sum
        = ((W \ uni E cl.mem).card : ℕ) := by
      rw [hsum]
      have := card_sdiff_add_card_inter W (uni E cl.mem)
      omega
    rwa [e] at h
  have hres : reqSt st ci keep cl items
      = { nm := st.nm + 1, nv := (splitAll (fullSigs items) (2 ^ st.nm) cl.atoms st.nv).nv,
          cls := if keep then st.cls ++ [⟨cl.mem ||| 2 ^ st.nm,
              (splitAll (fullSigs items) (2 ^ st.nm) cl.atoms st.nv).atoms ++
                [(2 ^ st.nm, Ex.K.sub (Ex.sum ((splitAll (fullSigs items) (2 ^ st.nm) cl.atoms st.nv).ws.map Prod.snd)))]⟩]
            else st.cls.set ci ⟨cl.mem ||| 2 ^ st.nm,
              (splitAll (fullSigs items) (2 ^ st.nm) cl.atoms st.nv).atoms ++
                [(2 ^ st.nm, Ex.K.sub (Ex.sum ((splitAll (fullSigs items) (2 ^ st.nm) cl.atoms st.nv).ws.map Prod.snd)))]⟩,
          rows := Ex.K.sub (Ex.sum ((splitAll (fullSigs items) (2 ^ st.nm) cl.atoms st.nv).ws.map Prod.snd)) ::
            items.foldl (itemRow cl.atoms (splitAll (fullSigs items) (2 ^ st.nm) cl.atoms st.nv).ws)
              ((splitAll (fullSigs items) (2 ^ st.nm) cl.atoms st.nv).rows.foldl (fun l r => r :: l) st.rows) } := by
    simp only [reqSt, hbit]
  rw [hres] at hs hnv
  have hmono : ∀ {e : Ex} {x : ℤ}, Rep st.nv v (S.k : ℤ) e x →
      Rep (splitAll (fullSigs items) (2 ^ st.nm) cl.atoms st.nv).nv v' (S.k : ℤ) e x :=
    fun h => h.mono h3 h1
  -- old cliques
  have hold : ∀ c ∈ st.cls, CliqueOK E' (st.nm + 1)
      (splitAll (fullSigs items) (2 ^ st.nm) cl.atoms st.nv).nv v' (S.k : ℤ) c := by
    intro c hc
    have h := hI.cl c hc
    refine ⟨lt_of_lt_of_le h.lt (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)), h.nodup, h.nz,
      h.sub, fun z hz => ?_, fun a ha => ?_⟩
    · rw [uni_update_old h.lt] at hz
      rw [sig_update_old h.lt]
      exact h.cover z hz
    · rw [cell_update_old h.lt]
      exact hmono (h.val a ha)
  -- the new clique
  have hnew : CliqueOK E' (st.nm + 1) (splitAll (fullSigs items) (2 ^ st.nm) cl.atoms st.nv).nv v' (S.k : ℤ)
      ⟨cl.mem ||| 2 ^ st.nm, (splitAll (fullSigs items) (2 ^ st.nm) cl.atoms st.nv).atoms ++
        [(2 ^ st.nm, Ex.K.sub (Ex.sum ((splitAll (fullSigs items) (2 ^ st.nm) cl.atoms st.nv).ws.map Prod.snd)))]⟩ := by
    have hbitlt : 2 ^ st.nm < 2 ^ (st.nm + 1) := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _)
    have hmemsub : ∀ m, m &&& cl.mem = m → m &&& (cl.mem ||| 2 ^ st.nm) = m := by
      intro m hm
      rw [Nat.and_or_distrib_left, hm]
      refine Nat.eq_of_testBit_eq fun i => ?_
      rw [Nat.testBit_or, Nat.testBit_and]
      cases m.testBit i <;> simp
    have hmemsub' : ∀ m, m &&& cl.mem = m → (m ||| 2 ^ st.nm) &&& (cl.mem ||| 2 ^ st.nm) = m ||| 2 ^ st.nm := by
      intro m hm
      refine Nat.eq_of_testBit_eq fun i => ?_
      have := congrArg (fun t => t.testBit i) hm
      simp only [Nat.testBit_and] at this
      rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_or]
      revert this
      cases m.testBit i <;> cases cl.mem.testBit i <;> cases (2 ^ st.nm).testBit i <;> simp
    refine ⟨Nat.or_lt_two_pow (lt_trans hclt hbitlt) hbitlt, ?_, ?_, ?_, ?_, ?_⟩
    · rw [List.map_append, List.nodup_append]
      refine ⟨hsplit_nd.1, by simp, fun a ha b hb => ?_⟩
      rw [List.map_cons, List.map_nil, List.mem_singleton] at hb
      subst hb
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
      obtain ⟨q, hq, h | h⟩ := hsplit_nd.2 p hp
      · rw [h]; exact (hsublt q hq).ne
      · rw [h]
        intro hc
        have : q.1 ||| 2 ^ st.nm = 0 ||| 2 ^ st.nm := by rw [hc, Nat.zero_or]
        exact hC.nz q hq (or_two_pow_inj (hsublt q hq) (Nat.two_pow_pos _) this)
    · intro a ha
      rcases List.mem_append.1 ha with ha | ha
      · obtain ⟨q, hq, h | h⟩ := hsplit_nd.2 a ha
        · rw [h]; exact hC.nz q hq
        · rw [h]
          intro hc
          rw [Nat.or_eq_zero_iff] at hc
          exact hC.nz q hq hc.1
      · rw [List.mem_singleton] at ha; subst ha
        exact (Nat.two_pow_pos _).ne'
    · intro a ha
      show a.1 &&& (cl.mem ||| 2 ^ st.nm) = a.1
      rcases List.mem_append.1 ha with ha | ha
      · obtain ⟨q, hq, h | h⟩ := hsplit_nd.2 a ha
        · rw [h]; exact hmemsub _ (hC.sub q hq)
        · rw [h]; exact hmemsub' _ (hC.sub q hq)
      · rw [List.mem_singleton] at ha; subst ha
        have := hmemsub' 0 (Nat.zero_and _)
        rwa [Nat.zero_or] at this
    · intro z hz
      dsimp only at hz ⊢
      rw [uni_update_new hclt, mem_union] at hz
      rw [sig_update_new hclt]
      by_cases hzu : z ∈ uni E cl.mem
      · obtain ⟨a, ha, haz⟩ := hC.cover z hzu
        have hcov := splitAll_covers (fullSigs items) (2 ^ st.nm) cl.atoms st.nv a ha
        by_cases hzW : z ∈ W
        · have hnf : a.1 ∉ fullSigs items := by
            intro hf
            have h0 := hfull a ha hf
            have : z ∈ cell E cl.mem a.1 ∩ W :=
              mem_inter.2 ⟨mem_filter.2 ⟨hzu, haz.symm⟩, hzW⟩
            rw [card_eq_zero.1 h0] at this
            simp at this
          obtain ⟨p, hp, h⟩ := hcov.2 hnf
          exact ⟨p, List.mem_append_left _ hp, by rw [if_pos hzW, h, haz]⟩
        · obtain ⟨p, hp, h⟩ := hcov.1
          exact ⟨p, List.mem_append_left _ hp, by rw [if_neg hzW, Nat.or_zero, h, haz]⟩
      · have hzW : z ∈ W := hz.resolve_left hzu
        refine ⟨_, List.mem_append_right _ List.mem_cons_self, ?_⟩
        rw [if_pos hzW, sig_eq_zero hzu, Nat.zero_or]
    · intro a ha
      dsimp only
      rcases List.mem_append.1 ha with ha | ha
      · obtain ⟨q, hq, h | ⟨h, hnf, hrep⟩⟩ := h4 a ha
        · rw [h.1, cell_new_out hclt W (hsublt q hq) (hC.nz q hq)]
          have hsd := card_sdiff_add_card_inter (cell E cl.mem q.1) W
          have e : (((cell E cl.mem q.1 \ W).card : ℕ) : ℤ) = (cardc q.1 : ℤ) - cardw q.1 := by
            simp only [cardc, cardw]; omega
          rw [e]; exact h.2
        · rw [h, cell_new_in hclt W (hsublt q hq) (hC.nz q hq)]
          exact hrep
      · rw [List.mem_singleton] at ha; subst ha
        rw [cell_new_only hclt]
        exact hout
  refine hs E' v' ⟨?_, h2, ?_, ?_, ?_, ⟨le_trans hI.nv.1 h3, hnv⟩, Nat.le_succ_of_le hnm, ?_, ?_, ?_⟩
  · intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
    · rw [hE'old i h]; exact hI.mem i h
    · subst h
      show Function.update E st.nm W st.nm ∈ S.H
      rw [Function.update_self]; exact hW
  · rw [h1 0 (by have := hI.nv.1; omega)]; exact hI.vT
  · rw [h1 2 (by have := hI.nv.1; omega)]; exact hI.vx
  · rw [h1 3 (by have := hI.nv.1; omega)]; exact hI.vy
  · rw [hE'old 0 (by omega), hE'old 1 (by omega)]; exact hI.bc
  · intro c hc
    cases keep
    · rcases List.mem_or_eq_of_mem_set hc with h | h
      · exact hold c h
      · exact h ▸ hnew
    · rcases List.mem_append.1 hc with h | h
      · exact hold c h
      · rw [List.mem_singleton] at h; exact h ▸ hnew
  · intro e he
    rcases List.mem_cons.1 he with rfl | he
    · exact Holds.of hout (Int.natCast_nonneg _)
    rcases mem_itemRows _ _ items _ e he with he | ⟨i, hi, num, d, tau, hp, rfl⟩
    · rw [foldl_cons_eq, List.mem_append, List.mem_reverse] at he
      rcases he with he | he
      · exact h5 e he
      · exact (hI.rows e he).mono h3 h1
    · obtain ⟨hd, _, hrep, hb1, hb2⟩ := hitem i hi num d tau hp
      have hgw : Rep (splitAll (fullSigs items) (2 ^ st.nm) cl.atoms st.nv).nv v' (S.k : ℤ)
          (gsize (splitAll (fullSigs items) (2 ^ st.nm) cl.atoms st.nv).ws i.sigs)
          (((i.sigs.map cardw).sum : ℕ) : ℤ) := by
        have hcast : (((i.sigs.map cardw).sum : ℕ) : ℤ) = (i.sigs.map (fun m => (cardw m : ℤ))).sum := by
          induction i.sigs with
          | nil => simp
          | cons a s ih => simp [ih]
        rw [hcast, gsize]
        refine Rep.sum_list _ _ _ fun m hm => ?_
        have hh := hsig_has i hi m hm
        rw [hasA, List.any_eq_true] at hh
        obtain ⟨a, ha, ham⟩ := hh
        rw [beq_iff_eq] at ham
        exact ham ▸ h7 a ha
      refine Holds.of ((((hmono (hgrep i hi)).sub hgw).smul d).sub (hmono hrep)
        |>.add (Rep.const _)) ?_
      -- the reply meets the group in at most `gc i - am i` points
      have hgw_le : (i.sigs.map cardw).sum + am i ≤ gc i := by
        obtain ⟨B, hBg, hBc, hBA⟩ := hAsub i hi
        have hsum : ((grp i) ∩ W).card = (i.sigs.map cardw).sum := by
          have : ∀ l : List ℕ, l.Nodup →
              ((uni E cl.mem).filter (fun z => sig E cl.mem z ∈ l) ∩ W).card = (l.map cardw).sum := by
            intro l
            induction l with
            | nil => intro _; simp
            | cons m l ih =>
              intro hnd'
              rw [List.nodup_cons] at hnd'
              have hs' : (uni E cl.mem).filter (fun z => sig E cl.mem z ∈ m :: l) ∩ W
                  = (cell E cl.mem m ∩ W) ∪ ((uni E cl.mem).filter (fun z => sig E cl.mem z ∈ l) ∩ W) := by
                rw [← union_inter_distrib_right]
                congr 1
                ext z
                simp only [cell, mem_union, mem_filter, List.mem_cons, ← and_or_left]
              have hdj : Disjoint (cell E cl.mem m ∩ W)
                  ((uni E cl.mem).filter (fun z => sig E cl.mem z ∈ l) ∩ W) := by
                rw [disjoint_left]
                intro z z1 z2
                rw [mem_inter, cell, mem_filter] at z1
                rw [mem_inter, mem_filter] at z2
                exact hnd'.1 (z1.1.2 ▸ z2.1.2)
              rw [hs', card_union_of_disjoint hdj, ih hnd'.2, List.map_cons, List.sum_cons]
          exact this i.sigs (hsig_nd i hi)
        have hdis : Disjoint (grp i ∩ W) B := by
          rw [disjoint_left]
          intro z z1 z2
          exact hWA z (mem_inter.1 z1).2 (hBA z2)
        have := card_le_card (union_subset (inter_subset_left (s₁ := grp i) (s₂ := W)) hBg)
        rw [card_union_of_disjoint hdis, hsum, hBc, hgrp i hi] at this
        exact this
      have ha : am i = min (gc i) (num.val v S.k / (d : ℤ)).toNat := by simp only [am, amount, hp]
      have hb3 := (amount_bounds hd hb1 hb2).2
      rw [← ha] at hb3
      have hmul : (d : ℤ) * (am i : ℤ) ≤ (d : ℤ) * ((gc i : ℤ) - (i.sigs.map cardw).sum) := by
        refine mul_le_mul_of_nonneg_left ?_ (Int.natCast_nonneg _)
        omega
      linarith

end Cand
