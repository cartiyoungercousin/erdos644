import Cand.Rep

/-!
# The faster steps of the checker agree with the plain ones

`forceN` and friends are plain application; the linear `covOK` implies the conditions that the cover rule
needs; a cover row computed from atoms grouped by type is the cover row.
-/

namespace Cand

/-! ## forcing -/

theorem forceN_eq (n : ℕ) (k : ℕ → Bool) : forceN n k = k n := by cases n <;> rfl

theorem forceI_eq (i : ℤ) (k : ℤ → Bool) : forceI i k = k i := by
  cases i <;> simp only [forceI, forceN_eq]

theorem forceEx_eq (e : Ex) (k : Ex → Bool) : forceEx e k = k e := by
  simp only [forceEx, forceN_eq, forceI_eq]

theorem forceL_eq : ∀ (l : List Ex) (k : List Ex → Bool), forceL l k = k l
  | [], _ => rfl
  | e :: l, k => by simp only [forceL, forceEx_eq, forceL_eq l]

theorem forceA_eq : ∀ (l : List (ℕ × Ex)) (k : List (ℕ × Ex) → Bool), forceA l k = k l
  | [], _ => rfl
  | a :: l, k => by simp only [forceA, forceN_eq, forceEx_eq, forceA_eq l]

theorem forceC_eq : ∀ (l : List Clq) (k : List Clq → Bool), forceC l k = k l
  | [], _ => rfl
  | c :: l, k => by simp only [forceC, forceA_eq, forceC_eq l]

theorem pushF_eq : ∀ (rs acc : List Ex) (k : List Ex → Bool),
    pushF rs acc k = k (rs.foldl (fun l r => r :: l) acc)
  | [], _, _ => rfl
  | r :: rs, acc, k => by simp only [pushF, forceEx_eq, pushF_eq rs, List.foldl_cons]

theorem withRows_eq (st : St) (rs : List Ex) (k : St → Bool) : withRows st rs k = k (st.add rs) := by
  simp only [withRows, pushF_eq, St.add]

theorem foldl_cons_reverse (rs : List Ex) : ∀ l : List Ex, rs.foldl (fun l r => r :: l) l = rs.reverse ++ l := by
  induction rs with
  | nil => simp
  | cons a rs ih => intro l; simp [ih]

theorem itemRow_append (atoms ws : List (ℕ × Ex)) (items : List Item) :
    ∀ l : List Ex, items.foldl (itemRow atoms ws) l = items.foldl (itemRow atoms ws) [] ++ l := by
  have h1 : ∀ (l : List Ex) (i : Item), itemRow atoms ws l i = itemRow atoms ws [] i ++ l := by
    intro l i
    unfold itemRow
    split <;> simp
  induction items with
  | nil => simp
  | cons i items ih =>
    intro l
    rw [List.foldl_cons, List.foldl_cons, ih, ih (itemRow atoms ws [] i), h1 l i, List.append_assoc]

theorem withReq_eq (st : St) (ci : ℕ) (keep : Bool) (c : Clq) (items : List Item) (k : St → Bool) :
    withReq st ci keep c items k = k (reqSt st ci keep c items) := by
  simp only [withReq, forceN_eq, forceA_eq, forceEx_eq, pushF_eq]
  unfold reqSt
  congr 1
  simp only [foldl_cons_reverse, List.reverse_reverse]
  rw [← itemRow_append]

theorem checkSt_eq (pats : List Pat) (c : Cert) (st : St) : checkSt pats c st = check pats c st := by
  simp only [checkSt, forceL_eq, forceC_eq]

/-! ## covers -/

theorem testBit_present (ms : List ℕ) (t : ℕ) : ∀ atoms : List (ℕ × Ex),
    (present ms atoms).testBit t = true ↔ ∃ a ∈ atoms, typeOf a.1 ms = t := by
  intro atoms
  induction atoms with
  | nil => simp [present]
  | cons a l ih =>
    have h : present ms (a :: l) = present ms l ||| (1 <<< typeOf a.1 ms) := rfl
    rw [h, Nat.testBit_or, Bool.or_eq_true, ih, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
    simp only [decide_eq_true_eq, List.exists_mem_cons_iff, or_comm]

theorem typeOf_lt_two_pow (sg : ℕ) : ∀ ms : List ℕ, typeOf sg ms < 2 ^ ms.length
  | [] => by simp [typeOf]
  | m :: ms => by
    have := typeOf_lt_two_pow sg ms
    rw [typeOf, List.length_cons, pow_succ]
    split <;> omega

theorem covOK_spec {c : Clq} {P : Pat} {ms : List ℕ} (h : covOK c P ms = true) :
    ms.length = P.s ∧ nodupB ms = true ∧ (∀ m ∈ ms, c.mem.testBit m = true) ∧
    (∀ a ∈ c.atoms, typeOf a.1 ms ≠ (1 <<< P.s) - 1) ∧
    (∀ a ∈ c.atoms, ∀ b ∈ c.atoms, typeOf a.1 ms ||| typeOf b.1 ms = (1 <<< P.s) - 1 →
      P.opts.getD (typeOf a.1 ms) [] ≠ [] ∧ P.opts.getD (typeOf b.1 ms) [] ≠ []) := by
  simp only [covOK, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨hlen, hnd⟩, hmem⟩, hfull, hpairs⟩ := h
  rw [List.all_eq_true] at hmem hpairs
  have hpow : (1 <<< P.s : ℕ) = 2 ^ P.s := by rw [Nat.shiftLeft_eq, one_mul]
  have hlt : ∀ a : ℕ × Ex, typeOf a.1 ms ∈ List.range (1 <<< P.s) := fun a =>
    List.mem_range.2 (hpow ▸ hlen ▸ typeOf_lt_two_pow _ _)
  have hpr : ∀ a ∈ c.atoms, (present ms c.atoms).testBit (typeOf a.1 ms) = true := fun a ha =>
    (testBit_present _ _ _).2 ⟨a, ha, rfl⟩
  -- two present types that cover everything both have options
  have key : ∀ a ∈ c.atoms, ∀ b ∈ c.atoms, typeOf a.1 ms ||| typeOf b.1 ms = (1 <<< P.s) - 1 →
      P.opts.getD (typeOf a.1 ms) [] ≠ [] := by
    intro a ha b hb hab hemp
    have h1 := hpairs _ (hlt a)
    rw [hpr a ha, hemp] at h1
    simp only [Bool.not_true, List.isEmpty_nil, Bool.or_self, Bool.false_or, List.all_eq_true] at h1
    have h2 := h1 _ (hlt b)
    rw [hpr b hb, hab] at h2
    simp at h2
  refine ⟨hlen, hnd, hmem, fun a ha he => ?_, fun a ha b hb hab => ⟨key a ha b hb hab, ?_⟩⟩
  · have h1 := hpr a ha
    rw [he] at h1
    rw [h1] at hfull
    exact Bool.false_ne_true hfull
  · exact key b hb a ha (by rw [Nat.or_comm]; exact hab)

/-! ## grouping the atoms by type -/

theorem Ex.add_comm' (a b : Ex) : a.add b = b.add a := by
  simp only [Ex.add, Nat.add_comm, Int.add_comm]

theorem Ex.add_assoc' (a b c : Ex) : (a.add b).add c = a.add (b.add c) := by
  simp only [Ex.add, Nat.add_assoc, Int.add_assoc]

theorem Ex.zero_add' (a : Ex) : Ex.zero.add a = a := by
  simp only [Ex.add, Ex.zero, Nat.zero_add, Int.zero_add]

theorem Ex.smul_add' (m : ℕ) (a b : Ex) : Ex.smul m (a.add b) = (Ex.smul m a).add (Ex.smul m b) := by
  simp only [Ex.add, Ex.smul, Nat.mul_add, Int.mul_add]

theorem Ex.sum_cons' (a : Ex) (l : List Ex) : Ex.sum (a :: l) = a.add (Ex.sum l) := rfl

theorem sum_insT (f : ℕ → ℕ) (t : ℕ) (e : Ex) : ∀ gs : List (ℕ × Ex),
    Ex.sum ((insT t e gs).map (fun g => Ex.smul (f g.1) g.2))
      = (Ex.smul (f t) e).add (Ex.sum (gs.map (fun g => Ex.smul (f g.1) g.2)))
  | [] => rfl
  | g :: l => by
    rw [insT]
    cases h : Nat.beq g.1 t with
    | true =>
      have h' : g.1 = t := Nat.eq_of_beq_eq_true h
      simp only [cond_true, List.map_cons, Ex.sum_cons', h', Ex.smul_add']
      rw [Ex.add_comm' (Ex.smul (f t) g.2), Ex.add_assoc']
    | false =>
      simp only [cond_false, List.map_cons, Ex.sum_cons', sum_insT f t e l]
      rw [← Ex.add_assoc', Ex.add_comm' (Ex.smul (f g.1) g.2), Ex.add_assoc']

theorem sum_groupT (f : ℕ → ℕ) (ms : List ℕ) : ∀ atoms : List (ℕ × Ex),
    Ex.sum ((groupT ms atoms).map (fun g => Ex.smul (f g.1) g.2))
      = Ex.sum (atoms.map (fun a => Ex.smul (f (typeOf a.1 ms)) a.2))
  | [] => rfl
  | a :: l => by
    have h : groupT ms (a :: l) = insT (typeOf a.1 ms) a.2 (groupT ms l) := rfl
    rw [h, sum_insT, sum_groupT f ms l]
    rfl

theorem covRowG_eq (P : Pat) (ms : List ℕ) (atoms : List (ℕ × Ex)) (v : List ℕ) :
    covRowG P (groupT ms atoms) v = covRow P ms atoms v := by
  unfold covRowG covRow
  rw [sum_groupT (fun t => ETAD * mval P.nb v (P.opts.getD t [])) ms atoms]

theorem map_covRowG (P : Pat) (ms : List ℕ) (atoms : List (ℕ × Ex)) (l : List (List ℕ)) :
    l.map (covRowG P (groupT ms atoms)) = l.map (covRow P ms atoms) :=
  List.map_congr_left fun v _ => covRowG_eq P ms atoms v

end Cand
