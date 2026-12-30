import Cand.Rep
import Nine.Defs
import Mathlib.Data.List.Nodup

/-!
# Meaning of the states of the checker, and soundness of every rule except the cover test

A state talks about members `E 0, E 1, …` of the family. A clique is a set of members (a bit mask)
together with the sizes of the atoms of their Venn diagram.
-/

namespace Cand

open Finset

variable {α : Type*} [DecidableEq α]

/-! ## signatures -/

def sigUpTo (E : ℕ → Finset α) (cm : ℕ) (z : α) : ℕ → ℕ
  | 0 => 0
  | n + 1 => sigUpTo E cm z n ||| (if cm.testBit n = true ∧ z ∈ E n then 2 ^ n else 0)

/-- which members of the clique `cm` contain `z` -/
def sig (E : ℕ → Finset α) (cm : ℕ) (z : α) : ℕ := sigUpTo E cm z cm

theorem testBit_sigUpTo (E : ℕ → Finset α) (cm : ℕ) (z : α) (i : ℕ) : ∀ n,
    ((sigUpTo E cm z n).testBit i = true ↔ i < n ∧ cm.testBit i = true ∧ z ∈ E i)
  | 0 => by simp [sigUpTo]
  | n + 1 => by
    rw [sigUpTo, Nat.testBit_or, Bool.or_eq_true, testBit_sigUpTo E cm z i n]
    by_cases h : cm.testBit n = true ∧ z ∈ E n
    · rw [if_pos h, Nat.testBit_two_pow, decide_eq_true_eq]
      constructor
      · rintro (⟨h1, h2⟩ | rfl)
        · exact ⟨by omega, h2⟩
        · exact ⟨by omega, h⟩
      · rintro ⟨h1, h2⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h3 | h3
        · exact Or.inl ⟨h3, h2⟩
        · exact Or.inr h3.symm
    · rw [if_neg h]
      simp only [Nat.zero_testBit, Bool.false_eq_true, or_false]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
      · rintro ⟨h1, h2⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h3 | h3
        · exact ⟨h3, h2⟩
        · exact absurd (h3 ▸ h2) h

theorem lt_of_testBit {cm i : ℕ} (h : cm.testBit i = true) : i < cm :=
  lt_of_lt_of_le Nat.lt_two_pow_self (Nat.ge_two_pow_of_testBit h)

theorem testBit_sig (E : ℕ → Finset α) (cm : ℕ) (z : α) (i : ℕ) :
    (sig E cm z).testBit i = true ↔ cm.testBit i = true ∧ z ∈ E i := by
  rw [sig, testBit_sigUpTo]
  exact ⟨fun h => h.2, fun h => ⟨lt_of_testBit h.1, h⟩⟩

/-- the union of the members of the clique -/
def uni (E : ℕ → Finset α) (cm : ℕ) : Finset α :=
  (range cm).biUnion (fun i => if cm.testBit i = true then E i else ∅)

theorem mem_uni {E : ℕ → Finset α} {cm : ℕ} {z : α} :
    z ∈ uni E cm ↔ ∃ i, cm.testBit i = true ∧ z ∈ E i := by
  unfold uni
  rw [mem_biUnion]
  constructor
  · rintro ⟨i, _, h⟩
    split at h
    · rename_i hb; exact ⟨i, hb, h⟩
    · simp at h
  · rintro ⟨i, hb, h⟩
    exact ⟨i, mem_range.2 (lt_of_testBit hb), by rwa [if_pos hb]⟩

theorem sig_eq_zero {E : ℕ → Finset α} {cm : ℕ} {z : α} (h : z ∉ uni E cm) : sig E cm z = 0 := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.zero_testBit]
  by_contra hc
  rw [Bool.not_eq_false, testBit_sig] at hc
  exact h (mem_uni.2 ⟨i, hc⟩)

theorem sig_and (E : ℕ → Finset α) (cm : ℕ) (z : α) : sig E cm z &&& cm = sig E cm z := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_and]
  cases h : (sig E cm z).testBit i
  · simp
  · rw [((testBit_sig E cm z i).1 h).1]; rfl

theorem sig_le (E : ℕ → Finset α) (cm : ℕ) (z : α) : sig E cm z ≤ cm := by
  rw [← sig_and]; exact Nat.and_le_right

/-- the atom of signature `m` -/
def cell (E : ℕ → Finset α) (cm m : ℕ) : Finset α := (uni E cm).filter (fun z => sig E cm z = m)

structure CliqueOK (E : ℕ → Finset α) (nm n : ℕ) (v : ℕ → ℤ) (K : ℤ) (c : Clq) : Prop where
  lt : c.mem < 2 ^ nm
  nodup : (c.atoms.map Prod.fst).Nodup
  nz : ∀ a ∈ c.atoms, a.1 ≠ 0
  sub : ∀ a ∈ c.atoms, a.1 &&& c.mem = a.1
  cover : ∀ z ∈ uni E c.mem, ∃ a ∈ c.atoms, a.1 = sig E c.mem z
  val : ∀ a ∈ c.atoms, Rep n v K a.2 ((cell E c.mem a.1).card : ℤ)

/-! ## counting -/

theorem card_filter_sig (E : ℕ → Finset α) (cm : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    ∀ l : List (ℕ × Ex), (l.map Prod.fst).Nodup →
      ((uni E cm).filter (fun z => (∃ a ∈ l, a.1 = sig E cm z) ∧ p (sig E cm z))).card
        = ((l.filter (fun a => decide (p a.1))).map (fun a => (cell E cm a.1).card)).sum
  | [], _ => by simp
  | a :: l, h => by
    rw [List.map_cons, List.nodup_cons] at h
    have ih := card_filter_sig E cm p l h.2
    have hsplit : (uni E cm).filter (fun z => (∃ b ∈ a :: l, b.1 = sig E cm z) ∧ p (sig E cm z))
        = (if p a.1 then cell E cm a.1 else ∅)
          ∪ (uni E cm).filter (fun z => (∃ b ∈ l, b.1 = sig E cm z) ∧ p (sig E cm z)) := by
      ext z
      simp only [mem_union, mem_filter, List.mem_cons, exists_eq_or_imp]
      constructor
      · rintro ⟨hz, (h1 | h1), hp⟩
        · left
          rw [if_pos (h1 ▸ hp), cell, mem_filter]
          exact ⟨hz, h1.symm⟩
        · exact Or.inr ⟨hz, h1, hp⟩
      · rintro (h1 | ⟨hz, h1, hp⟩)
        · split at h1
          · rename_i hpa
            rw [cell, mem_filter] at h1
            exact ⟨h1.1, Or.inl h1.2.symm, h1.2 ▸ hpa⟩
          · simp at h1
        · exact ⟨hz, Or.inr h1, hp⟩
    have hdis : Disjoint (if p a.1 then cell E cm a.1 else ∅)
        ((uni E cm).filter (fun z => (∃ b ∈ l, b.1 = sig E cm z) ∧ p (sig E cm z))) := by
      rw [disjoint_left]
      intro z h1 h2
      split at h1
      · rw [cell, mem_filter] at h1
        obtain ⟨b, hb, hbz⟩ := (mem_filter.1 h2).2.1
        exact h.1 (List.mem_map.2 ⟨b, hb, by rw [hbz, h1.2]⟩)
      · simp at h1
    rw [hsplit, card_union_of_disjoint hdis, ih, List.filter_cons]
    by_cases hp : p a.1
    · rw [if_pos hp, if_pos (by simpa using hp), List.map_cons, List.sum_cons]
    · rw [if_neg hp, if_neg (by simpa using hp), card_empty, Nat.zero_add]

theorem cast_sum_map (l : List (ℕ × Ex)) (f : ℕ × Ex → ℕ) :
    (((l.map f).sum : ℕ) : ℤ) = (l.map (fun a => (f a : ℤ))).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

variable {E : ℕ → Finset α} {nm n : ℕ} {v : ℕ → ℤ} {K : ℤ} {c : Clq}

/-- the sum of the atoms whose signature satisfies `p` -/
theorem rep_filter (h : CliqueOK E nm n v K c) (q : ℕ × Ex → Bool) (p : ℕ → Prop) [DecidablePred p]
    (hq : ∀ a, q a = true ↔ p a.1) :
    Rep n v K (Ex.sum ((c.atoms.filter q).map Prod.snd))
      (((uni E c.mem).filter (fun z => p (sig E c.mem z))).card : ℤ) := by
  have hf : (uni E c.mem).filter (fun z => p (sig E c.mem z))
      = (uni E c.mem).filter (fun z => (∃ a ∈ c.atoms, a.1 = sig E c.mem z) ∧ p (sig E c.mem z)) := by
    refine filter_congr fun z hz => ?_
    exact ⟨fun hp => ⟨h.cover z hz, hp⟩, fun hp => hp.2⟩
  have hq' : (fun a : ℕ × Ex => decide (p a.1)) = q := by
    funext a
    rw [Bool.eq_iff_iff, decide_eq_true_eq, hq]
  rw [hf, card_filter_sig E c.mem p c.atoms h.nodup, cast_sum_map, hq']
  exact Rep.sum_list _ _ _ fun a ha => h.val a (List.mem_of_mem_filter ha)

theorem getA_rep {l : List (ℕ × Ex)} {f : ℕ → ℤ} (h : ∀ a ∈ l, Rep n v K a.2 (f a.1)) {m : ℕ}
    (hm : hasA l m = true) : Rep n v K (getA l m) (f m) := by
  unfold getA
  split
  · rename_i a ha
    have h1 := h a (List.mem_of_find?_eq_some ha)
    have h2 := List.find?_some ha
    rw [beq_iff_eq] at h2
    rwa [h2] at h1
  · rename_i ha
    rw [List.find?_eq_none] at ha
    rw [hasA, List.any_eq_true] at hm
    obtain ⟨a, h1, h2⟩ := hm
    exact absurd h2 (ha a h1)

theorem nodupB_iff : ∀ l : List ℕ, nodupB l = true ↔ l.Nodup
  | [] => by simp [nodupB]
  | a :: l => by simp [nodupB, nodupB_iff l, List.nodup_cons]

/-- size of a group of atoms -/
theorem card_group (E : ℕ → Finset α) (cm : ℕ) : ∀ sigs : List ℕ, sigs.Nodup →
    ((uni E cm).filter (fun z => sig E cm z ∈ sigs)).card = (sigs.map (fun m => (cell E cm m).card)).sum
  | [], _ => by simp
  | m :: l, h => by
    rw [List.nodup_cons] at h
    have hs : (uni E cm).filter (fun z => sig E cm z ∈ m :: l)
        = cell E cm m ∪ (uni E cm).filter (fun z => sig E cm z ∈ l) := by
      ext z
      simp only [cell, mem_union, mem_filter, List.mem_cons, ← and_or_left]
    have hd : Disjoint (cell E cm m) ((uni E cm).filter (fun z => sig E cm z ∈ l)) := by
      rw [disjoint_left]
      intro z h1 h2
      rw [cell, mem_filter] at h1
      exact h.1 (h1.2 ▸ (mem_filter.1 h2).2)
    rw [hs, card_union_of_disjoint hd, card_group E cm l h.2, List.map_cons, List.sum_cons]

theorem gsize_rep {l : List (ℕ × Ex)} {f : ℕ → ℕ} (h : ∀ a ∈ l, Rep n v K a.2 (f a.1)) {sigs : List ℕ}
    (hs : ∀ m ∈ sigs, hasA l m = true) :
    Rep n v K (gsize l sigs) ((sigs.map f).sum : ℕ) := by
  have : (((sigs.map f).sum : ℕ) : ℤ) = (sigs.map (fun m => (f m : ℤ))).sum := by
    clear hs h
    induction sigs with
    | nil => simp
    | cons a s ih => simp [ih]
  rw [this, gsize]
  exact Rep.sum_list _ _ _ fun m hm => getA_rep (f := fun m => (f m : ℤ)) h (hs m hm)

/-! ## the family, and what is known about it -/

/-- three numbers, one of which is at least `(4T - 2k) / 3` -/
def Big (T k a b c : ℕ) : Prop :=
  4 * (T : ℤ) - 2 * k ≤ 3 * a ∨ 4 * (T : ℤ) - 2 * k ≤ 3 * b ∨ 4 * (T : ℤ) - 2 * k ≤ 3 * c

structure Sys (α : Type*) [DecidableEq α] where
  H : Set (Finset α)
  k : ℕ
  M : ℕ
  T : ℕ
  x : ℕ
  y : ℕ
  hu : Nine.IsUniform H k
  hp : Nine.HasProp H 7 2
  hav : ∀ S : Finset α, S.card ≤ M → ∃ E ∈ H, ∀ z ∈ E, z ∉ S
  hk : KMIN ≤ k
  hM : ETAD * T + k + ETAD * DELTA ≤ ETAD * M
  gap : ∀ P ∈ H, ∀ Q ∈ H, (P ∩ Q).card + 2 * T ≤ 2 * k ∨ y ≤ (P ∩ Q).card
  /-- the upper gap (L. Lopez Sanz / OpenAI Codex, `erdos-644-adaptive`) -/
  up : ∀ P ∈ H, ∀ Q ∈ H, (P ∩ Q).card + T + 2 * y ≤ 2 * k ∨ 4 * (T : ℤ) - 2 * k ≤ 3 * (P ∩ Q).card
  tri1 : ∀ P ∈ H, ∀ Q ∈ H, ∀ R ∈ H, (∀ z ∈ P, z ∈ Q → z ∉ R) →
    Big T k (P ∩ Q).card (P ∩ R).card (Q ∩ R).card ∨
    (y ≤ (P ∩ Q).card ∧ y ≤ (P ∩ R).card) ∨ (y ≤ (P ∩ Q).card ∧ y ≤ (Q ∩ R).card) ∨
    (y ≤ (P ∩ R).card ∧ y ≤ (Q ∩ R).card)
  tri2 : ∀ P ∈ H, ∀ Q ∈ H, ∀ R ∈ H, (∀ z ∈ P, z ∈ Q → z ∉ R) → (P ∩ Q).card = y →
    Big T k (P ∩ Q).card (P ∩ R).card (Q ∩ R).card ∨ x ≤ (P ∩ R).card ∨ x ≤ (Q ∩ R).card ∨
    (y ≤ (P ∩ R).card ∧ y ≤ (Q ∩ R).card)

structure Inv (S : Sys α) (st : St) (E : ℕ → Finset α) (v : ℕ → ℤ) : Prop where
  mem : ∀ i < st.nm, E i ∈ S.H
  bnd : ∀ j, 0 ≤ v j ∧ v j ≤ (S.k : ℤ)
  vT : v 0 = S.T
  vx : v 2 = S.x
  vy : v 3 = S.y
  nv : 5 ≤ st.nv ∧ st.nv ≤ NVMAX
  nm : 2 ≤ st.nm
  bc : (E 0 ∩ E 1).card = S.y
  cl : ∀ c ∈ st.cls, CliqueOK E st.nm st.nv v (S.k : ℤ) c
  rows : ∀ e ∈ st.rows, Holds st.nv v (S.k : ℤ) e

def Sound (S : Sys α) (st : St) : Prop := ∀ E v, Inv S st E v → False

variable {S : Sys α} {st : St}

theorem foldl_cons_eq (rs : List Ex) : ∀ l : List Ex, rs.foldl (fun l r => r :: l) l = rs.reverse ++ l := by
  induction rs with
  | nil => simp
  | cons a rs ih => intro l; simp [ih]

theorem mem_add_rows {st : St} {rs : List Ex} {e : Ex} (h : e ∈ (st.add rs).rows) :
    e ∈ rs ∨ e ∈ st.rows := by
  simp only [St.add, foldl_cons_eq, List.mem_append, List.mem_reverse] at h
  exact h

theorem Inv.add {E : ℕ → Finset α} {v : ℕ → ℤ} (h : Inv S st E v) {rs : List Ex}
    (hr : ∀ e ∈ rs, Holds st.nv v (S.k : ℤ) e) : Inv S (st.add rs) E v :=
  { h with rows := fun e he => (mem_add_rows he).elim (hr e) (h.rows e) }

theorem Inv.kmin {E : ℕ → Finset α} {v : ℕ → ℤ} (_ : Inv S st E v) : (KMIN : ℤ) ≤ (S.k : ℤ) := by
  exact_mod_cast S.hk

theorem Inv.lift {E : ℕ → Finset α} {v : ℕ → ℤ} (h : Inv S st E v) {e : Ex}
    (he : Holds st.nv v (S.k : ℤ) e) : Holds NVMAX v (S.k : ℤ) e :=
  he.mono h.nv.2 fun _ _ => rfl

/-- a linear certificate on the rows of the state is a contradiction -/
theorem Inv.refute {E : ℕ → Finset α} {v : ℕ → ℤ} (h : Inv S st E v) {rows : List Ex} {es bs : ℕ}
    (hc : refutes rows es bs = true) (hr : ∀ e ∈ rows, Holds st.nv v (S.k : ℤ) e) : False :=
  refutes_false hc h.bnd h.kmin fun e he => h.lift (hr e he)

/-! ## linear forms from the data -/

def Lin.val (v : ℕ → ℤ) (K : ℤ) (l : Lin) : ℤ := (l.ts.map (fun t => t.2 * v t.1)).sum + l.kc * K + l.c

theorem Lin.rep {l : Lin} (h : l.ok n = true) : Rep n v K l.ex (l.val v K) := by
  have hsum : Rep n v K (Ex.sum (l.ts.map termEx)) (l.ts.map (fun t => t.2 * v t.1)).sum := by
    refine Rep.sum_list _ _ _ fun t ht => ?_
    rw [Lin.ok, List.all_eq_true] at h
    have h1 := h t ht
    rw [Nat.blt_eq] at h1
    unfold termEx
    split
    · rename_i m hm
      rw [hm]
      exact (Rep.var h1).smul m
    · rename_i m hm
      rw [hm]
      have := ((Rep.var (v := v) (K := K) h1).smul (m + 1)).neg
      have e : (Int.negSucc m) * v t.1 = -((((m + 1 : ℕ)) : ℤ) * v t.1) := by
        rw [Int.negSucc_eq]; push_cast; ring
      rw [e]
      exact this
  have hrest : Rep n v K ⟨0, 0, l.kc, l.c, 0⟩ (l.kc * K + l.c) := by
    refine ⟨⟨fun _ => 0, fun _ => 0, fun _ => le_rfl, fun _ => le_rfl, ?_, ?_, ?_⟩⟩ <;> simp
  have := hsum.add hrest
  rwa [← add_assoc] at this

/-! ## case splits -/

theorem split_sound {l : Lin} (hok : l.ok st.nv = true) (h1 : Sound S (st.add [l.ex]))
    (h2 : Sound S (st.add [l.ex.neg.sub (Ex.const 1)])) : Sound S st := by
  intro E v hI
  have hr := Lin.rep (v := v) (K := (S.k : ℤ)) hok
  rcases le_or_gt 0 (l.val v S.k) with h | h
  · refine h1 E v (hI.add fun e he => ?_)
    rw [List.mem_singleton] at he; subst he
    exact Holds.of hr h
  · refine h2 E v (hI.add fun e he => ?_)
    rw [List.mem_singleton] at he; subst he
    exact Holds.of (hr.neg.sub (Rep.const 1)) (by omega)

/-! ## projection -/

theorem mem_dd : ∀ (l : List ℕ) (a : ℕ), a ∈ dd l ↔ a ∈ l
  | [], a => by simp [dd]
  | b :: l, a => by
    rw [dd]
    split
    · rename_i h
      rw [mem_dd l a, List.mem_cons]
      constructor
      · exact Or.inr
      · rintro (rfl | h')
        · simpa using h
        · exact h'
    · rw [List.mem_cons, List.mem_cons, mem_dd l a]

theorem nodup_dd : ∀ l : List ℕ, (dd l).Nodup
  | [] => by simp [dd]
  | b :: l => by
    rw [dd]
    split
    · exact nodup_dd l
    · rename_i h
      rw [List.nodup_cons, mem_dd]
      exact ⟨by simpa using h, nodup_dd l⟩

theorem sig_sub {cm mask : ℕ} (h : mask &&& cm = mask) (E : ℕ → Finset α) (z : α) :
    sig E mask z = sig E cm z &&& mask := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Bool.eq_iff_iff, Nat.testBit_and, Bool.and_eq_true, testBit_sig, testBit_sig]
  have : mask.testBit i = true → cm.testBit i = true := by
    intro hm
    rw [← h, Nat.testBit_and, Bool.and_eq_true] at hm
    exact hm.2
  exact ⟨fun h' => ⟨⟨this h'.1, h'.2⟩, h'.1⟩, fun h' => ⟨h'.2, h'.1.2⟩⟩

theorem mem_uni_sig {E : ℕ → Finset α} {cm : ℕ} {z : α} : z ∈ uni E cm ↔ sig E cm z ≠ 0 := by
  constructor
  · intro h h0
    obtain ⟨i, hi⟩ := mem_uni.1 h
    have := (testBit_sig E cm z i).2 hi
    rw [h0, Nat.zero_testBit] at this
    exact Bool.false_ne_true this
  · intro h
    by_contra hc
    exact h (sig_eq_zero hc)

theorem proj_ok (h : CliqueOK E nm n v K c) {mask : ℕ} (hm : projOK c mask = true) :
    CliqueOK E nm n v K ⟨mask, projAtoms c.atoms mask⟩ := by
  simp only [projOK, Bool.and_eq_true, beq_iff_eq] at hm
  have hsub := hm.1
  have keys : ∀ a ∈ projAtoms c.atoms mask, a.1 ≠ 0 ∧ (∃ b ∈ c.atoms, b.1 &&& mask = a.1) := by
    intro a ha
    obtain ⟨m, hm', rfl⟩ := List.mem_map.1 ha
    rw [mem_dd, List.mem_filter, List.mem_map] at hm'
    exact ⟨by simpa using hm'.2, hm'.1⟩
  refine ⟨?_, ?_, fun a ha => (keys a ha).1, fun a ha => ?_, fun z hz => ?_, fun a ha => ?_⟩
  · refine lt_of_le_of_lt ?_ h.lt
    show mask ≤ c.mem
    rw [← hsub]; exact Nat.and_le_right
  · have : (projAtoms c.atoms mask).map Prod.fst
        = dd ((c.atoms.map (fun a => a.1 &&& mask)).filter (fun m => m != 0)) := by
      unfold projAtoms
      rw [List.map_map]
      exact List.map_id _
    show ((projAtoms c.atoms mask).map Prod.fst).Nodup
    rw [this]; exact nodup_dd _
  · obtain ⟨_, b, _, hb⟩ := keys a ha
    show a.1 &&& mask = a.1
    rw [← hb, Nat.and_assoc, Nat.and_self]
  · have hz0 : sig E mask z ≠ 0 := mem_uni_sig.1 hz
    have hzc : z ∈ uni E c.mem := by
      rw [mem_uni_sig]
      intro h0
      rw [sig_sub hsub, h0, Nat.zero_and] at hz0
      exact hz0 rfl
    obtain ⟨b, hb, hbz⟩ := h.cover z hzc
    refine ⟨(sig E mask z, Ex.sum ((c.atoms.filter (fun a => (a.1 &&& mask) == sig E mask z)).map Prod.snd)),
      List.mem_map.2 ⟨sig E mask z, ?_, rfl⟩, rfl⟩
    rw [mem_dd, List.mem_filter, List.mem_map]
    exact ⟨⟨b, hb, by rw [hbz, ← sig_sub hsub]⟩, by simpa using hz0⟩
  · obtain ⟨m, hm', rfl⟩ := List.mem_map.1 ha
    have hm0 : m ≠ 0 := by
      rw [mem_dd, List.mem_filter] at hm'
      simpa using hm'.2
    have hcell : cell E mask m = (uni E c.mem).filter (fun z => sig E c.mem z &&& mask = m) := by
      ext z
      rw [cell, mem_filter, mem_filter, mem_uni_sig, mem_uni_sig, sig_sub hsub]
      constructor
      · rintro ⟨_, h2⟩
        refine ⟨fun h0 => ?_, h2⟩
        rw [h0, Nat.zero_and] at h2
        exact hm0 h2.symm
      · rintro ⟨_, h2⟩
        exact ⟨h2 ▸ hm0, h2⟩
    show Rep n v K _ ((cell E mask m).card : ℤ)
    rw [hcell]
    exact rep_filter h _ (fun s => s &&& mask = m) fun a => by simp

/-! ## intersections -/

theorem filter_two {E : ℕ → Finset α} {cm a b : ℕ} (ha : cm.testBit a = true) (hb : cm.testBit b = true) :
    (uni E cm).filter (fun z => sig E cm z &&& (1 <<< a ||| 1 <<< b) = (1 <<< a ||| 1 <<< b))
      = E a ∩ E b := by
  have hbit : ∀ s : ℕ, s &&& (1 <<< a ||| 1 <<< b) = (1 <<< a ||| 1 <<< b) ↔
      s.testBit a = true ∧ s.testBit b = true := by
    intro s
    simp only [Nat.shiftLeft_eq, one_mul]
    constructor
    · intro h
      have h1 := congrArg (fun t => t.testBit a) h
      have h2 := congrArg (fun t => t.testBit b) h
      simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow_self, Bool.true_or, Bool.or_true,
        Bool.and_true] at h1 h2
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      refine Nat.eq_of_testBit_eq fun i => ?_
      rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow, Nat.testBit_two_pow]
      by_cases hia : a = i
      · subst hia; simp [h1]
      · by_cases hib : b = i
        · subst hib; simp [h2]
        · simp [hia, hib]
  ext z
  rw [mem_filter, hbit, testBit_sig, testBit_sig, mem_inter]
  exact ⟨fun h => ⟨h.2.1.2, h.2.2.2⟩,
    fun h => ⟨mem_uni.2 ⟨a, ha, h.1⟩, ⟨ha, h.1⟩, ⟨hb, h.2⟩⟩⟩

theorem gapE_rep (h : CliqueOK E nm n v K c) {a b : ℕ} (ha : c.mem.testBit a = true)
    (hb : c.mem.testBit b = true) : Rep n v K (gapE c a b) ((E a ∩ E b).card : ℤ) := by
  rw [← filter_two (E := E) ha hb]
  exact rep_filter h _ (fun s => s &&& (1 <<< a ||| 1 <<< b) = (1 <<< a ||| 1 <<< b)) fun x => by simp

theorem member_lt (h : CliqueOK E nm n v K c) {a : ℕ} (ha : c.mem.testBit a = true) : a < nm := by
  have h1 := Nat.ge_two_pow_of_testBit ha
  exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 (lt_of_le_of_lt h1 h.lt)

/-! ## the gap rule -/

theorem gap_sound {cl : Clq} {ci a b : ℕ} (hcl : st.cls[ci]? = some cl) (hok : gapOK cl a b = true)
    (h1 : Sound S (st.add [gapRow0 (gapE cl a b)])) (h2 : Sound S (st.add [yRow (gapE cl a b)])) :
    Sound S st := by
  intro E v hI
  simp only [gapOK, Bool.and_eq_true] at hok
  obtain ⟨⟨_, ha⟩, hb⟩ := hok
  have hC := hI.cl cl (List.mem_of_getElem? hcl)
  have he := gapE_rep hC ha hb
  have hy : Rep st.nv v (S.k : ℤ) (Ex.var 3) (v 3) := Rep.var (by have := hI.nv.1; omega)
  have hT : Rep st.nv v (S.k : ℤ) (Ex.var 0) (v 0) := Rep.var (by have := hI.nv.1; omega)
  rcases S.gap (E a) (hI.mem a (member_lt hC ha)) (E b) (hI.mem b (member_lt hC hb)) with h | h
  · refine h1 E v (hI.add fun e he' => ?_)
    rw [List.mem_singleton] at he'; subst he'
    refine Holds.of (((Rep.theK.smul 2).sub (hT.smul 2)).sub he) ?_
    have := hI.vT
    push_cast; omega
  · refine h2 E v (hI.add fun e he' => ?_)
    rw [List.mem_singleton] at he'; subst he'
    refine Holds.of (he.sub hy) ?_
    have := hI.vy
    omega

/-! ## the upper gap rule (L. Lopez Sanz / OpenAI Codex) -/

theorem up_sound {cl : Clq} {ci a b : ℕ} (hcl : st.cls[ci]? = some cl) (hok : gapOK cl a b = true)
    (h1 : Sound S (st.add [upRow0 (gapE cl a b)])) (h2 : Sound S (st.add [bigRow (gapE cl a b)])) :
    Sound S st := by
  intro E v hI
  simp only [gapOK, Bool.and_eq_true] at hok
  obtain ⟨⟨_, ha⟩, hb⟩ := hok
  have hC := hI.cl cl (List.mem_of_getElem? hcl)
  have he := gapE_rep hC ha hb
  have hy : Rep st.nv v (S.k : ℤ) (Ex.var 3) (v 3) := Rep.var (by have := hI.nv.1; omega)
  have hT : Rep st.nv v (S.k : ℤ) (Ex.var 0) (v 0) := Rep.var (by have := hI.nv.1; omega)
  have eT := hI.vT
  have ey := hI.vy
  rcases S.up (E a) (hI.mem a (member_lt hC ha)) (E b) (hI.mem b (member_lt hC hb)) with h | h
  · refine h1 E v (hI.add fun e he' => ?_)
    rw [List.mem_singleton] at he'; subst he'
    refine Holds.of ((((Rep.theK.smul 2).sub hT).sub (hy.smul 2)).sub he) ?_
    push_cast; omega
  · refine h2 E v (hI.add fun e he' => ?_)
    rw [List.mem_singleton] at he'; subst he'
    refine Holds.of (((he.smul 3).sub (hT.smul 4)).add (Rep.theK.smul 2)) ?_
    push_cast; omega

/-! ## the triple rule -/

theorem tri_sound {cl : Clq} {ci a b d : ℕ} (hcl : st.cls[ci]? = some cl) (hok : triOK cl a b d = true)
    (h0 : Sound S (st.add [bigRow (gapE cl a b)])) (h1 : Sound S (st.add [bigRow (gapE cl a d)]))
    (h2 : Sound S (st.add [bigRow (gapE cl b d)]))
    (h3 : Sound S (st.add (triAlts a b d (gapE cl a b) (gapE cl a d) (gapE cl b d)).1))
    (h4 : Sound S (st.add (triAlts a b d (gapE cl a b) (gapE cl a d) (gapE cl b d)).2.1))
    (h5 : Sound S (st.add (triAlts a b d (gapE cl a b) (gapE cl a d) (gapE cl b d)).2.2)) :
    Sound S st := by
  intro E v hI
  simp only [triOK, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, ha⟩, hb⟩, hd⟩, hatoms⟩ := hok
  have hC := hI.cl cl (List.mem_of_getElem? hcl)
  have hA := hI.mem a (member_lt hC ha)
  have hB := hI.mem b (member_lt hC hb)
  have hD := hI.mem d (member_lt hC hd)
  have good : ∀ z ∈ E a, z ∈ E b → z ∉ E d := by
    intro z za zb zd
    have zu : z ∈ uni E cl.mem := mem_uni.2 ⟨a, ha, za⟩
    obtain ⟨x, hx, hxz⟩ := hC.cover z zu
    rw [List.all_eq_true] at hatoms
    have h := hatoms x hx
    rw [bne_iff_ne] at h
    apply h
    rw [hxz]
    refine Nat.eq_of_testBit_eq fun i => ?_
    rw [Nat.testBit_and]
    cases hi : (1 <<< a ||| 1 <<< b ||| 1 <<< d).testBit i
    · simp
    · have : (sig E cl.mem z).testBit i = true := by
        rw [testBit_sig]
        simp only [Nat.testBit_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, Bool.or_eq_true,
          decide_eq_true_eq] at hi
        rcases hi with (rfl | rfl) | rfl
        · exact ⟨ha, za⟩
        · exact ⟨hb, zb⟩
        · exact ⟨hd, zd⟩
      rw [this]; rfl
  have e0 := gapE_rep hC ha hb
  have e1 := gapE_rep hC ha hd
  have e2 := gapE_rep hC hb hd
  have hx : Rep st.nv v (S.k : ℤ) (Ex.var 2) (v 2) := Rep.var (by have := hI.nv.1; omega)
  have hy : Rep st.nv v (S.k : ℤ) (Ex.var 3) (v 3) := Rep.var (by have := hI.nv.1; omega)
  have hT : Rep st.nv v (S.k : ℤ) (Ex.var 0) (v 0) := Rep.var (by have := hI.nv.1; omega)
  have big : ∀ (e : Ex) (m : ℕ), Rep st.nv v (S.k : ℤ) e (m : ℤ) → 4 * (S.T : ℤ) - 2 * S.k ≤ 3 * m →
      Holds st.nv v (S.k : ℤ) (bigRow e) := by
    intro e m he hm
    refine Holds.of (((he.smul 3).sub (hT.smul 4)).add (Rep.theK.smul 2)) ?_
    have := hI.vT
    push_cast; omega
  have yrow : ∀ (e : Ex) (m : ℕ), Rep st.nv v (S.k : ℤ) e (m : ℤ) → S.y ≤ m →
      Holds st.nv v (S.k : ℤ) (yRow e) := by
    intro e m he hm
    refine Holds.of (he.sub hy) ?_
    have := hI.vy
    omega
  have xrow : ∀ (e : Ex) (m : ℕ), Rep st.nv v (S.k : ℤ) e (m : ℤ) → S.x ≤ m →
      Holds st.nv v (S.k : ℤ) (xRow e) := by
    intro e m he hm
    refine Holds.of (he.sub hx) ?_
    have := hI.vx
    omega
  have one : ∀ (r : Ex), Holds st.nv v (S.k : ℤ) r → Sound S (st.add [r]) → False := by
    intro r hr hs
    refine hs E v (hI.add fun e he => ?_)
    rw [List.mem_singleton] at he; subst he; exact hr
  have two : ∀ (r r' : Ex), Holds st.nv v (S.k : ℤ) r → Holds st.nv v (S.k : ℤ) r' →
      Sound S (st.add [r, r']) → False := by
    intro r r' hr hr' hs
    refine hs E v (hI.add fun e he => ?_)
    rcases List.mem_cons.1 he with rfl | he
    · exact hr
    · rw [List.mem_singleton] at he; subst he; exact hr'
  have bigcase : Big S.T S.k (E a ∩ E b).card (E a ∩ E d).card (E b ∩ E d).card → False := by
    rintro (h | h | h)
    · exact one _ (big _ _ e0 h) h0
    · exact one _ (big _ _ e1 h) h1
    · exact one _ (big _ _ e2 h) h2
  by_cases hab : isBC a b = true
  · rw [triAlts, if_pos hab] at h3 h4 h5
    have hy' : (E a ∩ E b).card = S.y := by
      simp only [isBC, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hab
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hI.bc
      · rw [inter_comm]; exact hI.bc
    rcases S.tri2 _ hA _ hB _ hD good hy' with h | h | h | ⟨ha', hb'⟩
    · exact bigcase h
    · exact one _ (xrow _ _ e1 h) h3
    · exact one _ (xrow _ _ e2 h) h4
    · exact two _ _ (yrow _ _ e1 ha') (yrow _ _ e2 hb') h5
  · by_cases had : isBC a d = true
    · rw [triAlts, if_neg hab, if_pos had] at h3 h4 h5
      have hy' : (E a ∩ E d).card = S.y := by
        simp only [isBC, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at had
        rcases had with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hI.bc
        · rw [inter_comm]; exact hI.bc
      have good' : ∀ z ∈ E a, z ∈ E d → z ∉ E b := fun z za zd zb => good z za zb zd
      rcases S.tri2 _ hA _ hD _ hB good' hy' with h | h | h | ⟨ha', hb'⟩
      · refine bigcase ?_
        rcases h with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr (by rwa [inter_comm] at h))
      · exact one _ (xrow _ _ e0 h) h3
      · exact one _ (xrow _ _ e2 (by rwa [inter_comm] at h)) h4
      · exact two _ _ (yrow _ _ e0 ha') (yrow _ _ e2 (by rwa [inter_comm] at hb')) h5
    · by_cases hbd : isBC b d = true
      · rw [triAlts, if_neg hab, if_neg had, if_pos hbd] at h3 h4 h5
        have hy' : (E b ∩ E d).card = S.y := by
          simp only [isBC, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hbd
          rcases hbd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hI.bc
          · rw [inter_comm]; exact hI.bc
        have good' : ∀ z ∈ E b, z ∈ E d → z ∉ E a := fun z zb zd za => good z za zb zd
        rcases S.tri2 _ hB _ hD _ hA good' hy' with h | h | h | ⟨ha', hb'⟩
        · refine bigcase ?_
          rcases h with h | h | h
          · exact Or.inr (Or.inr h)
          · exact Or.inl (by rwa [inter_comm] at h)
          · exact Or.inr (Or.inl (by rwa [inter_comm] at h))
        · exact one _ (xrow _ _ e0 (by rwa [inter_comm] at h)) h3
        · exact one _ (xrow _ _ e1 (by rwa [inter_comm] at h)) h4
        · exact two _ _ (yrow _ _ e0 (by rwa [inter_comm] at ha'))
            (yrow _ _ e1 (by rwa [inter_comm] at hb')) h5
      · rw [triAlts, if_neg hab, if_neg had, if_neg hbd] at h3 h4 h5
        rcases S.tri1 _ hA _ hB _ hD good with h | ⟨ha', hb'⟩ | ⟨ha', hb'⟩ | ⟨ha', hb'⟩
        · exact bigcase h
        · exact two _ _ (yrow _ _ e0 ha') (yrow _ _ e1 hb') h3
        · exact two _ _ (yrow _ _ e0 ha') (yrow _ _ e2 hb') h4
        · exact two _ _ (yrow _ _ e1 ha') (yrow _ _ e2 hb') h5

end Cand
