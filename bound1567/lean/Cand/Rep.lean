import Cand.Check
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push
import Mathlib.Tactic.NormNum

/-!
# Meaning of the packed linear forms, and soundness of the linear certificates
-/

namespace Cand

open Finset

/-- the base of the packing -/
abbrev Bs : ℕ := 2 ^ 128

/-- `e` denotes the number `x` when the variables take the values `v` (only variables `< n` occur) -/
structure Rep (n : ℕ) (v : ℕ → ℤ) (K : ℤ) (e : Ex) (x : ℤ) : Prop where
  ex : ∃ a b : ℕ → ℕ,
    (∀ j, a j ≤ e.bd) ∧ (∀ j, b j ≤ e.bd) ∧
    e.p = ∑ j ∈ range n, a j * Bs ^ j ∧ e.n = ∑ j ∈ range n, b j * Bs ^ j ∧
    x = ∑ j ∈ range n, ((a j : ℤ) - b j) * v j + e.kc * K + e.c

namespace Rep

variable {n : ℕ} {v : ℕ → ℤ} {K : ℤ} {e f : Ex} {x y : ℤ}

theorem add (h : Rep n v K e x) (h' : Rep n v K f y) : Rep n v K (e.add f) (x + y) := by
  obtain ⟨a, b, ha, hb, hp, hn, hx⟩ := h
  obtain ⟨a', b', ha', hb', hp', hn', hx'⟩ := h'
  refine ⟨⟨fun j => a j + a' j, fun j => b j + b' j, fun j => Nat.add_le_add (ha j) (ha' j),
    fun j => Nat.add_le_add (hb j) (hb' j), ?_, ?_, ?_⟩⟩
  · simp only [Ex.add, hp, hp', add_mul, sum_add_distrib]
  · simp only [Ex.add, hn, hn', add_mul, sum_add_distrib]
  · have : ∑ j ∈ range n, (((a j + a' j : ℕ) : ℤ) - ((b j + b' j : ℕ) : ℤ)) * v j
        = ∑ j ∈ range n, ((a j : ℤ) - b j) * v j + ∑ j ∈ range n, ((a' j : ℤ) - b' j) * v j := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      push_cast; ring
    rw [this, hx, hx']
    simp only [Ex.add]
    ring

theorem neg (h : Rep n v K e x) : Rep n v K e.neg (-x) := by
  obtain ⟨a, b, ha, hb, hp, hn, hx⟩ := h
  refine ⟨⟨b, a, hb, ha, hn, hp, ?_⟩⟩
  have : ∑ j ∈ range n, ((b j : ℤ) - a j) * v j = - ∑ j ∈ range n, ((a j : ℤ) - b j) * v j := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    ring
  rw [this, hx]
  simp only [Ex.neg]
  ring

theorem sub (h : Rep n v K e x) (h' : Rep n v K f y) : Rep n v K (e.sub f) (x - y) := by
  rw [sub_eq_add_neg]; exact h.add h'.neg

theorem smul (h : Rep n v K e x) (m : ℕ) : Rep n v K (e.smul m) ((m : ℤ) * x) := by
  obtain ⟨a, b, ha, hb, hp, hn, hx⟩ := h
  refine ⟨⟨fun j => m * a j, fun j => m * b j, fun j => Nat.mul_le_mul_left m (ha j),
    fun j => Nat.mul_le_mul_left m (hb j), ?_, ?_, ?_⟩⟩
  · simp only [Ex.smul, hp, mul_sum, mul_assoc]
  · simp only [Ex.smul, hn, mul_sum, mul_assoc]
  · have : ∑ j ∈ range n, (((m * a j : ℕ) : ℤ) - ((m * b j : ℕ) : ℤ)) * v j
        = (m : ℤ) * ∑ j ∈ range n, ((a j : ℤ) - b j) * v j := by
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      push_cast; ring
    rw [this, hx]
    simp only [Ex.smul]
    ring

theorem zero : Rep n v K Ex.zero 0 := by
  refine ⟨⟨fun _ => 0, fun _ => 0, fun _ => le_rfl, fun _ => le_rfl, ?_, ?_, ?_⟩⟩ <;> simp [Ex.zero]

theorem theK : Rep n v K Ex.K K := by
  refine ⟨⟨fun _ => 0, fun _ => 0, fun _ => le_rfl, fun _ => le_rfl, ?_, ?_, ?_⟩⟩ <;> simp [Ex.K]

theorem const (c : ℤ) : Rep n v K (Ex.const c) c := by
  refine ⟨⟨fun _ => 0, fun _ => 0, fun _ => le_rfl, fun _ => le_rfl, ?_, ?_, ?_⟩⟩ <;> simp [Ex.const]

theorem var {j : ℕ} (hj : j < n) : Rep n v K (Ex.var j) (v j) := by
  refine ⟨⟨fun i => if i = j then 1 else 0, fun _ => 0, fun i => ?_, fun _ => Nat.zero_le _, ?_, ?_, ?_⟩⟩
  · simp only [Ex.var]; split <;> omega
  · simp only [Ex.var, ite_mul, one_mul, zero_mul]
    rw [sum_ite_eq' (range n) j, if_pos (mem_range.2 hj), Nat.shiftLeft_eq, one_mul, pow_mul]
  · simp [Ex.var]
  · have : ∑ i ∈ range n, ((((if i = j then 1 else 0 : ℕ)) : ℤ) - ((0 : ℕ) : ℤ)) * v i = v j := by
      rw [sum_eq_single j]
      · simp
      · intro i _ hi; simp [hi]
      · intro h; exact absurd (mem_range.2 hj) h
    rw [this]; simp [Ex.var]

/-- more variables, and new values above the old range -/
theorem mono (h : Rep n v K e x) {n' : ℕ} {v' : ℕ → ℤ} (hn : n ≤ n') (hv : ∀ j < n, v' j = v j) :
    Rep n' v' K e x := by
  obtain ⟨a, b, ha, hb, hp, hn', hx⟩ := h
  have ext : ∀ (g : ℕ → ℕ) (w : ℕ → ℕ),
      ∑ j ∈ range n', (if j < n then g j else 0) * w j = ∑ j ∈ range n, g j * w j := by
    intro g w
    rw [← sum_subset (range_mono hn)]
    · refine sum_congr rfl fun j hj => ?_
      rw [if_pos (mem_range.1 hj)]
    · intro j _ hj
      rw [if_neg (by simpa using hj), zero_mul]
  refine ⟨⟨fun j => if j < n then a j else 0, fun j => if j < n then b j else 0,
    fun j => ?_, fun j => ?_, ?_, ?_, ?_⟩⟩
  · dsimp only; split
    · exact ha j
    · exact Nat.zero_le _
  · dsimp only; split
    · exact hb j
    · exact Nat.zero_le _
  · rw [hp]; exact (ext a (fun j => Bs ^ j)).symm
  · rw [hn']; exact (ext b (fun j => Bs ^ j)).symm
  · have : ∑ j ∈ range n', (((if j < n then a j else 0 : ℕ) : ℤ) - ((if j < n then b j else 0 : ℕ) : ℤ)) * v' j
        = ∑ j ∈ range n, ((a j : ℤ) - b j) * v j := by
      rw [← sum_subset (range_mono hn)]
      · refine sum_congr rfl fun j hj => ?_
        have hj' := mem_range.1 hj
        rw [if_pos hj', if_pos hj', hv j hj']
      · intro j _ hj
        have hj' : ¬ j < n := by simpa using hj
        rw [if_neg hj', if_neg hj']; simp
    rw [this]; exact hx

theorem sum_list {β : Type*} (l : List β) (g : β → Ex) (val : β → ℤ)
    (h : ∀ a ∈ l, Rep n v K (g a) (val a)) : Rep n v K (Ex.sum (l.map g)) (l.map val).sum := by
  induction l with
  | nil => exact zero
  | cons a l ih =>
    exact (h a List.mem_cons_self).add (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

end Rep

/-! ## rows -/

/-- the row holds: it denotes a non-negative number -/
def Holds (n : ℕ) (v : ℕ → ℤ) (K : ℤ) (e : Ex) : Prop := ∃ x, 0 ≤ x ∧ Rep n v K e x

theorem Holds.mono {n n' : ℕ} {v v' : ℕ → ℤ} {K : ℤ} {e : Ex} (h : Holds n v K e)
    (hn : n ≤ n') (hv : ∀ j < n, v' j = v j) : Holds n' v' K e := by
  obtain ⟨x, hx, h⟩ := h
  exact ⟨x, hx, h.mono hn hv⟩

theorem Holds.of {n : ℕ} {v : ℕ → ℤ} {K : ℤ} {e : Ex} {x : ℤ} (h : Rep n v K e x) (hx : 0 ≤ x) :
    Holds n v K e := ⟨x, hx, h⟩

/-! ## the guard bits -/

def gd (M : ℕ) : ℕ := ∑ j ∈ range M, 2 ^ 127 * Bs ^ j

theorem gd_succ (M : ℕ) : gd (M + 1) = 2 ^ 127 + Bs * gd M := by
  rw [gd, sum_range_succ', gd, mul_sum, pow_zero, mul_one, add_comm]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [pow_succ]; ring

theorem guard_eq : guard = gd NVMAX := by
  have h1 : guard = ((2 ^ (128 * NVMAX) - 1) / (2 ^ 128 - 1)) * 2 ^ 127 := by
    simp only [guard, Nat.shiftLeft_eq, one_mul]
  rw [h1, pow_mul, ← Nat.geomSum_eq (by norm_num : 2 ≤ 2 ^ 128), gd, sum_mul]
  exact sum_congr rfl fun j _ => by rw [mul_comm]

/-- fieldwise comparison from one subtraction and one `and` -/
theorem digits_le : ∀ (n M : ℕ) (a b : ℕ → ℕ), n ≤ M → (∀ j, a j < 2 ^ 127) → (∀ j, b j < 2 ^ 127) →
    ∀ D, (∑ j ∈ range n, b j * Bs ^ j) = (∑ j ∈ range n, a j * Bs ^ j) + D → D &&& gd M = 0 →
    ∀ j < n, a j ≤ b j
  | 0, _, _, _, _, _, _, _, _, _ => by intro j hj; omega
  | n + 1, 0, _, _, h, _, _, _, _, _ => by omega
  | n + 1, M + 1, a, b, hnM, ha, hb, D, hD, hand => by
    have split : ∀ g : ℕ → ℕ, ∑ j ∈ range (n + 1), g j * Bs ^ j
        = g 0 + Bs * ∑ j ∈ range n, g (j + 1) * Bs ^ j := by
      intro g
      rw [sum_range_succ', mul_sum, pow_zero, mul_one, add_comm]
      congr 1
      refine sum_congr rfl fun j _ => ?_
      rw [pow_succ]; ring
    rw [split a, split b] at hD
    have htb : ∀ i, D.testBit i = true → (gd (M + 1)).testBit i = false := by
      intro i hi
      have := congrArg (fun t => t.testBit i) hand
      simp only [Nat.testBit_and, Nat.zero_testBit] at this
      rw [hi] at this
      simpa using this
    have hg0 : (gd (M + 1)).testBit 127 = true := by
      have : gd (M + 1) % 2 ^ 128 = 2 ^ 127 := by
        rw [gd_succ, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by norm_num)]
      have h2 := Nat.testBit_mod_two_pow (gd (M + 1)) 128 127
      rw [this, Nat.testBit_two_pow_self] at h2
      simpa using h2.symm
    have hgs : ∀ i, (gd (M + 1)).testBit (128 + i) = (gd M).testBit i := by
      intro i
      have : gd (M + 1) / 2 ^ 128 = gd M := by
        rw [gd_succ, Nat.add_mul_div_left _ _ (by norm_num : 0 < Bs),
          Nat.div_eq_of_lt (by norm_num : 2 ^ 127 < 2 ^ 128), Nat.zero_add]
      rw [← this, Nat.testBit_div_two_pow, Nat.add_comm i 128]
    have hd0 : D % Bs < 2 ^ 127 := by
      have h127 : (D % Bs).testBit 127 = false := by
        rw [Nat.testBit_mod_two_pow]
        cases h : D.testBit 127
        · simp
        · rw [htb 127 h] at hg0; exact absurd hg0 (by simp)
      have hlt : D % Bs < 2 ^ 128 := Nat.mod_lt _ (by norm_num)
      by_contra hc
      have : (D % Bs).testBit 127 = true := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have : D % Bs / 2 ^ 127 = 1 := by
          apply Nat.div_eq_of_lt_le
          · omega
          · have : (1 + 1) * 2 ^ 127 = 2 ^ 128 := by norm_num
            omega
        rw [this]; rfl
      rw [h127] at this
      exact Bool.false_ne_true this
    have hand' : (D / Bs) &&& gd M = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_div_two_pow, ← hgs i, Nat.add_comm i]
      cases h : D.testBit (128 + i)
      · simp
      · rw [htb _ h]; simp
    have hDdec : D = D % Bs + Bs * (D / Bs) := (Nat.mod_add_div D Bs).symm
    have hsum : a 0 + D % Bs < Bs := by
      have := ha 0
      have : (2 : ℕ) ^ 127 + 2 ^ 127 = 2 ^ 128 := by norm_num
      show a 0 + D % Bs < 2 ^ 128
      omega
    have hb0 : b 0 < Bs := lt_trans (hb 0) (by norm_num)
    have hE : b 0 + Bs * (∑ j ∈ range n, b (j + 1) * Bs ^ j)
        = (a 0 + D % Bs) + Bs * ((∑ j ∈ range n, a (j + 1) * Bs ^ j) + D / Bs) := by
      rw [hD]; conv_lhs => rw [hDdec]
      ring
    have h0 : b 0 = a 0 + D % Bs := by
      have := congrArg (· % Bs) hE
      simpa only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb0, Nat.mod_eq_of_lt hsum] using this
    have hrest : (∑ j ∈ range n, b (j + 1) * Bs ^ j)
        = (∑ j ∈ range n, a (j + 1) * Bs ^ j) + D / Bs := by
      rw [h0] at hE
      exact Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < Bs) (Nat.add_left_cancel hE)
    have IH := digits_le n M (fun j => a (j + 1)) (fun j => b (j + 1)) (by omega)
      (fun j => ha _) (fun j => hb _) (D / Bs) hrest hand'
    intro j hj
    cases j with
    | zero => omega
    | succ j => exact IH j (by omega)

/-! ## soundness of a linear certificate -/

theorem closes_false {v : ℕ → ℤ} {K : ℤ} {e : Ex} (hc : closes e = true)
    (hv : ∀ j, 0 ≤ v j) (hK : (KMIN : ℤ) ≤ K) (h : Holds NVMAX v K e) : False := by
  obtain ⟨x, hx0, a, b, ha, hb, hp, hn, hx⟩ := h
  simp only [closes, Bool.and_eq_true, Nat.ble_eq, beq_iff_eq, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hbd, hpn⟩, hand⟩, hkc⟩, hneg⟩ := hc
  have hbd' : e.bd < 2 ^ 127 := by
    have : (1 <<< 127 : ℕ) = 2 ^ 127 := by rw [Nat.shiftLeft_eq, one_mul]
    omega
  rw [guard_eq] at hand
  have key := digits_le NVMAX NVMAX a b le_rfl (fun j => lt_of_le_of_lt (ha j) hbd')
    (fun j => lt_of_le_of_lt (hb j) hbd') (e.n - e.p) (by rw [← hn, ← hp]; omega) hand
  have hsum : ∑ j ∈ range NVMAX, ((a j : ℤ) - b j) * v j ≤ 0 := by
    refine sum_nonpos fun j hj => ?_
    have h1 := key j (mem_range.1 hj)
    exact mul_nonpos_of_nonpos_of_nonneg (by omega) (hv j)
  have h2 : e.kc * K ≤ e.kc * (KMIN : ℤ) := mul_le_mul_of_nonpos_left hK hkc
  linarith

theorem combEs_holds {v : ℕ → ℤ} {K : ℤ} : ∀ (fuel : ℕ) (rows : List Ex) (es : ℕ) (acc : Ex),
    (∀ r ∈ rows, Holds NVMAX v K r) → Holds NVMAX v K acc → Holds NVMAX v K (combEs fuel rows es acc)
  | 0, _, _, _, _, h => h
  | fuel + 1, rows, es, acc, hr, h => by
    unfold combEs
    split
    · exact h
    · split
      · exact h
      · rename_i r rs heq
        have hsub : ∀ t ∈ r :: rs, t ∈ rows := fun t ht => List.mem_of_mem_drop (heq ▸ ht)
        refine combEs_holds fuel rs _ _ (fun t ht => hr t (hsub t (List.mem_cons_of_mem _ ht))) ?_
        obtain ⟨x, hx, hxr⟩ := h
        obtain ⟨y, hy, hyr⟩ := hr r (hsub r List.mem_cons_self)
        exact Holds.of (hxr.add (hyr.smul _)) (add_nonneg hx (mul_nonneg (Int.natCast_nonneg _) hy))

theorem bound_holds {v : ℕ → ℤ} {K : ℤ} (hv : ∀ j, v j ≤ K) {j : ℕ} (hj : j < NVMAX) (m : ℕ) :
    Holds NVMAX v K ⟨0, m <<< (128 * j), (m : ℤ), 0, m⟩ := by
  have h := (Rep.theK (n := NVMAX) (v := v) (K := K)).sub (Rep.var (n := NVMAX) (v := v) (K := K) hj)
  have h' := h.smul m
  have e : (Ex.K.sub (Ex.var j)).smul m = ⟨0, m <<< (128 * j), (m : ℤ), 0, m⟩ := by
    simp [Ex.smul, Ex.sub, Ex.add, Ex.neg, Ex.K, Ex.var, Nat.shiftLeft_eq]
  rw [e] at h'
  exact Holds.of h' (mul_nonneg (Int.natCast_nonneg _) (sub_nonneg.2 (hv j)))

theorem combBs_holds {v : ℕ → ℤ} {K : ℤ} (hv : ∀ j, v j ≤ K) : ∀ (fuel : ℕ) (bs : ℕ) (acc : Ex),
    Holds NVMAX v K acc → Holds NVMAX v K (combBs fuel bs acc)
  | 0, _, _, h => h
  | fuel + 1, bs, acc, h => by
    unfold combBs
    split
    · exact h
    · refine combBs_holds hv fuel _ _ ?_
      split
      · rename_i hj
        rw [Nat.blt_eq] at hj
        obtain ⟨x, hx, hxr⟩ := h
        obtain ⟨y, hy, hyr⟩ := bound_holds hv hj ((bs >>> 12) % (1 <<< 100))
        exact Holds.of (hxr.add hyr) (add_nonneg hx hy)
      · exact h

theorem refutes_false {v : ℕ → ℤ} {K : ℤ} {rows : List Ex} {es bs : ℕ}
    (hc : refutes rows es bs = true) (hv : ∀ j, 0 ≤ v j ∧ v j ≤ K) (hK : (KMIN : ℤ) ≤ K)
    (hr : ∀ r ∈ rows, Holds NVMAX v K r) : False :=
  closes_false hc (fun j => (hv j).1) hK
    (combEs_holds _ _ _ _ hr (combBs_holds (fun j => (hv j).2) _ _ _ (Holds.of Rep.zero le_rfl)))

end Cand
