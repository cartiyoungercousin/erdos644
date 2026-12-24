import Cand.Sem
import Cand.Blocks
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.GroupWithZero.Action

/-!
# Soundness of the cover rule
-/

namespace Cand

open Finset

/-! ## vectors and cones -/

def vr (nb : ℕ) (g : List ℕ) : Fin nb → ℚ := fun i => (g.getD i 0 : ℚ)

def bset (nb o : ℕ) : Finset (Fin nb) := univ.filter (fun j => o.testBit j = true)

theorem lsum_range (f : ℕ → ℕ) : ∀ n, ((List.range n).map f).sum = ∑ i ∈ range n, f i
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, lsum_range f n, sum_range_succ]
    simp

theorem getD_range_map (f : ℕ → ℕ) {n i : ℕ} (h : i < n) : ((List.range n).map f).getD i 0 = f i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]; rfl

theorem bval_cast (nb o : ℕ) (g : List ℕ) : (bval nb g o : ℚ) = ∑ j ∈ bset nb o, vr nb g j := by
  rw [bval, lsum_range, bset, sum_filter, ← Fin.sum_univ_eq_sum_range
    (fun i => if o.testBit i = true then g.getD i 0 else 0), Nat.cast_sum]
  refine sum_congr rfl fun j _ => ?_
  split <;> simp [vr]

theorem testBit_full {nb i : ℕ} (h : i < nb) : ((1 <<< nb) - 1).testBit i = true := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]; simpa using h

theorem vsum_cast (nb : ℕ) (g : List ℕ) : (vsum nb g : ℚ) = ∑ j, vr nb g j := by
  rw [vsum, bval_cast]
  refine sum_congr ?_ fun _ _ => rfl
  ext j
  simp only [bset, mem_filter, mem_univ, true_and, iff_true]
  exact testBit_full j.2

theorem vr_vadd (nb : ℕ) (a b : List ℕ) : vr nb (vadd nb a b) = vr nb a + vr nb b := by
  funext i
  simp only [vr, vadd, Pi.add_apply]
  rw [getD_range_map _ i.2, Nat.cast_add]

theorem vr_vsmul (nb m : ℕ) (a : List ℕ) : vr nb (vsmul nb m a) = (m : ℚ) • vr nb a := by
  funext i
  simp only [vr, vsmul, Pi.smul_apply, smul_eq_mul]
  rw [getD_range_map _ i.2, Nat.cast_mul]

theorem vr_vzero (nb : ℕ) : vr nb (vzero nb) = 0 := by
  funext i
  simp only [vr, vzero, Pi.zero_apply]
  rw [getD_range_map _ i.2, Nat.cast_zero]

theorem vr_veq {nb : ℕ} {a b : List ℕ} (h : veq nb a b = true) : vr nb a = vr nb b := by
  funext i
  rw [veq, List.all_eq_true] at h
  have := h i.1 (List.mem_range.2 i.2)
  rw [beq_iff_eq] at this
  simp only [vr, this]

inductive InCone (nb : ℕ) (G : List (List ℕ)) : (Fin nb → ℚ) → Prop
  | gen (g : List ℕ) : g ∈ G → InCone nb G (vr nb g)
  | zero : InCone nb G 0
  | add {x y} : InCone nb G x → InCone nb G y → InCone nb G (x + y)
  | smul {x} (c : ℚ) : 0 ≤ c → InCone nb G x → InCone nb G (c • x)

theorem InCone.sum {nb : ℕ} {G : List (List ℕ)} {ι : Type*} (s : Finset ι) (f : ι → Fin nb → ℚ)
    (h : ∀ i ∈ s, InCone nb G (f i)) : InCone nb G (∑ i ∈ s, f i) :=
  sum_induction f (InCone nb G) (fun _ _ => InCone.add) InCone.zero h

theorem InCone.repr {nb : ℕ} {G : List (List ℕ)} {x : Fin nb → ℚ} (h : InCone nb G x) :
    ∃ l : List (ℚ × List ℕ), (∀ p ∈ l, 0 ≤ p.1 ∧ p.2 ∈ G) ∧ x = (l.map (fun p => p.1 • vr nb p.2)).sum := by
  induction h with
  | gen g hg => exact ⟨[(1, g)], by simpa using hg, by simp⟩
  | zero => exact ⟨[], by simp, by simp⟩
  | add _ _ ih1 ih2 =>
    obtain ⟨l1, h1, e1⟩ := ih1
    obtain ⟨l2, h2, e2⟩ := ih2
    refine ⟨l1 ++ l2, fun p hp => (List.mem_append.1 hp).elim (h1 p) (h2 p), ?_⟩
    rw [List.map_append, List.sum_append, e1, e2]
  | smul c hc _ ih =>
    obtain ⟨l, h1, e⟩ := ih
    refine ⟨l.map (fun p => (c * p.1, p.2)), fun p hp => ?_, ?_⟩
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      exact ⟨mul_nonneg hc (h1 q hq).1, (h1 q hq).2⟩
    · rw [e, List.smul_sum, List.map_map, List.map_map]
      congr 1
      refine List.map_congr_left fun p _ => ?_
      simp [mul_smul]

/-- one step of the double description method -/
theorem cone_split {nb : ℕ} {G G' : List (List ℕ)} (φ : (Fin nb → ℚ) →ₗ[ℚ] ℚ)
    (hkeep : ∀ g ∈ G, φ (vr nb g) ≤ 0 → InCone nb G' (vr nb g))
    (hcomb : ∀ p ∈ G, ∀ q ∈ G, 0 < φ (vr nb p) → φ (vr nb q) < 0 →
      InCone nb G' (φ (vr nb p) • vr nb q + (-φ (vr nb q)) • vr nb p))
    {x : Fin nb → ℚ} (hx : InCone nb G x) (hφ : φ x ≤ 0) : InCone nb G' x := by
  obtain ⟨l, hl, e⟩ := hx.repr
  let N := l.length
  let c : Fin N → ℚ := fun i => (l[i.1]).1
  let g : Fin N → Fin nb → ℚ := fun i => vr nb (l[i.1]).2
  have hc : ∀ i, 0 ≤ c i := fun i => (hl _ (List.getElem_mem _)).1
  have hgmem : ∀ i : Fin N, (l[i.1]).2 ∈ G := fun i => (hl _ (List.getElem_mem _)).2
  have hx' : x = ∑ i, c i • g i := by
    rw [e]
    exact (Fin.sum_univ_fun_getElem l (fun p => p.1 • vr nb p.2)).symm
  let h : Fin N → ℚ := fun i => φ (g i)
  let P := univ.filter (fun i => 0 < h i)
  let Q := univ.filter (fun i => h i < 0)
  let Z := univ.filter (fun i => h i = 0)
  have split : ∀ f : Fin N → Fin nb → ℚ, ∑ i, f i = ∑ i ∈ P, f i + ∑ i ∈ Q, f i + ∑ i ∈ Z, f i := by
    intro f
    rw [← sum_filter_add_sum_filter_not univ (fun i => 0 < h i), add_assoc]
    congr 1
    rw [← sum_filter_add_sum_filter_not (univ.filter (fun i => ¬ 0 < h i)) (fun i => h i < 0),
      filter_filter, filter_filter]
    congr 1
    · refine sum_congr (filter_congr fun i _ => ?_) fun _ _ => rfl
      exact ⟨fun h' => h'.2, fun h' => ⟨not_lt.2 h'.le, h'⟩⟩
    · refine sum_congr (filter_congr fun i _ => ?_) fun _ _ => rfl
      exact ⟨fun h' => le_antisymm (not_lt.1 h'.1) (not_lt.1 h'.2),
        fun h' => ⟨by rw [h']; exact lt_irrefl _, by rw [h']; exact lt_irrefl _⟩⟩
  have splitq : ∀ f : Fin N → ℚ, ∑ i, f i = ∑ i ∈ P, f i + ∑ i ∈ Q, f i + ∑ i ∈ Z, f i := by
    intro f
    rw [← sum_filter_add_sum_filter_not univ (fun i => 0 < h i), add_assoc]
    congr 1
    rw [← sum_filter_add_sum_filter_not (univ.filter (fun i => ¬ 0 < h i)) (fun i => h i < 0),
      filter_filter, filter_filter]
    congr 1
    · refine sum_congr (filter_congr fun i _ => ?_) fun _ _ => rfl
      exact ⟨fun h' => h'.2, fun h' => ⟨not_lt.2 h'.le, h'⟩⟩
    · refine sum_congr (filter_congr fun i _ => ?_) fun _ _ => rfl
      exact ⟨fun h' => le_antisymm (not_lt.1 h'.1) (not_lt.1 h'.2),
        fun h' => ⟨by rw [h']; exact lt_irrefl _, by rw [h']; exact lt_irrefl _⟩⟩
  set T := ∑ i ∈ P, c i * h i with hT
  set W := ∑ i ∈ Q, c i * (-h i) with hW
  have hTW : T ≤ W := by
    have h1 : φ x = ∑ i, c i * h i := by
      rw [hx', map_sum]
      exact sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
    rw [splitq] at h1
    have hz : ∑ i ∈ Z, c i * h i = 0 := sum_eq_zero fun i hi => by
      rw [(mem_filter.1 hi).2, mul_zero]
    have hq : ∑ i ∈ Q, c i * h i = -W := by
      rw [hW, ← sum_neg_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [hz, hq, add_zero] at h1
    linarith
  have hT0 : 0 ≤ T := sum_nonneg fun i hi => mul_nonneg (hc i) (mem_filter.1 hi).2.le
  have hcQ : ∀ i ∈ Q, 0 ≤ c i * (-h i) := fun i hi =>
    mul_nonneg (hc i) (by have := (mem_filter.1 hi).2; linarith)
  have hZmem : InCone nb G' (∑ i ∈ Z, c i • g i) := by
    refine InCone.sum _ _ fun i hi => InCone.smul _ (hc i) ?_
    exact hkeep _ (hgmem i) (le_of_eq (mem_filter.1 hi).2)
  have hQgen : ∀ i ∈ Q, InCone nb G' (g i) := fun i hi =>
    hkeep _ (hgmem i) (mem_filter.1 hi).2.le
  rcases eq_or_lt_of_le (hT0.trans hTW) with hW0 | hWpos
  · have hT00 : T = 0 := le_antisymm (hTW.trans hW0.symm.le) hT0
    have hPc : ∀ i ∈ P, c i = 0 := by
      intro i hi
      have := (sum_eq_zero_iff_of_nonneg fun j hj => mul_nonneg (hc j) (mem_filter.1 hj).2.le).1 hT00 i hi
      rcases mul_eq_zero.1 this with h' | h'
      · exact h'
      · exact absurd h' (ne_of_gt (mem_filter.1 hi).2)
    rw [hx', split]
    have : ∑ i ∈ P, c i • g i = 0 := sum_eq_zero fun i hi => by rw [hPc i hi, zero_smul]
    rw [this, zero_add]
    exact InCone.add (InCone.sum _ _ fun i hi => InCone.smul _ (hc i) (hQgen i hi)) hZmem
  · have key : ∑ i ∈ P, c i • g i + ∑ i ∈ Q, c i • g i
        = (∑ p ∈ P, ∑ q ∈ Q, (c p * c q / W) • (h p • g q + (-h q) • g p))
          + ∑ q ∈ Q, (c q * (1 - T / W)) • g q := by
      have hW' : W ≠ 0 := ne_of_gt hWpos
      have e1 : ∑ p ∈ P, ∑ q ∈ Q, (c p * c q / W) • (h p • g q)
          = ∑ q ∈ Q, (c q * (T / W)) • g q := by
        rw [sum_comm]
        refine sum_congr rfl fun q _ => ?_
        have : c q * (T / W) = ∑ p ∈ P, c p * c q / W * h p := by
          rw [hT, div_eq_mul_inv, sum_mul, mul_sum]
          exact sum_congr rfl fun p _ => by ring
        rw [this, sum_smul]
        exact sum_congr rfl fun p _ => by rw [smul_smul]
      have e2 : ∑ p ∈ P, ∑ q ∈ Q, (c p * c q / W) • ((-h q) • g p) = ∑ p ∈ P, c p • g p := by
        refine sum_congr rfl fun p _ => ?_
        have : c p = ∑ q ∈ Q, c p * c q / W * (-h q) := by
          have : ∑ q ∈ Q, c p * c q / W * (-h q) = c p / W * W := by
            conv_rhs => arg 2; rw [hW]
            rw [mul_sum]
            exact sum_congr rfl fun q _ => by ring
          rw [this, div_mul_cancel₀ _ hW']
        conv_rhs => rw [this]
        rw [sum_smul]
        exact sum_congr rfl fun q _ => by rw [smul_smul]
      have e3 : ∑ p ∈ P, ∑ q ∈ Q, (c p * c q / W) • (h p • g q + (-h q) • g p)
          = ∑ q ∈ Q, (c q * (T / W)) • g q + ∑ p ∈ P, c p • g p := by
        rw [← e1, ← e2, ← sum_add_distrib]
        refine sum_congr rfl fun p _ => ?_
        rw [← sum_add_distrib]
        exact sum_congr rfl fun q _ => by rw [smul_add]
      have e4 : ∑ q ∈ Q, (c q * (T / W)) • g q + ∑ q ∈ Q, (c q * (1 - T / W)) • g q
          = ∑ q ∈ Q, c q • g q := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun q _ => ?_
        rw [← add_smul]
        congr 1
        ring
      rw [e3, ← e4]
      abel
    rw [hx', split, key]
    refine InCone.add (InCone.add ?_ ?_) hZmem
    · refine InCone.sum _ _ fun p hp => InCone.sum _ _ fun q hq => InCone.smul _ ?_ ?_
      · exact div_nonneg (mul_nonneg (hc p) (hc q)) hWpos.le
      · exact hcomb _ (hgmem p) _ (hgmem q) (mem_filter.1 hp).2 (mem_filter.1 hq).2
    · refine InCone.sum _ _ fun q hq => InCone.smul _ ?_ (hQgen q hq)
      refine mul_nonneg (hc q) ?_
      rw [sub_nonneg, div_le_one hWpos]; exact hTW

/-! ## patterns -/

def bsets (P : Pat) (t : ℕ) : Finset (Finset (Fin P.nb)) := ((P.opts.getD t []).map (bset P.nb)).toFinset

/-- what the points cost at the prices `lam` -/
def Fc (P : Pat) (m : ℕ → ℚ) (lam : Fin P.nb → ℚ) : ℚ := ∑ t ∈ range (2 ^ P.s), m t * rmin lam (bsets P t)

theorem mval_le (nb : ℕ) (g : List ℕ) : ∀ (os : List ℕ), ∀ o ∈ os, mval nb g os ≤ bval nb g o
  | [a], o, h => by simp only [List.mem_singleton] at h; subst h; exact le_of_eq (by rw [mval])
  | a :: b :: l, o, h => by
    rw [mval]
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.min_le_left _ _
    · exact le_trans (Nat.min_le_right _ _) (mval_le nb g (b :: l) o h)

theorem mval_attained (nb : ℕ) (g : List ℕ) : ∀ (os : List ℕ), os ≠ [] → ∃ o ∈ os, mval nb g os = bval nb g o
  | [a], _ => ⟨a, List.mem_cons_self, by rw [mval]⟩
  | a :: b :: l, _ => by
    obtain ⟨o, ho, e⟩ := mval_attained nb g (b :: l) (List.cons_ne_nil _ _)
    rw [mval]
    rcases le_total (bval nb g a) (mval nb g (b :: l)) with h | h
    · exact ⟨a, List.mem_cons_self, min_eq_left h⟩
    · exact ⟨o, List.mem_cons_of_mem _ ho, (min_eq_right h).trans e⟩

theorem rmin_le {n : ℕ} {lam : Fin n → ℚ} {os : Finset (Finset (Fin n))} {o : Finset (Fin n)}
    (h : o ∈ os) : rmin lam os ≤ ∑ j ∈ o, lam j := by
  rw [rmin, dif_pos ⟨o, h⟩]
  exact inf'_le (fun o => ∑ j ∈ o, lam j) h

theorem mem_bsets {P : Pat} {t : ℕ} {s : Finset (Fin P.nb)} :
    s ∈ bsets P t ↔ ∃ o ∈ P.opts.getD t [], bset P.nb o = s := by
  simp [bsets]

theorem rmin_vr (P : Pat) (t : ℕ) (g : List ℕ) :
    rmin (vr P.nb g) (bsets P t) = (mval P.nb g (P.opts.getD t []) : ℚ) := by
  by_cases h : P.opts.getD t [] = []
  · rw [h, bsets, h, rmin, dif_neg (by simp)]
    simp [mval]
  · obtain ⟨o, ho, e⟩ := mval_attained P.nb g _ h
    have hne : (bsets P t).Nonempty := ⟨_, mem_bsets.2 ⟨o, ho, rfl⟩⟩
    apply le_antisymm
    · rw [e, bval_cast]
      exact rmin_le (mem_bsets.2 ⟨o, ho, rfl⟩)
    · rw [rmin, dif_pos hne]
      refine le_inf' _ _ fun s hs => ?_
      obtain ⟨o', ho', rfl⟩ := mem_bsets.1 hs
      rw [← bval_cast]
      exact_mod_cast mval_le P.nb g _ o' ho'

theorem Fc_vr (P : Pat) (m : ℕ → ℚ) (g : List ℕ) :
    Fc P m (vr P.nb g) = ∑ t ∈ range (2 ^ P.s), m t * (mval P.nb g (P.opts.getD t []) : ℚ) :=
  sum_congr rfl fun t _ => by rw [rmin_vr]

theorem decsOK_mem {P : Pat} {choice : List ℕ} : ∀ (gens : List (List ℕ)) (decs : List (ℕ × List (ℕ × ℕ))),
    decsOK P choice gens decs = true → ∀ g ∈ gens, ∃ d, decOK P choice g d = true
  | [], _, _, g, hg => by simp at hg
  | a :: gs, [], h, _, _ => by simp [decsOK] at h
  | a :: gs, d :: ds, h, g, hg => by
    rw [decsOK, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hg with rfl | hg
    · exact ⟨d, h.1⟩
    · exact decsOK_mem gs ds h.2 g hg

theorem vt_sound (P : Pat) (m : ℕ → ℚ) (hm : ∀ t, 0 ≤ m t) (C : ℚ)
    (hV : ∀ u ∈ P.allV, Fc P m (vr P.nb u) ≤ C * ∑ j, vr P.nb u j) :
    ∀ (tree : VT) (gens : List (List ℕ)), vtOK P gens tree = true →
      ∀ x, InCone P.nb gens x → Fc P m x ≤ C * ∑ j, x j
  | .leaf choice decs, gens, h, x, hx => by
    rw [vtOK, Bool.and_eq_true] at h
    obtain ⟨hch, hdec⟩ := h
    -- the linear function given by the chosen options
    let opt : ℕ → Finset (Fin P.nb) := fun t => bset P.nb ((P.opts.getD t []).getD (choice.getD t 0) 0)
    let Φ : (Fin P.nb → ℚ) → ℚ := fun y =>
      ∑ t ∈ range (2 ^ P.s), m t * (if P.opts.getD t [] = [] then 0 else ∑ j ∈ opt t, y j)
    have hpow : (1 <<< P.s : ℕ) = 2 ^ P.s := by rw [Nat.shiftLeft_eq, one_mul]
    have hchoice : ∀ t < 2 ^ P.s, P.opts.getD t [] ≠ [] → choice.getD t 0 < (P.opts.getD t []).length := by
      intro t ht hne
      rw [minAt, List.all_eq_true] at hch
      have := hch t (List.mem_range.2 (hpow ▸ ht))
      simp only [Bool.or_eq_true, Bool.and_eq_true, List.isEmpty_iff, Nat.blt_eq] at this
      exact (this.resolve_left hne).1
    have hmemopt : ∀ t < 2 ^ P.s, P.opts.getD t [] ≠ [] →
        (P.opts.getD t []).getD (choice.getD t 0) 0 ∈ P.opts.getD t [] := by
      intro t ht hne
      have h := hchoice t ht hne
      rw [List.getD_eq_getElem?_getD (l := P.opts.getD t []), List.getElem?_eq_getElem h]
      exact List.getElem_mem h
    have hFΦ : ∀ y, Fc P m y ≤ Φ y := by
      intro y
      refine sum_le_sum fun t ht => mul_le_mul_of_nonneg_left ?_ (hm t)
      split
      · rename_i h0
        rw [rmin, dif_neg (by rw [bsets, h0]; simp)]
      · rename_i h0
        exact rmin_le (mem_bsets.2 ⟨_, hmemopt t (mem_range.1 ht) h0, rfl⟩)
    have hΦadd : ∀ y z, Φ (y + z) = Φ y + Φ z := by
      intro y z
      simp only [Φ, Pi.add_apply, ← sum_add_distrib]
      refine sum_congr rfl fun t _ => ?_
      split
      · ring
      · rw [sum_add_distrib]; ring
    have hΦsmul : ∀ (a : ℚ) y, Φ (a • y) = a * Φ y := by
      intro a y
      simp only [Φ, Pi.smul_apply, smul_eq_mul, mul_sum]
      refine sum_congr rfl fun t _ => ?_
      split
      · ring
      · rw [← mul_sum]; ring
    have hΦ0 : Φ 0 = 0 := by
      have := hΦsmul 0 0
      rwa [zero_smul, zero_mul] at this
    have hgen : ∀ g ∈ gens, Φ (vr P.nb g) ≤ C * ∑ j, vr P.nb g j := by
      intro g hg
      obtain ⟨d, hd⟩ := decsOK_mem gens decs hdec g hg
      simp only [decOK, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true] at hd
      obtain ⟨⟨hd0, heq⟩, hverts⟩ := hd
      have hvec := vr_veq heq
      rw [vr_vsmul] at hvec
      have hfold : ∀ l : List (ℕ × ℕ), (∀ t ∈ l, Φ (vr P.nb (P.allV.getD t.1 []))
              ≤ C * ∑ j, vr P.nb (P.allV.getD t.1 []) j) →
          let y := vr P.nb (l.foldr (fun t acc => vadd P.nb (vsmul P.nb t.2 (P.allV.getD t.1 [])) acc) (vzero P.nb))
          Φ y ≤ C * ∑ j, y j := by
        intro l
        induction l with
        | nil => intro _; simp [vr_vzero, hΦ0]
        | cons a l ih =>
          intro hl
          have h1 := hl a List.mem_cons_self
          have h2 := ih fun t ht => hl t (List.mem_cons_of_mem _ ht)
          simp only [List.foldr_cons, vr_vadd, vr_vsmul, hΦadd, hΦsmul, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul, sum_add_distrib, ← mul_sum] at h2 ⊢
          have h3 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℚ) a.2)
          nlinarith [h2, h3]
      have hterm : ∀ t ∈ d.2, Φ (vr P.nb (P.allV.getD t.1 [])) ≤ C * ∑ j, vr P.nb (P.allV.getD t.1 []) j := by
        intro t ht
        have hv := hverts t ht
        obtain ⟨hlt, hmin⟩ := hv
        have humem : P.allV.getD t.1 [] ∈ P.allV := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
          exact List.getElem_mem hlt
        refine le_trans (le_of_eq ?_) (hV _ humem)
        refine sum_congr rfl fun t' ht' => ?_
        congr 1
        split
        · rename_i h0
          rw [rmin, dif_neg (by rw [bsets, h0]; simp)]
        · rename_i h0
          rw [rmin_vr]
          rw [minAt, List.all_eq_true] at hmin
          have := hmin t' (List.mem_range.2 (hpow ▸ mem_range.1 ht'))
          simp only [Bool.or_eq_true, Bool.and_eq_true, List.isEmpty_iff, Nat.blt_eq, Nat.ble_eq] at this
          have h1 := (this.resolve_left h0).2
          have h2 := mval_le P.nb (P.allV.getD t.1 []) _ _ (hmemopt t' (mem_range.1 ht') h0)
          simp only [opt, ← bval_cast]
          exact_mod_cast le_antisymm h1 h2
      have := hfold d.2 hterm
      simp only at this
      rw [← hvec, hΦsmul] at this
      simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum] at this
      have hdq : (0 : ℚ) < d.1 := by exact_mod_cast hd0
      refine le_of_mul_le_mul_left ?_ hdq
      linarith
    have hcone : Φ x ≤ C * ∑ j, x j := by
      induction hx with
      | gen g hg => exact hgen g hg
      | zero => simp [hΦ0]
      | add _ _ ih1 ih2 =>
        simp only [hΦadd, Pi.add_apply, sum_add_distrib]
        linarith
      | smul c hc _ ih =>
        simp only [hΦsmul, Pi.smul_apply, smul_eq_mul, ← mul_sum]
        have := mul_le_mul_of_nonneg_left ih hc
        linarith
    exact le_trans (hFΦ x) hcone
  | .node ty i j l r, gens, h, x, hx => by
    rw [vtOK, Bool.and_eq_true] at h
    obtain ⟨hl, hr⟩ := h
    set oi := (P.opts.getD ty []).getD i 0 with hoi
    set oj := (P.opts.getD ty []).getD j 0 with hoj
    let φ : (Fin P.nb → ℚ) →ₗ[ℚ] ℚ :=
      { toFun := fun y => ∑ k ∈ bset P.nb oi, y k - ∑ k ∈ bset P.nb oj, y k
        map_add' := fun y z => by simp only [Pi.add_apply, sum_add_distrib]; ring
        map_smul' := fun a y => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← mul_sum]; ring }
    have hφ : ∀ g, φ (vr P.nb g) = (bval P.nb g oi : ℚ) - bval P.nb g oj := fun g => by
      show ∑ k ∈ bset P.nb oi, vr P.nb g k - ∑ k ∈ bset P.nb oj, vr P.nb g k = _
      rw [bval_cast, bval_cast]
    -- the combined generators
    have hcombo : ∀ p ∈ gens, ∀ q ∈ gens, bval P.nb p oj < bval P.nb p oi → bval P.nb q oi < bval P.nb q oj →
        let w := vadd P.nb (vsmul P.nb (bval P.nb p oi - bval P.nb p oj) q)
          (vsmul P.nb (bval P.nb q oj - bval P.nb q oi) p)
        w ∈ combos P.nb oi oj (gens.filter (fun g => Nat.blt (bval P.nb g oj) (bval P.nb g oi)))
            (gens.filter (fun g => Nat.blt (bval P.nb g oi) (bval P.nb g oj))) ∧
          vr P.nb w = φ (vr P.nb p) • vr P.nb q + (-φ (vr P.nb q)) • vr P.nb p := by
      intro p hp q hq h1 h2
      refine ⟨?_, ?_⟩
      · refine List.mem_flatMap.2 ⟨p, List.mem_filter.2 ⟨hp, by rwa [Nat.blt_eq]⟩, List.mem_map.2
          ⟨q, List.mem_filter.2 ⟨hq, by rwa [Nat.blt_eq]⟩, rfl⟩⟩
      · rw [vr_vadd, vr_vsmul, vr_vsmul, hφ, hφ, Nat.cast_sub h1.le, Nat.cast_sub h2.le, neg_sub]
    have hpos : ∀ g, 0 < φ (vr P.nb g) ↔ bval P.nb g oj < bval P.nb g oi := fun g => by
      rw [hφ, sub_pos, Nat.cast_lt]
    have hneg : ∀ g, φ (vr P.nb g) < 0 ↔ bval P.nb g oi < bval P.nb g oj := fun g => by
      rw [hφ, sub_neg, Nat.cast_lt]
    rcases le_total (φ x) 0 with hs | hs
    · refine vt_sound P m hm C hV l _ hl x (cone_split φ ?_ ?_ hx hs)
      · intro g hg h0
        refine InCone.gen g (List.mem_append_left _ (List.mem_filter.2 ⟨hg, ?_⟩))
        rw [Nat.ble_eq]
        rw [hφ, sub_nonpos, Nat.cast_le] at h0
        exact h0
      · intro p hp q hq h1 h2
        obtain ⟨hw, e⟩ := hcombo p hp q hq ((hpos p).1 h1) ((hneg q).1 h2)
        rw [← e]
        exact InCone.gen _ (List.mem_append_right _ hw)
    · refine vt_sound P m hm C hV r _ hr x (cone_split (-φ) ?_ ?_ hx (by simpa using hs))
      · intro g hg h0
        refine InCone.gen g (List.mem_append_left _ (List.mem_filter.2 ⟨hg, ?_⟩))
        rw [Nat.ble_eq]
        rw [LinearMap.neg_apply, neg_nonpos, hφ, sub_nonneg, Nat.cast_le] at h0
        exact h0
      · intro p hp q hq h1 h2
        rw [LinearMap.neg_apply, neg_pos] at h1
        rw [LinearMap.neg_apply, neg_neg_iff_pos] at h2
        obtain ⟨hw, e⟩ := hcombo q hq p hp ((hpos q).1 h2) ((hneg p).1 h1)
        have : (-φ) (vr P.nb p) • vr P.nb q + -(-φ) (vr P.nb q) • vr P.nb p
            = φ (vr P.nb q) • vr P.nb p + (-φ (vr P.nb p)) • vr P.nb q := by
          rw [LinearMap.neg_apply, LinearMap.neg_apply, neg_neg, add_comm]
        rw [this, ← e]
        exact InCone.gen _ (List.mem_append_right _ hw)

/-- **Completeness of the pattern**: if every listed vertex is paid for, every price vector is. -/
theorem pat_complete (P : Pat) (hP : patOK P = true) (m : ℕ → ℚ) (hm : ∀ t, 0 ≤ m t) (C : ℚ)
    (hV : ∀ u ∈ P.verts, Fc P m (vr P.nb u) ≤ C * ∑ j, vr P.nb u j)
    (lam : Fin P.nb → ℚ) (hlam : ∀ j, 0 ≤ lam j) : Fc P m lam ≤ C * ∑ j, lam j := by
  simp only [patOK, Bool.and_eq_true] at hP
  obtain ⟨⟨_, hdom⟩, htree⟩ := hP
  have hall : ∀ u ∈ P.allV, Fc P m (vr P.nb u) ≤ C * ∑ j, vr P.nb u j := by
    intro u hu
    rcases List.mem_append.1 hu with h | h
    · exact hV u h
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 h
      rw [domOK, List.all_eq_true] at hdom
      have h1 := hdom d hd
      simp only [Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Nat.ble_eq] at h1
      obtain ⟨hw0, hle⟩ := h1
      set w := P.verts.getD d.2 [] with hw
      have hwmem : w ∈ P.verts := by
        by_cases hlt : d.2 < P.verts.length
        · rw [hw, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
          exact List.getElem_mem hlt
        · rw [hw, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hw0
          simp [vsum, bval, lsum_range] at hw0
      have h2 := hV w hwmem
      rw [← vsum_cast] at h2 ⊢
      have h3 : Fc P m (vr P.nb d.1) * vsum P.nb w ≤ Fc P m (vr P.nb w) * vsum P.nb d.1 := by
        rw [Fc_vr, Fc_vr, sum_mul, sum_mul]
        refine sum_le_sum fun t ht => ?_
        rw [mul_assoc, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (hm t)
        have := hle t (List.mem_range.2 (by rw [Nat.shiftLeft_eq, one_mul]; exact mem_range.1 ht))
        exact_mod_cast this
      have hwq : (0 : ℚ) < vsum P.nb w := by exact_mod_cast hw0
      refine le_of_mul_le_mul_right ?_ hwq
      calc Fc P m (vr P.nb d.1) * vsum P.nb w ≤ Fc P m (vr P.nb w) * vsum P.nb d.1 := h3
        _ ≤ C * vsum P.nb w * vsum P.nb d.1 := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)
        _ = C * vsum P.nb d.1 * vsum P.nb w := by ring
  refine vt_sound P m hm C hall P.tree _ htree lam ?_
  have hunit : ∀ i : Fin P.nb, vr P.nb (vunit P.nb i.1) = Pi.single i 1 := by
    intro i
    funext j
    simp only [vr, vunit]
    rw [getD_range_map _ j.2, Pi.single_apply]
    by_cases h : j = i
    · subst h; simp
    · have : i.1 ≠ j.1 := fun e => h (Fin.ext e.symm)
      simp [h, this]
  have : lam = ∑ i, lam i • vr P.nb (vunit P.nb i.1) := by
    funext j
    rw [Finset.sum_apply, sum_eq_single j]
    · rw [hunit]; simp
    · intro i _ hi
      rw [hunit]; simp [Ne.symm hi]
    · intro h; exact absurd (mem_univ _) h
  rw [this]
  refine InCone.sum _ _ fun i _ => InCone.smul _ (hlam i) (InCone.gen _ ?_)
  exact List.mem_map.2 ⟨i.1, List.mem_range.2 i.2, rfl⟩

/-! ## the rule -/

variable {α : Type*} [DecidableEq α] {S : Sys α} {st : St}

theorem testBit_typeOf (sg : ℕ) : ∀ (ms : List ℕ) (i : ℕ),
    ((typeOf sg ms).testBit i = true ↔ ∃ h : i < ms.length, sg.testBit ms[i] = true)
  | [], i => by simp [typeOf]
  | m :: ms, i => by
    cases i with
    | zero =>
      rw [typeOf, Nat.testBit_zero]
      cases h : sg.testBit m
      · simp [h]
      · simp [h, Nat.add_mod]
    | succ i =>
      rw [typeOf, Nat.testBit_succ]
      have : (2 * typeOf sg ms + if sg.testBit m = true then 1 else 0) / 2 = typeOf sg ms := by
        split <;> omega
      rw [this, testBit_typeOf sg ms i]
      simp [Nat.succ_lt_succ_iff]

theorem typeOf_lt (sg : ℕ) : ∀ ms : List ℕ, typeOf sg ms < 2 ^ ms.length
  | [] => by simp [typeOf]
  | m :: ms => by
    have := typeOf_lt sg ms
    rw [typeOf, List.length_cons, pow_succ]
    split <;> omega

theorem cov_sound {cl : Clq} {ci : ℕ} {P : Pat} {ms : List ℕ} (hcl : st.cls[ci]? = some cl)
    (hP : patOK P = true) (hok : covOK cl P ms = true)
    (hch : ∀ u ∈ P.verts, Sound S (st.add [covRow P ms cl.atoms u])) : Sound S st := by
  intro E v hI
  have hC := hI.cl cl (List.mem_of_getElem? hcl)
  simp only [covOK, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨hlen, _⟩, hmem⟩, hnotfull⟩, hpairs⟩ := hok
  rw [List.all_eq_true] at hmem hnotfull hpairs
  have hPc := pat_complete P hP
  have hP' := hP
  simp only [patOK, Bool.and_eq_true, Nat.blt_eq, beq_iff_eq, List.all_eq_true, Nat.ble_eq] at hP'
  obtain ⟨⟨⟨⟨⟨⟨hs0, hs7⟩, _⟩, hopts⟩, hcross⟩, _⟩, _⟩ := hP'
  have hpow : (1 <<< P.s : ℕ) = 2 ^ P.s := by rw [Nat.shiftLeft_eq, one_mul]
  have hnbpow : (1 <<< P.nb : ℕ) = 2 ^ P.nb := by rw [Nat.shiftLeft_eq, one_mul]
  have hsle : P.s ≤ 7 := by omega
  -- anchors and types
  have hil : ∀ i : Fin P.s, i.1 < ms.length := fun i => by rw [hlen]; exact i.2
  let A : Fin P.s → Finset α := fun i => E (ms[i.1]'(hil i))
  have hmsmem : ∀ i : Fin P.s, cl.mem.testBit (ms[i.1]'(hil i)) = true := fun i =>
    hmem _ (List.getElem_mem _)
  have hA : ∀ i, A i ∈ S.H := fun i => hI.mem _ (member_lt hC (hmsmem i))
  let ty : α → ℕ := fun z => typeOf (sig E cl.mem z) ms
  have hty : ∀ z, ty z < 2 ^ P.s := fun z => hlen ▸ typeOf_lt _ _
  have hAty : ∀ (i : Fin P.s), ∀ z ∈ A i, z ∈ uni E cl.mem ∧ (ty z).testBit i.1 = true := by
    intro i z hz
    refine ⟨mem_uni.2 ⟨_, hmsmem i, hz⟩, ?_⟩
    rw [testBit_typeOf]
    exact ⟨hil i, (testBit_sig _ _ _ _).2 ⟨hmsmem i, hz⟩⟩
  have h0 : ∀ z, ∃ i, z ∉ A i := by
    intro z
    by_contra hc
    push Not at hc
    have hzu : z ∈ uni E cl.mem := (hAty ⟨0, hs0⟩ z (hc _)).1
    obtain ⟨a, ha, haz⟩ := hC.cover z hzu
    have h1 := hnotfull a ha
    rw [bne_iff_ne, haz, hpow] at h1
    apply h1
    show ty z = 2 ^ P.s - 1
    refine Nat.eq_of_testBit_eq fun i => ?_
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hi : i < P.s
    · rw [(hAty ⟨i, hi⟩ z (hc _)).2]; simp [hi]
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (hty z) (Nat.pow_le_pow_right (by norm_num) (not_lt.1 hi)))]
      simp [hi]
  let X : Fin (2 ^ P.s) → Finset α := fun t => (uni E cl.mem).filter (fun z => ty z = t.1)
  -- an inhabited type is the type of an atom
  have hatom : ∀ t : Fin (2 ^ P.s), (X t).Nonempty → ∃ a ∈ cl.atoms, typeOf a.1 ms = t.1 := by
    intro t ⟨z, hz⟩
    rw [mem_filter] at hz
    obtain ⟨a, ha, haz⟩ := hC.cover z hz.1
    exact ⟨a, ha, by rw [haz]; exact hz.2⟩
  let m : ℕ → ℚ := fun t => (((uni E cl.mem).filter (fun z => ty z = t)).card : ℚ)
  have hm : ∀ t, 0 ≤ m t := fun t => Nat.cast_nonneg _
  let Cq : ℚ := (S.T : ℚ) + (S.k : ℚ) / ETAD
  have hEq : (0 : ℚ) < (ETAD : ℚ) := by unfold ETAD; norm_num
  -- the vertex rows fail, so every listed vertex is paid for
  have hV : ∀ u ∈ P.verts, Fc P m (vr P.nb u) ≤ Cq * ∑ j, vr P.nb u j := by
    intro u hu
    let f : ℕ × Ex → ℕ := fun a => mval P.nb u (P.opts.getD (typeOf a.1 ms) [])
    have hsum : Rep st.nv v (S.k : ℤ)
        (Ex.sum (cl.atoms.map (fun a => Ex.smul (ETAD * f a) a.2)))
        (cl.atoms.map (fun a => ((ETAD * f a : ℕ) : ℤ) * ((cell E cl.mem a.1).card : ℤ))).sum :=
      Rep.sum_list _ _ _ fun a ha => (hC.val a ha).smul _
    have hT : Rep st.nv v (S.k : ℤ) (Ex.var 0) (v 0) := Rep.var (by have := hI.nv.1; omega)
    have hrow := hsum.sub (((hT.smul ETAD).add Rep.theK).smul (vsum P.nb u))
    have hneg : (cl.atoms.map (fun a => ((ETAD * f a : ℕ) : ℤ) * ((cell E cl.mem a.1).card : ℤ))).sum
        - (vsum P.nb u : ℤ) * ((ETAD : ℤ) * v 0 + S.k) < 0 := by
      by_contra hc
      refine hch u hu E v (hI.add fun e he => ?_)
      rw [List.mem_singleton] at he; subst he
      exact Holds.of hrow (not_lt.1 hc)
    have hnat : ETAD * (cl.atoms.map (fun a => f a * (cell E cl.mem a.1).card)).sum
        < vsum P.nb u * (ETAD * S.T + S.k) := by
      have e : (cl.atoms.map (fun a => ((ETAD * f a : ℕ) : ℤ) * ((cell E cl.mem a.1).card : ℤ))).sum
          = ((ETAD * (cl.atoms.map (fun a => f a * (cell E cl.mem a.1).card)).sum : ℕ) : ℤ) := by
        have : ∀ l : List (ℕ × Ex),
            (l.map (fun a => ((ETAD * f a : ℕ) : ℤ) * ((cell E cl.mem a.1).card : ℤ))).sum
              = ((ETAD * (l.map (fun a => f a * (cell E cl.mem a.1).card)).sum : ℕ) : ℤ) := by
          intro l
          induction l with
          | nil => simp
          | cons a l ih =>
            simp only [List.map_cons, List.sum_cons, ih]
            push_cast; ring
        exact this _
      rw [e, hI.vT] at hneg
      have : ((ETAD * (cl.atoms.map (fun a => f a * (cell E cl.mem a.1).card)).sum : ℕ) : ℤ)
          < ((vsum P.nb u * (ETAD * S.T + S.k) : ℕ) : ℤ) := by
        push_cast at hneg ⊢
        linarith
      exact_mod_cast this
    -- group the atoms by type
    have hgroup : ∑ t ∈ range (2 ^ P.s),
          ((uni E cl.mem).filter (fun z => ty z = t)).card * mval P.nb u (P.opts.getD t [])
        = (cl.atoms.map (fun a => f a * (cell E cl.mem a.1).card)).sum := by
      have hcount : ∀ l : List (ℕ × Ex),
          (l.map (fun a => f a * (cell E cl.mem a.1).card)).sum
            = ∑ t ∈ range (2 ^ P.s), mval P.nb u (P.opts.getD t []) *
                ((l.filter (fun a => decide (typeOf a.1 ms = t))).map (fun a => (cell E cl.mem a.1).card)).sum := by
        intro l
        induction l with
        | nil => simp
        | cons a l ih =>
          have hta : typeOf a.1 ms ∈ range (2 ^ P.s) := mem_range.2 (hlen ▸ typeOf_lt _ _)
          have hsplit : ∀ t, ((List.filter (fun a => decide (typeOf a.1 ms = t)) (a :: l)).map
                (fun a => (cell E cl.mem a.1).card)).sum
              = (if typeOf a.1 ms = t then (cell E cl.mem a.1).card else 0)
                + ((l.filter (fun a => decide (typeOf a.1 ms = t))).map (fun a => (cell E cl.mem a.1).card)).sum := by
            intro t
            rw [List.filter_cons]
            by_cases h : typeOf a.1 ms = t
            · rw [if_pos (by simpa using h), if_pos h, List.map_cons, List.sum_cons]
            · rw [if_neg (by simpa using h), if_neg h, Nat.zero_add]
          simp only [List.map_cons, List.sum_cons, hsplit, mul_add, sum_add_distrib, ih, mul_ite, mul_zero]
          rw [sum_ite_eq (range (2 ^ P.s)) (typeOf a.1 ms), if_pos hta]
      rw [hcount cl.atoms]
      refine sum_congr rfl fun t _ => ?_
      rw [mul_comm]
      congr 1
      have h1 := card_filter_sig E cl.mem (fun s => typeOf s ms = t) cl.atoms hC.nodup
      rw [← h1]
      congr 1
      refine filter_congr fun z hz => ?_
      exact ⟨fun h => ⟨hC.cover z hz, h⟩, fun h => h.2⟩
    rw [Fc_vr, ← vsum_cast]
    have hFq : ∑ t ∈ range (2 ^ P.s), m t * (mval P.nb u (P.opts.getD t []) : ℚ)
        = (((cl.atoms.map (fun a => f a * (cell E cl.mem a.1).card)).sum : ℕ) : ℚ) := by
      rw [← hgroup, Nat.cast_sum]
      exact sum_congr rfl fun t _ => by rw [Nat.cast_mul]
    rw [hFq]
    have hq : (ETAD : ℚ) * (((cl.atoms.map (fun a => f a * (cell E cl.mem a.1).card)).sum : ℕ) : ℚ)
        ≤ (vsum P.nb u : ℚ) * ((ETAD : ℚ) * S.T + S.k) := by
      exact_mod_cast hnat.le
    refine le_of_mul_le_mul_left ?_ hEq
    refine hq.trans (le_of_eq ?_)
    simp only [Cq]
    field_simp
  have hF := hPc m hm Cq hV
  -- distribute the points fractionally
  obtain ⟨w, hw0, hwm, hwC⟩ := fractional (τ := Fin (2 ^ P.s)) (fun t => bsets P t.1) (fun t => m t.1) Cq
    (fun lam hlam => by
      have := hF lam hlam
      rwa [Fc, ← Fin.sum_univ_eq_sum_range (fun t => m t * rmin lam (bsets P t))] at this)
    (fun t => hm _)
  -- the blocks
  let ps : Fin (2 ^ P.s) → List (Finset (Fin P.nb) × ℕ) := fun t =>
    if X t = ∅ then []
    else if bsets P t.1 = ∅ then [(∅, (X t).card)]
    else (bsets P t.1).toList.map (fun o => (o, ⌈w t o⌉₊))
  have hsum_list : ∀ (s : Finset (Finset (Fin P.nb))) (g : Finset (Fin P.nb) → ℕ),
      (s.toList.map g).sum = ∑ o ∈ s, g o := fun s g => sum_map_toList s g
  refine blocks (H := S.H) (M := S.M) S.hp S.hav (s := P.s) (n := P.nb) (by omega) hs0 A hA h0
    (γ := Fin (2 ^ P.s)) X (fun t => univ.filter (fun i : Fin P.s => t.1.testBit i.1 = true)) ps
    ?_ ?_ ?_ ?_ ?_
  · intro i z hz
    exact ⟨⟨ty z, hty z⟩, mem_filter.2 ⟨(hAty i z hz).1, rfl⟩⟩
  · intro t z hz i hi
    rw [mem_filter] at hz
    exact mem_filter.2 ⟨mem_univ _, hz.2 ▸ (hAty i z hi).2⟩
  · intro t
    simp only [ps]
    split
    · rename_i h; simp [h, tot]
    · split
      · simp [tot]
      · rename_i h1 h2
        have hne : (bsets P t.1).Nonempty := nonempty_iff_ne_empty.2 h2
        have h3 := hwm t hne
        have h4 : ∑ o ∈ bsets P t.1, w t o ≤ ((∑ o ∈ bsets P t.1, ⌈w t o⌉₊ : ℕ) : ℚ) := by
          rw [Nat.cast_sum]; exact sum_le_sum fun o _ => Nat.le_ceil _
        have hXm : ((X t).card : ℚ) = m t.1 := rfl
        have h5 : ((X t).card : ℚ) ≤ ((∑ o ∈ bsets P t.1, ⌈w t o⌉₊ : ℕ) : ℚ) := hXm ▸ h3.trans h4
        have h6 : (X t).card ≤ ∑ o ∈ bsets P t.1, ⌈w t o⌉₊ := by exact_mod_cast h5
        rw [tot, List.map_map, hsum_list]
        exact h6
  · intro c d hu p hp q hq
    have hne : ∀ t : Fin (2 ^ P.s), ∀ r ∈ ps t, X t ≠ ∅ := by
      intro t r hr h
      simp [ps, h] at hr
    obtain ⟨a, ha, hac⟩ := hatom c (nonempty_iff_ne_empty.2 (hne c p hp))
    obtain ⟨b, hb, hbd⟩ := hatom d (nonempty_iff_ne_empty.2 (hne d q hq))
    have hfull : c.1 ||| d.1 = 2 ^ P.s - 1 := by
      refine Nat.eq_of_testBit_eq fun i => ?_
      rw [Nat.testBit_or, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < P.s
      · have := hu ⟨i, hi⟩
        simp only [mem_filter, mem_univ, true_and] at this
        rcases this with h | h <;> simp [h, hi]
      · have hle := Nat.pow_le_pow_right (n := 2) (by norm_num) (not_lt.1 hi)
        rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le c.2 hle), Nat.testBit_lt_two_pow (lt_of_lt_of_le d.2 hle)]
        simp [hi]
    have h2 := hpairs a ha
    rw [List.all_eq_true] at h2
    have h3 := h2 b hb
    rw [hac, hbd, hpow, hfull] at h3
    simp only [bne_self_eq_false, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h3
    have hbs : ∀ t : Fin (2 ^ P.s), P.opts.getD t.1 [] ≠ [] → bsets P t.1 ≠ ∅ := by
      intro t h
      obtain ⟨o, ho⟩ := List.exists_mem_of_ne_nil _ h
      exact ne_empty_of_mem (mem_bsets.2 ⟨o, ho, rfl⟩)
    have hform : ∀ t : Fin (2 ^ P.s), P.opts.getD t.1 [] ≠ [] → ∀ r ∈ ps t,
        ∃ o ∈ P.opts.getD t.1 [], r.1 = bset P.nb o := by
      intro t ht r hr
      have hX := hne t r hr
      simp only [ps, if_neg hX, if_neg (hbs t ht)] at hr
      obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hr
      obtain ⟨o', ho', e⟩ := mem_bsets.1 (mem_toList.1 ho)
      exact ⟨o', ho', e.symm⟩
    obtain ⟨x, hx, ex⟩ := hform c h3.1 p hp
    obtain ⟨y, hy, ey⟩ := hform d h3.2 q hq
    have h4 := hcross c.1 (List.mem_range.2 (lt_of_lt_of_eq c.2 hpow.symm))
      d.1 (List.mem_range.2 (lt_of_lt_of_eq d.2 hpow.symm))
    rw [hfull, hpow] at h4
    simp only [bne_self_eq_false, Bool.false_or, List.all_eq_true] at h4
    have h5 := h4 x hx y hy
    rw [bne_iff_ne] at h5
    obtain ⟨j, hj⟩ := Nat.exists_testBit_of_ne_zero h5
    rw [Nat.testBit_and, Bool.and_eq_true] at hj
    have hxlt : x < 2 ^ P.nb := by
      have hmemo : P.opts.getD c.1 [] ∈ P.opts := by
        by_cases hlt : c.1 < P.opts.length
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
          exact List.getElem_mem hlt
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hx
          simp at hx
      have := (hopts _ hmemo).2 x hx
      rwa [hnbpow] at this
    have hjnb : j < P.nb := by
      by_contra hc
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hxlt (Nat.pow_le_pow_right (by norm_num) (not_lt.1 hc)))] at hj
      exact Bool.false_ne_true hj.1
    refine ⟨⟨j, hjnb⟩, ?_, ?_⟩
    · rw [ex]; exact mem_filter.2 ⟨mem_univ _, hj.1⟩
    · rw [ey]; exact mem_filter.2 ⟨mem_univ _, hj.2⟩
  · intro j
    have hlen16 : ∀ t : Fin (2 ^ P.s), (bsets P t.1).card ≤ 16 := by
      intro t
      refine le_trans (List.toFinset_card_le _) ?_
      rw [List.length_map]
      by_cases hlt : t.1 < P.opts.length
      · have hmemo : P.opts.getD t.1 [] ∈ P.opts := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
          exact List.getElem_mem hlt
        exact (hopts _ hmemo).1
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
        simp
    have hone : ∀ t : Fin (2 ^ P.s), (ld (ps t) j : ℚ)
        ≤ (∑ o ∈ (bsets P t.1).filter (fun o => j ∈ o), w t o) + 16 := by
      intro t
      have hnn : (0 : ℚ) ≤ ∑ o ∈ (bsets P t.1).filter (fun o => j ∈ o), w t o :=
        sum_nonneg fun o _ => hw0 _ _
      simp only [ps]
      split
      · simp only [ld, List.map_nil, List.sum_nil, Nat.cast_zero]; linarith
      · split
        · simp only [ld, List.map_cons, List.map_nil, notMem_empty, if_false, List.sum_cons, List.sum_nil,
            add_zero, Nat.cast_zero]
          linarith
        · have e : ld ((bsets P t.1).toList.map (fun o => (o, ⌈w t o⌉₊))) j
              = ∑ o ∈ (bsets P t.1).filter (fun o => j ∈ o), ⌈w t o⌉₊ := by
            rw [ld, List.map_map, hsum_list, sum_filter]
            exact sum_congr rfl fun o _ => rfl
          rw [e, Nat.cast_sum]
          have h1 : ∑ o ∈ (bsets P t.1).filter (fun o => j ∈ o), (⌈w t o⌉₊ : ℚ)
              ≤ ∑ o ∈ (bsets P t.1).filter (fun o => j ∈ o), (w t o + 1) :=
            sum_le_sum fun o _ => (Nat.ceil_lt_add_one (hw0 _ _)).le
          rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one] at h1
          have h2 : (((bsets P t.1).filter (fun o => j ∈ o)).card : ℚ) ≤ 16 := by
            exact_mod_cast le_trans (card_filter_le _ _) (hlen16 t)
          linarith
    have htot : ((∑ t, ld (ps t) j : ℕ) : ℚ) ≤ Cq + (2 ^ P.s : ℕ) * 16 := by
      rw [Nat.cast_sum]
      refine le_trans (sum_le_sum fun t _ => hone t) ?_
      rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact add_le_add (hwC j) le_rfl
    have h128 : ((2 ^ P.s : ℕ) : ℚ) ≤ 128 := by
      exact_mod_cast le_trans (Nat.pow_le_pow_right (by norm_num : 0 < 2) hsle) (by norm_num : 2 ^ 7 ≤ 128)
    have hM : Cq + (DELTA : ℚ) ≤ S.M := by
      have h := S.hM
      have hq : (ETAD : ℚ) * S.T + S.k + (ETAD : ℚ) * DELTA ≤ (ETAD : ℚ) * S.M := by exact_mod_cast h
      refine le_of_mul_le_mul_left (le_trans (le_of_eq ?_) hq) hEq
      simp only [Cq]; field_simp
    have hD : (2048 : ℚ) ≤ DELTA := by unfold DELTA; norm_num
    have : ((∑ t, ld (ps t) j : ℕ) : ℚ) ≤ (S.M : ℚ) := by linarith
    exact_mod_cast this

end Cand
