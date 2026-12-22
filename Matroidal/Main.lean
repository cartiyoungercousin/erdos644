import Matroidal.Statement
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Matroid base families with the (7,2) property: `τ ≤ 3k/4 + 144`

A deterministic greedy colouring of the ground set by lines of the Fano plane. For each index `i`
we keep an independent set `A i`. A point is *useful* for `i` if it is outside the closure of `A i`;
it joins `A i` if `i` is off its line, and is *rejected* by `i` otherwise. The points with the same
set of indices for which they are useful take the seven lines in cyclic order, so that the number
of rejections stays at most `3/4` of the number of acceptances, up to a constant.
-/

universe u

namespace Matroidal

open Finset

/-! ## The Fano plane -/

/-- The `j`-th line of the Fano plane on `Fin 7`. -/
def line (j : Fin 7) : Finset (Fin 7) := {j, j + 1, j + 3}

/-- Any two lines meet. -/
theorem line_meet : ∀ a b : Fin 7, ∃ i, i ∈ line a ∧ i ∈ line b := by decide

/-- The index of the line used at step `m` of the cyclic order. -/
def lineIndex (m : ℕ) : Fin 7 := ⟨m % 7, Nat.mod_lt _ (by decide)⟩

theorem lineIndex_add_seven (m : ℕ) : lineIndex (m + 7) = lineIndex m :=
  Fin.ext (Nat.add_mod_right m 7)

/-! ## Counting rejections and acceptances in one cyclic order -/

/-- The number of the first `m` steps at which `i` is on the line. -/
def rej (i : Fin 7) : ℕ → ℕ
  | 0 => 0
  | m + 1 => rej i m + if i ∈ line (lineIndex m) then 1 else 0

/-- The number of the first `m` steps at which `i` is off the line. -/
def acc (i : Fin 7) : ℕ → ℕ
  | 0 => 0
  | m + 1 => acc i m + if i ∈ line (lineIndex m) then 0 else 1

theorem rej_add_seven (i : Fin 7) (m : ℕ) : rej i (m + 7) = rej i m + 3 := by
  induction m with
  | zero => revert i; decide
  | succ m ih =>
    change rej i (m + 7) + (if i ∈ line (lineIndex (m + 7)) then 1 else 0) =
      (rej i m + if i ∈ line (lineIndex m) then 1 else 0) + 3
    rw [lineIndex_add_seven, ih]
    omega

theorem acc_add_seven (i : Fin 7) (m : ℕ) : acc i (m + 7) = acc i m + 4 := by
  induction m with
  | zero => revert i; decide
  | succ m ih =>
    change acc i (m + 7) + (if i ∈ line (lineIndex (m + 7)) then 0 else 1) =
      (acc i m + if i ∈ line (lineIndex m) then 0 else 1) + 4
    rw [lineIndex_add_seven, ih]
    omega

theorem balance_small : ∀ m < 7, ∀ i : Fin 7, 4 * rej i m ≤ 3 * acc i m + 9 := by decide

theorem balance (i : Fin 7) (m : ℕ) : 4 * rej i m ≤ 3 * acc i m + 9 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases hm : m < 7
    · exact balance_small m hm i
    · obtain ⟨l, rfl⟩ : ∃ l, m = l + 7 := ⟨m - 7, by omega⟩
      have := ih l (by omega)
      rw [rej_add_seven, acc_add_seven]
      omega

/-! ## Advancing one counter -/

theorem sum_step {β : Type*} [DecidableEq β] (g δ : ℕ → ℕ) (hg : ∀ m, g (m + 1) = g m + δ m)
    (s : Finset β) (n : β → ℕ) (b : β) :
    ∑ U ∈ s, g (Function.update n b (n b + 1) U) =
      ∑ U ∈ s, g (n U) + if b ∈ s then δ (n b) else 0 := by
  have h : ∀ U, g (Function.update n b (n b + 1) U) =
      g (n U) + if U = b then δ (n b) else 0 := by
    intro U
    by_cases hU : U = b
    · subst hU; simp [hg]
    · simp [hU]
  simp only [h, sum_add_distrib, sum_ite_eq']

/-- The sets of indices containing `i`. -/
def types (i : Fin 7) : Finset (Finset (Fin 7)) := univ.filter (fun U => i ∈ U)

theorem card_types : ∀ i : Fin 7, (types i).card = 64 := by decide

theorem mem_types {i : Fin 7} {U : Finset (Fin 7)} : U ∈ types i ↔ i ∈ U := by
  simp [types]

/-! ## The greedy colouring -/

variable {α : Type u} [DecidableEq α]

theorem greedy (M : Matroid α) (P : Finset α) (hP : (P : Set α) ⊆ M.E) :
    ∃ (A R : Fin 7 → Finset α) (n : Finset (Fin 7) → ℕ) (c : α → Fin 7),
      (∀ i, M.Indep (A i : Set α)) ∧
      (∀ i, A i ⊆ P) ∧
      (∀ i, ∀ e ∈ A i, i ∉ line (c e)) ∧
      (∀ i, ∀ e ∈ P, e ∉ M.closure (A i : Set α) → e ∈ R i) ∧
      (∀ i, (R i).card ≤ ∑ U ∈ types i, rej i (n U)) ∧
      (∀ i, ∑ U ∈ types i, acc i (n U) ≤ (A i).card) := by
  classical
  induction P using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => ∅, fun _ => ∅, fun _ => 0, fun _ => 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i; simp
    · intro i; simp
    · intro i e he; simp at he
    · intro i e he; simp at he
    · intro i; simp
    · intro i; simp [acc]
  | insert e P heP ih =>
    rw [coe_insert, Set.insert_subset_iff] at hP
    obtain ⟨heE, hP⟩ := hP
    obtain ⟨A, R, n, c, hind, hsub, hcol, hrej, hR, hA⟩ := ih hP
    -- the indices for which `e` is useful, and the line given to `e`
    set U₀ : Finset (Fin 7) := univ.filter (fun i => e ∉ M.closure (A i : Set α)) with hU₀
    have hmemU : ∀ i, i ∈ U₀ ↔ e ∉ M.closure (A i : Set α) := by
      intro i; simp [hU₀]
    set j : Fin 7 := lineIndex (n U₀) with hj
    let A' : Fin 7 → Finset α := fun i => if i ∈ U₀ ∧ i ∉ line j then insert e (A i) else A i
    let R' : Fin 7 → Finset α := fun i => if i ∈ U₀ ∧ i ∈ line j then insert e (R i) else R i
    have hAA' : ∀ i, A i ⊆ A' i := by
      intro i
      dsimp only [A']
      split
      · exact subset_insert _ _
      · exact Subset.refl _
    have hRR' : ∀ i, R i ⊆ R' i := by
      intro i
      dsimp only [R']
      split
      · exact subset_insert _ _
      · exact Subset.refl _
    refine ⟨A', R', Function.update n U₀ (n U₀ + 1), Function.update c e j,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      dsimp only [A']
      split
      next h =>
        rw [coe_insert]
        exact (((hind i).notMem_closure_iff heE).1 ((hmemU i).1 h.1)).1
      next => exact hind i
    · intro i
      dsimp only [A']
      split
      · exact insert_subset_insert _ (hsub i)
      · exact (hsub i).trans (subset_insert _ _)
    · intro i f hf
      have old : f ∈ A i → i ∉ line (Function.update c e j f) := by
        intro hfA
        have hfe : f ≠ e := fun h => heP (h ▸ hsub i hfA)
        rw [Function.update_of_ne hfe]
        exact hcol i f hfA
      dsimp only [A'] at hf
      split at hf
      next h =>
        rcases mem_insert.1 hf with rfl | hfA
        · rw [Function.update_self]; exact h.2
        · exact old hfA
      next => exact old hf
    · intro i f hf hcl
      have hcl' : f ∉ M.closure (A i : Set α) :=
        fun h => hcl (M.closure_subset_closure (coe_subset.2 (hAA' i)) h)
      rcases mem_insert.1 hf with rfl | hfP
      · have hiU : i ∈ U₀ := (hmemU i).2 hcl'
        by_cases hil : i ∈ line j
        · dsimp only [R']
          rw [ite_eq_left ⟨hiU, hil⟩]
          exact mem_insert_self _ _
        · refine absurd ?_ hcl
          have hfA' : f ∈ A' i := by
            dsimp only [A']
            rw [ite_eq_left ⟨hiU, hil⟩]
            exact mem_insert_self _ _
          refine M.mem_closure_of_mem' (mem_coe.2 hfA') heE
      · exact hRR' i (hrej i f hfP hcl')
    · intro i
      rw [sum_step (rej i) (fun m => if i ∈ line (lineIndex m) then 1 else 0) (fun m => rfl)]
      simp only [mem_types, ← hj]
      have h1 := hR i
      dsimp only [R']
      by_cases h : i ∈ U₀ ∧ i ∈ line j
      · rw [ite_eq_left h, ite_eq_left h.1, ite_eq_left h.2]
        exact (card_insert_le _ _).trans (Nat.add_le_add_right h1 1)
      · rw [ite_eq_right h]; omega
    · intro i
      rw [sum_step (acc i) (fun m => if i ∈ line (lineIndex m) then 0 else 1) (fun m => rfl)]
      simp only [mem_types, ← hj]
      have h1 := hA i
      dsimp only [A']
      by_cases h : i ∈ U₀ ∧ i ∉ line j
      · rw [ite_eq_left h, ite_eq_left h.1, ite_eq_right h.2,
          card_insert_of_notMem (fun he => heP (hsub i he))]
        omega
      · rw [ite_eq_right h]
        by_cases hiU : i ∈ U₀
        · have hil : i ∈ line j := by_contra fun hil => h ⟨hiU, hil⟩
          rw [ite_eq_left hiU, ite_eq_left hil]; omega
        · rw [ite_eq_right hiU]; omega

/-! ## Matroid facts -/

/-- An independent finite set with as many points as a base is a base. -/
theorem isBase_of_card {M : Matroid α} {k : ℕ} (hk : ∀ B ∈ baseFamily M, B.card = k)
    [Fintype α] {I : Finset α} (hI : M.Indep (I : Set α)) (hc : k ≤ I.card) :
    M.IsBase (I : Set α) := by
  classical
  obtain ⟨B, hB, hIB⟩ := hI.exists_isBase_superset
  have hBf : B.Finite := Set.toFinite B
  have hB' : hBf.toFinset ∈ baseFamily M := by
    show M.IsBase (hBf.toFinset : Set α)
    rwa [hBf.coe_toFinset]
  have hsub : I ⊆ hBf.toFinset := fun x hx => hBf.mem_toFinset.2 (hIB (mem_coe.2 hx))
  have heq : I = hBf.toFinset := eq_of_subset_of_card_le hsub (by rw [hk _ hB']; exact hc)
  rw [heq, hBf.coe_toFinset]
  exact hB

/-- If `τ > t` and `I` is an independent set `d ≥ 1` points short of a base, then at least `t + d`
points of the ground set lie outside the closure of `I`. -/
theorem card_compl_closure [Fintype α] {M : Matroid α} {k t : ℕ}
    (hk : ∀ B ∈ baseFamily M, B.card = k) (ht : ¬ Nine.Coverable (baseFamily M) t)
    {I : Finset α} (hI : M.Indep (I : Set α)) (hlt : I.card < k)
    (W : Finset α) (hW : ∀ e ∈ M.E, e ∉ M.closure (I : Set α) → e ∈ W) :
    t + (k - I.card) ≤ W.card := by
  classical
  obtain ⟨B, hB, hIB⟩ := hI.exists_isBase_superset
  have hBf : B.Finite := Set.toFinite B
  set Bf := hBf.toFinset with hBfdef
  have hBco : (Bf : Set α) = B := hBf.coe_toFinset
  have hBfam : Bf ∈ baseFamily M := by
    show M.IsBase (Bf : Set α)
    rwa [hBco]
  have hIBf : I ⊆ Bf := fun x hx => hBf.mem_toFinset.2 (hIB (mem_coe.2 hx))
  have hJcard : (Bf \ I).card = k - I.card := by
    rw [card_sdiff_of_subset hIBf, hk _ hBfam]
  obtain ⟨J, hJsub, hJc⟩ := exists_subset_card_eq (s := Bf \ I) (n := k - I.card - 1) (by omega)
  have hIJsub : I ∪ J ⊆ Bf := union_subset hIBf (hJsub.trans sdiff_subset)
  have hIJ : M.Indep ((I ∪ J : Finset α) : Set α) :=
    hB.indep.subset (hBco ▸ coe_subset.2 hIJsub)
  have hdisj : Disjoint I J := disjoint_sdiff.mono_right hJsub
  have hIJcard : (I ∪ J).card = k - 1 := by
    rw [card_union_of_disjoint hdisj, hJc]; omega
  -- the complement of the hyperplane spanned by `I ∪ J`
  set H : Set α := M.closure ((I ∪ J : Finset α) : Set α) with hH
  set C : Finset α := univ.filter (fun e => e ∈ M.E ∧ e ∉ H) with hC
  have hCmem : ∀ e, e ∈ C ↔ e ∈ M.E ∧ e ∉ H := by
    intro e; simp [hC]
  have hCcard : t < C.card := by
    by_contra hle
    refine ht ⟨C, by omega, fun B' hB' => ?_⟩
    by_contra hne
    have hB'base : M.IsBase (B' : Set α) := hB'
    have hB'H : (B' : Set α) ⊆ H := by
      intro x hx
      by_contra hxH
      exact hne ⟨x, mem_inter.2 ⟨mem_coe.1 hx, (hCmem x).2 ⟨hB'base.subset_ground hx, hxH⟩⟩⟩
    have hspan : M.E ⊆ H := by
      rw [← hB'base.closure_eq]
      exact M.closure_subset_closure_of_subset_closure hB'H
    have hbase : M.IsBase ((I ∪ J : Finset α) : Set α) :=
      hIJ.isBase_of_ground_subset_closure hspan
    have hfam : I ∪ J ∈ baseFamily M := hbase
    have := hk _ hfam
    omega
  have hCJ : Disjoint C J := by
    rw [disjoint_left]
    intro x hxC hxJ
    refine ((hCmem x).1 hxC).2 (M.mem_closure_of_mem' ?_ ((hCmem x).1 hxC).1)
    exact mem_coe.2 (mem_union_right _ hxJ)
  have hsub : C ∪ J ⊆ W := by
    intro x hx
    rcases mem_union.1 hx with hxC | hxJ
    · refine hW x ((hCmem x).1 hxC).1 fun h => ((hCmem x).1 hxC).2 ?_
      exact M.closure_subset_closure (coe_subset.2 subset_union_left) h
    · have hxI : x ∉ I := (mem_sdiff.1 (hJsub hxJ)).2
      have hxB : x ∈ Bf := (mem_sdiff.1 (hJsub hxJ)).1
      have hxE : x ∈ M.E := hB.subset_ground (hBco ▸ mem_coe.2 hxB)
      refine hW x hxE ((hI.notMem_closure_iff_of_notMem (mt mem_coe.1 hxI) hxE).2 ?_)
      refine hB.indep.subset ?_
      rw [← coe_insert, ← hBco]
      exact coe_subset.2 (insert_subset hxB hIBf)
  have := card_le_card hsub
  rw [card_union_of_disjoint hCJ, hJc] at this
  omega

/-! ## The theorem -/

theorem matroid_bound : Matroidal.MatroidBound.{u} 576 := by
  intro α _ _ M k hk h72
  classical
  refine ⟨(3 * k + 576) / 4, by omega, ?_⟩
  by_contra ht
  have hEf : M.E.Finite := Set.toFinite _
  have hE : (hEf.toFinset : Set α) = M.E := hEf.coe_toFinset
  obtain ⟨A, R, n, c, hind, -, hcol, hrej, hR, hA⟩ := greedy M hEf.toFinset hE.le
  have hbase : ∀ i, A i ∈ baseFamily M := by
    intro i
    show M.IsBase (A i : Set α)
    refine isBase_of_card hk (hind i) ?_
    by_contra hlt
    have h1 := card_compl_closure hk ht (hind i) (by omega) (R i)
      (fun e he hcl => hrej i e (hEf.mem_toFinset.2 he) hcl)
    have h2 : 4 * (R i).card ≤ 3 * (A i).card + 576 :=
      calc 4 * (R i).card ≤ 4 * ∑ U ∈ types i, rej i (n U) := Nat.mul_le_mul_left 4 (hR i)
        _ = ∑ U ∈ types i, 4 * rej i (n U) := mul_sum _ _ _
        _ ≤ ∑ U ∈ types i, (3 * acc i (n U) + 9) := sum_le_sum fun U _ => balance i (n U)
        _ = 3 * ∑ U ∈ types i, acc i (n U) + 576 := by
          rw [sum_add_distrib, ← mul_sum, sum_const, card_types]
          rfl
        _ ≤ 3 * (A i).card + 576 := by have := hA i; omega
    omega
  -- the seven bases have no transversal of size two
  obtain ⟨S, hS, hhit⟩ := h72 A hbase
  have hit : ∀ i, ∃ x ∈ S, i ∉ line (c x) := by
    intro i
    obtain ⟨x, hx⟩ := hhit (A i) ⟨i, rfl⟩
    obtain ⟨hxA, hxS⟩ := mem_inter.1 hx
    exact ⟨x, hxS, hcol i x hxA⟩
  obtain ⟨x, hxS, -⟩ := hit 0
  have hrest : (S.erase x).card ≤ 1 := by
    rw [card_erase_of_mem hxS]; omega
  have hpair : ∃ y, ∀ z ∈ S, z = x ∨ z = y := by
    rcases (S.erase x).eq_empty_or_nonempty with h0 | ⟨y, hy⟩
    · refine ⟨x, fun z hz => Or.inl (by_contra fun hzx => ?_)⟩
      have : z ∈ S.erase x := mem_erase.2 ⟨hzx, hz⟩
      simp [h0] at this
    · refine ⟨y, fun z hz => ?_⟩
      by_cases hzx : z = x
      · exact Or.inl hzx
      · exact Or.inr (card_le_one.1 hrest z (mem_erase.2 ⟨hzx, hz⟩) y hy)
  obtain ⟨y, hy⟩ := hpair
  obtain ⟨i, hix, hiy⟩ := line_meet (c x) (c y)
  obtain ⟨z, hzS, hz⟩ := hit i
  rcases hy z hzS with rfl | rfl
  · exact hz hix
  · exact hz hiy

end Matroidal
