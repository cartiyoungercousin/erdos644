import Parity.Statement
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Base packing: three disjoint bases of a vector family

Edmonds / Nash-Williams for three copies of a linear matroid. Take three disjoint independent
sets of maximum total size. A *move* puts an uncovered element `x` into one of the sets in place
of an element `y`, keeping independence; it does not change the total size. Let `S` consist of
the elements that are uncovered after some sequence of moves. Then each of the three sets meets
`S` in a spanning set of `S`, and counting `Y \ S` contradicts Edmonds' condition unless all
three sets are bases. No shortest augmenting path is needed, since every move is carried out.
-/

namespace Parity

open Submodule

variable {K : Type*} [Field K] {α W : Type*} [AddCommGroup W] [Module K W] {v : α → W}

theorem finiteDimensional_span_image (S : Finset α) :
    FiniteDimensional K (span K (v '' (S : Set α))) :=
  FiniteDimensional.span_of_finite K (S.finite_toSet.image v)

theorem rk_le_of_subset_span {S T : Finset α} (h : v '' (S : Set α) ⊆ span K (v '' (T : Set α))) :
    rk K v S ≤ rk K v T := by
  have := finiteDimensional_span_image (K := K) (v := v) T
  exact Submodule.finrank_mono (span_le.2 h)

theorem rk_mono {S T : Finset α} (h : S ⊆ T) : rk K v S ≤ rk K v T :=
  rk_le_of_subset_span ((Set.image_mono (Finset.coe_subset.2 h)).trans subset_span)

theorem rk_eq_card {S : Finset α} (h : LinearIndepOn K v (S : Set α)) : rk K v S = S.card := by
  have h' := finrank_span_eq_card h.linearIndependent
  rw [← Set.image_eq_range] at h'
  simpa [rk] using h'

/-- If `v x` is spanned by an independent set `B`, it is spanned by the elements of `B` that
cannot be dropped, that is, by its fundamental circuit. -/
theorem mem_span_circuit [DecidableEq α] {B C : Finset α} {x : α}
    (hB : LinearIndepOn K v (B : Set α)) (hx : v x ∈ span K (v '' (B : Set α)))
    (hC : ∀ y ∈ B, v x ∉ span K (v '' (B.erase y : Set α)) → y ∈ C) :
    v x ∈ span K (v '' (C : Set α)) := by
  obtain ⟨l, hl, hlx⟩ := (Finsupp.mem_span_image_iff_linearCombination K).1 hx
  rw [Finsupp.mem_supported] at hl
  refine (Finsupp.mem_span_image_iff_linearCombination K).2 ⟨l, ?_, hlx⟩
  rw [Finsupp.mem_supported]
  intro y hy
  have hyB : y ∈ B := hl hy
  refine hC y hyB fun hmem => ?_
  obtain ⟨m, hm, hmx⟩ := (Finsupp.mem_span_image_iff_linearCombination K).1 hmem
  rw [Finsupp.mem_supported] at hm
  have hmB : m ∈ Finsupp.supported K K (B : Set α) :=
    (Finsupp.mem_supported K m).2 (hm.trans (Finset.coe_subset.2 (Finset.erase_subset y B)))
  have hlm : l = m :=
    linearIndepOn_iffₛ.1 hB l ((Finsupp.mem_supported K l).2 hl) m hmB (hlx.trans hmx.symm)
  subst hlm
  exact Finset.notMem_erase y B (hm hy)

/-- Three disjoint independent subsets of `Y`. -/
structure Packing (K : Type*) [Field K] {α W : Type*} [AddCommGroup W] [Module K W]
    (v : α → W) (Y : Finset α) (B : Fin 3 → Finset α) : Prop where
  sub : ∀ i, B i ⊆ Y
  disj : ∀ i j, i ≠ j → Disjoint (B i) (B j)
  indep : ∀ i, LinearIndepOn K v (B i : Set α)

/-- Replacing one set of a packing by another one that avoids the other two. -/
theorem Packing.update {Y A : Finset α} {B : Fin 3 → Finset α} (h : Packing K v Y B) (i : Fin 3)
    (hAY : A ⊆ Y) (hA : LinearIndepOn K v (A : Set α))
    (hdisj : ∀ j, j ≠ i → Disjoint A (B j)) : Packing K v Y (Function.update B i A) := by
  refine ⟨fun j => ?_, fun j k hjk => ?_, fun j => ?_⟩
  · rcases eq_or_ne j i with rfl | hj
    · simpa using hAY
    · simpa [hj] using h.sub j
  · rcases eq_or_ne j i with rfl | hj
    · simpa [hjk.symm] using hdisj k hjk.symm
    · rcases eq_or_ne k i with rfl | hk
      · simpa [hj] using (hdisj j hj).symm
      · simpa [hj, hk] using h.disj j k hjk
  · rcases eq_or_ne j i with rfl | hj
    · simpa using hA
    · simpa [hj] using h.indep j

theorem sum_card_update (B : Fin 3 → Finset α) (i : Fin 3) (A : Finset α) :
    ∑ j, (Function.update B i A j).card + (B i).card = ∑ j, (B j).card + A.card := by
  have h1 : ∑ j, (Function.update B i A j).card
      = A.card + ∑ j ∈ Finset.univ.erase i, (B j).card := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    exact Finset.sum_congr rfl fun j hj => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have h2 := Finset.add_sum_erase Finset.univ (fun j => (B j).card) (Finset.mem_univ i)
  omega

/-- One exchange: the uncovered `x` enters the `i`-th set and `y` leaves it. -/
def Move (K : Type*) [Field K] {α W : Type*} [DecidableEq α] [AddCommGroup W] [Module K W]
    (v : α → W) (Y : Finset α) (B B' : Fin 3 → Finset α) : Prop :=
  ∃ i x y, x ∈ Y ∧ (∀ j, x ∉ B j) ∧ y ∈ B i ∧ v x ∉ span K (v '' ((B i).erase y : Set α)) ∧
    B' = Function.update B i (insert x ((B i).erase y))

theorem Packing.move [DecidableEq α] {Y : Finset α} {B B' : Fin 3 → Finset α}
    (h : Packing K v Y B) (hm : Move K v Y B B') :
    Packing K v Y B' ∧ ∑ j, (B' j).card = ∑ j, (B j).card := by
  obtain ⟨i, x, y, hxY, hx, hy, hspan, rfl⟩ := hm
  have hxe : x ∉ (B i).erase y := fun hc => hx i (Finset.mem_of_mem_erase hc)
  constructor
  · refine h.update i ?_ ?_ fun j hj => ?_
    · exact Finset.insert_subset hxY ((Finset.erase_subset _ _).trans (h.sub i))
    · rw [Finset.coe_insert, linearIndepOn_insert (Finset.mem_coe.not.2 hxe)]
      exact ⟨(h.indep i).mono (Finset.coe_subset.2 (Finset.erase_subset _ _)), hspan⟩
    · rw [Finset.disjoint_insert_left]
      exact ⟨hx j, (h.disj i j hj.symm).mono_left (Finset.erase_subset _ _)⟩
  · have hs := sum_card_update B i (insert x ((B i).erase y))
    rw [Finset.card_insert_of_notMem hxe, Finset.card_erase_add_one hy] at hs
    omega

theorem three_bases (K : Type*) [Field K] {α W : Type*} [DecidableEq α] [AddCommGroup W]
    [Module K W] (v : α → W) : ThreeBases K v := by
  classical
  intro Y hY
  -- a packing of maximum total size
  obtain ⟨B, hB, hmax⟩ : ∃ B, Packing K v Y B ∧
      ∀ B', Packing K v Y B' → ∑ j, (B' j).card ≤ ∑ j, (B j).card := by
    have mem : ∀ B : Fin 3 → Finset α, Packing K v Y B →
        B ∈ (Fintype.piFinset fun _ : Fin 3 => Y.powerset).filter (Packing K v Y) :=
      fun B h => Finset.mem_filter.2
        ⟨Fintype.mem_piFinset.2 fun i => Finset.mem_powerset.2 (h.sub i), h⟩
    have h0 : Packing K v Y (fun _ => ∅) :=
      ⟨fun _ => Finset.empty_subset _, fun _ _ _ => Finset.disjoint_empty_left _,
        fun _ => by simp⟩
    obtain ⟨B, hB, hmax⟩ := Finset.exists_max_image _ (fun B => ∑ j, (B j).card) ⟨_, mem _ h0⟩
    exact ⟨B, (Finset.mem_filter.1 hB).2, fun B' h => hmax B' (mem B' h)⟩
  -- the states reachable by moves
  have reach : ∀ T, Relation.ReflTransGen (Move K v Y) B T →
      Packing K v Y T ∧ ∑ j, (T j).card = ∑ j, (B j).card := by
    intro T hT
    induction hT with
    | refl => exact ⟨hB, rfl⟩
    | tail _ hm ih =>
      have := ih.1.move hm
      exact ⟨this.1, this.2.trans ih.2⟩
  set S : Finset α := Y.filter fun x =>
    ∃ T, Relation.ReflTransGen (Move K v Y) B T ∧ ∀ j, x ∉ T j with hS
  have hSY : S ⊆ Y := Finset.filter_subset _ _
  -- an element uncovered in a reachable state is spanned by each set, inside `S`
  have key : ∀ T, Relation.ReflTransGen (Move K v Y) B T → ∀ x ∈ Y, (∀ j, x ∉ T j) →
      ∀ i, v x ∈ span K (v '' ((T i).filter (· ∈ S) : Set α)) := by
    intro T hT x hxY hx i
    obtain ⟨hP, hsum⟩ := reach T hT
    have hspan : v x ∈ span K (v '' (T i : Set α)) := by
      by_contra hc
      have hP' : Packing K v Y (Function.update T i (insert x (T i))) := by
        refine hP.update i (Finset.insert_subset hxY (hP.sub i)) ?_ fun j hj => ?_
        · rw [Finset.coe_insert, linearIndepOn_insert (Finset.mem_coe.not.2 (hx i))]
          exact ⟨hP.indep i, hc⟩
        · rw [Finset.disjoint_insert_left]
          exact ⟨hx j, hP.disj i j hj.symm⟩
      have h1 := hmax _ hP'
      have h2 := sum_card_update T i (insert x (T i))
      rw [Finset.card_insert_of_notMem (hx i)] at h2
      omega
    refine mem_span_circuit (hP.indep i) hspan fun y hy hny => ?_
    have hm : Move K v Y T (Function.update T i (insert x ((T i).erase y))) :=
      ⟨i, x, y, hxY, hx, hy, hny, rfl⟩
    refine Finset.mem_filter.2 ⟨hy, Finset.mem_filter.2 ⟨hP.sub i hy, _, hT.tail hm, fun j => ?_⟩⟩
    rcases eq_or_ne j i with rfl | hj
    · have hyx : y ≠ x := fun h => hx j (h ▸ hy)
      simp [hyx]
    · rw [Function.update_of_ne hj]
      exact Finset.disjoint_left.1 (hP.disj i j hj.symm) hy
  -- the span of each set inside `S` never grows
  have inv : ∀ T, Relation.ReflTransGen (Move K v Y) B T → ∀ i,
      span K (v '' ((T i).filter (· ∈ S) : Set α))
        ≤ span K (v '' ((B i).filter (· ∈ S) : Set α)) := by
    intro T hT
    induction hT with
    | refl => exact fun _ => le_rfl
    | @tail T T' hT hm ih =>
      intro k
      refine le_trans (span_le.2 ?_) (ih k)
      obtain ⟨i, x, y, hxY, hx, hy, hny, rfl⟩ := hm
      rcases eq_or_ne k i with rfl | hk
      · rintro _ ⟨z, hz, rfl⟩
        rw [Function.update_self, Finset.mem_coe, Finset.mem_filter, Finset.mem_insert] at hz
        obtain ⟨rfl | hz, hzS⟩ := hz
        · exact key T hT z hxY hx k
        · exact subset_span ⟨z, Finset.mem_filter.2 ⟨Finset.mem_of_mem_erase hz, hzS⟩, rfl⟩
      · rw [Function.update_of_ne hk]
        exact subset_span
  have hrk : ∀ i, rk K v S ≤ ((B i).filter (· ∈ S)).card := by
    intro i
    rw [← rk_eq_card (K := K) (v := v) (S := (B i).filter (· ∈ S))
      ((hB.indep i).mono (Finset.coe_subset.2 (Finset.filter_subset _ _)))]
    refine rk_le_of_subset_span ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨hxY, T, hT, hxT⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hx)
    exact inv T hT i (key T hT x hxY hxT i)
  -- counting
  have hcard : ∀ i, (B i).card ≤ rk K v Y := fun i => by
    rw [← rk_eq_card (hB.indep i)]
    exact rk_mono (hB.sub i)
  have hout : (Y \ S).card ≤ ∑ i, ((B i).filter (· ∉ S)).card := by
    refine le_trans (Finset.card_le_card fun x hx => ?_) Finset.card_biUnion_le
    obtain ⟨hxY, hxS⟩ := Finset.mem_sdiff.1 hx
    have : ∃ i, x ∈ B i := by
      by_contra hc
      exact hxS (Finset.mem_filter.2 ⟨hxY, B, .refl, not_exists.1 hc⟩)
    obtain ⟨i, hi⟩ := this
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, Finset.mem_filter.2 ⟨hi, hxS⟩⟩
  have hfull : ∀ i, (B i).card = rk K v Y := by
    by_contra hc
    obtain ⟨i₀, hi₀⟩ := not_forall.1 hc
    have h1 := hY S hSY
    have h2 := rk_mono (K := K) (v := v) hSY
    have hsplit : ∀ i, ((B i).filter (· ∈ S)).card + ((B i).filter (· ∉ S)).card = (B i).card :=
      fun i => Finset.card_filter_add_card_filter_not _
    simp only [Fin.sum_univ_three] at hout
    have a0 := hrk 0
    have a1 := hrk 1
    have a2 := hrk 2
    have s0 := hsplit 0
    have s1 := hsplit 1
    have s2 := hsplit 2
    have c0 := hcard 0
    have c1 := hcard 1
    have c2 := hcard 2
    have : (B 0).card < rk K v Y ∨ (B 1).card < rk K v Y ∨ (B 2).card < rk K v Y := by
      have := lt_of_le_of_ne (hcard i₀) hi₀
      fin_cases i₀
      · exact Or.inl this
      · exact Or.inr (Or.inl this)
      · exact Or.inr (Or.inr this)
    omega
  exact ⟨B, hB.sub, hB.disj, fun i => ⟨hfull i, (rk_eq_card (hB.indep i)).trans (hfull i)⟩⟩

end Parity
