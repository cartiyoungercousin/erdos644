import Six.Lemma4
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Tools: covers by explicit sets, free points, and cardinal inequalities checked point by point

Part of a formalisation of the bound `τ ≤ ⌈5k/6⌉ + 1` of L. López Sanz (project direction) and OpenAI Codex
(mathematics), "A 5/6 bound for uniform families with property (7,2)", repository
`llopez-s/erdos-644-adaptive`, folder `sixth`.  The Lean text is ours.
-/

namespace Six

open Finset

variable {α : Type*} [DecidableEq α] {Γ : Ctx α}

/-! ## linear inequalities between cardinals, checked at every point -/

/-- indicator -/
def ind (S : Finset α) (x : α) : ℕ := if x ∈ S then 1 else 0

theorem list_card (L : List (Finset α)) (Ω : Finset α) (h : ∀ S ∈ L, S ⊆ Ω) :
    (L.map card).sum = ∑ x ∈ Ω, (L.map fun S => ind S x).sum := by
  induction L with
  | nil => simp
  | cons S L ih =>
    simp only [List.map_cons, List.sum_cons, sum_add_distrib]
    rw [ih fun T hT => h T (List.mem_cons_of_mem _ hT)]
    congr 1
    unfold ind
    rw [sum_ite_mem, inter_eq_right.2 (h S List.mem_cons_self)]
    simp

/-- an inequality between sums of cardinals that holds at every point -/
theorem pw (L R : List (Finset α))
    (h : ∀ x, (L.map fun S => ind S x).sum ≤ (R.map fun S => ind S x).sum) :
    (L.map card).sum ≤ (R.map card).sum := by
  have key : ∃ Ω : Finset α, ∀ S ∈ L ++ R, S ⊆ Ω := by
    refine ⟨(L ++ R).foldr (· ∪ ·) ∅, ?_⟩
    induction (L ++ R) with
    | nil => simp
    | cons S L ih =>
      intro T hT
      rcases List.mem_cons.1 hT with rfl | hT
      · exact subset_union_left
      · exact (ih T hT).trans subset_union_right
  obtain ⟨Ω, hΩ⟩ := key
  rw [list_card L Ω fun S hS => hΩ S (List.mem_append_left _ hS),
    list_card R Ω fun S hS => hΩ S (List.mem_append_right _ hS)]
  exact sum_le_sum fun x _ => h x

/-! ## covers by explicit sets -/

theorem Ctx.cover (Γ : Ctx α) (As Bs : List (Finset α)) (hlen : As.length + Bs.length ≤ 7)
    (hne : As ≠ []) (hA : ∀ A ∈ As, A ∈ Γ.H) (hB : ∀ B ∈ Bs, B.card ≤ Γ.M)
    (hc : ∀ x y, (∀ A ∈ As, x ∈ A ∨ y ∈ A) → ∃ B ∈ Bs, x ∈ B ∧ y ∈ B) : False := by
  obtain ⟨Ds, hD⟩ : ∃ Ds : List (Finset α), Ds.length = Bs.length ∧ (∀ D ∈ Ds, D ∈ Γ.H) ∧
      ∀ B ∈ Bs, ∃ D ∈ Ds, ∀ x ∈ D, x ∉ B := by
    clear hc hlen
    induction Bs with
    | nil => exact ⟨[], by simp⟩
    | cons B Bs ih =>
      obtain ⟨Ds, h1, h2, h3⟩ := ih fun C hC => hB C (List.mem_cons_of_mem _ hC)
      obtain ⟨D, hD, h⟩ := Γ.hav B (hB B List.mem_cons_self)
      refine ⟨D :: Ds, by simp [h1], ?_, ?_⟩
      · intro E hE
        rcases List.mem_cons.1 hE with rfl | hE
        · exact hD
        · exact h2 E hE
      · intro C hC
        rcases List.mem_cons.1 hC with rfl | hC
        · exact ⟨D, List.mem_cons_self, h⟩
        · obtain ⟨F, hF, h'⟩ := h3 C hC
          exact ⟨F, List.mem_cons_of_mem _ hF, h'⟩
  obtain ⟨l1, l2, l3⟩ := hD
  match As, hne with
  | A :: As, _ =>
    obtain ⟨x, y, h1, h2⟩ := Γ.hp.pair A (As ++ Ds)
      (by simp only [List.length_append, List.length_cons] at *; omega)
      (hA A List.mem_cons_self) (fun E hE => by
        rcases List.mem_append.1 hE with h | h
        · exact hA E (List.mem_cons_of_mem _ h)
        · exact l2 E h)
    obtain ⟨B, hB, hx, hy⟩ := hc x y fun E hE => by
      rcases List.mem_cons.1 hE with rfl | hE
      · exact h1
      · exact h2 E (List.mem_append_left _ hE)
    obtain ⟨D, hD, h⟩ := l3 B hB
    rcases h2 D (List.mem_append_right _ hD) with h' | h'
    · exact h x h' hx
    · exact h y h' hy

/-- two blocks and points `F` that may go to either -/
theorem Ctx.cover2 (Γ : Ctx α) (As : List (Finset α)) (P Q F : Finset α) (hlen : As.length ≤ 5)
    (hne : As ≠ []) (hA : ∀ A ∈ As, A ∈ Γ.H) (hP : P.card ≤ Γ.M) (hQ : Q.card ≤ Γ.M)
    (ht : P.card + Q.card + F.card ≤ 2 * Γ.M)
    (hc : ∀ x y, (∀ A ∈ As, x ∈ A ∨ y ∈ A) → (x ∈ P ∧ y ∈ P) ∨ (x ∈ Q ∧ y ∈ Q) ∨
      (x ∈ F ∧ y ∈ P ∧ y ∈ Q) ∨ (y ∈ F ∧ x ∈ P ∧ x ∈ Q)) : False := by
  obtain ⟨F1, h1, c1⟩ := exists_subset_card_eq (s := F) (n := min F.card (Γ.M - P.card))
    (Nat.min_le_left _ _)
  have c2 := card_sdiff_add_card_eq_card h1
  refine Γ.cover As [P ∪ F1, Q ∪ (F \ F1)] (by simp; omega) hne hA (fun B hB => ?_)
    (fun x y h => ?_)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    have u1 := card_union_le P F1
    have u2 := card_union_le Q (F \ F1)
    rcases hB with rfl | rfl <;> omega
  · have := hc x y h
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      mem_union, mem_sdiff]
    tauto

/-- three blocks, points `F` that may go to the first two, and points `G` that may go anywhere -/
theorem Ctx.cover3 (Γ : Ctx α) (As : List (Finset α)) (P Q R F G : Finset α)
    (hlen : As.length ≤ 4) (hne : As ≠ []) (hA : ∀ A ∈ As, A ∈ Γ.H)
    (hP : P.card ≤ Γ.M) (hQ : Q.card ≤ Γ.M) (hR : R.card ≤ Γ.M)
    (hs : P.card + Q.card + F.card ≤ 2 * Γ.M)
    (ht : P.card + Q.card + R.card + F.card + G.card ≤ 3 * Γ.M)
    (hc : ∀ x y, (∀ A ∈ As, x ∈ A ∨ y ∈ A) → (x ∈ P ∧ y ∈ P) ∨ (x ∈ Q ∧ y ∈ Q) ∨
      (x ∈ R ∧ y ∈ R) ∨ (x ∈ F ∧ y ∈ P ∧ y ∈ Q) ∨ (y ∈ F ∧ x ∈ P ∧ x ∈ Q) ∨
      (x ∈ G ∧ y ∈ P ∧ y ∈ Q ∧ y ∈ R) ∨ (y ∈ G ∧ x ∈ P ∧ x ∈ Q ∧ x ∈ R)) : False := by
  obtain ⟨F1, h1, c1⟩ := exists_subset_card_eq (s := F) (n := min F.card (Γ.M - P.card))
    (Nat.min_le_left _ _)
  have c2 := card_sdiff_add_card_eq_card h1
  obtain ⟨G1, h3, c3⟩ := exists_subset_card_eq (s := G)
    (n := min G.card (Γ.M - P.card - F1.card)) (Nat.min_le_left _ _)
  have c4 := card_sdiff_add_card_eq_card h3
  obtain ⟨G2, h5, c5⟩ := exists_subset_card_eq (s := G \ G1)
    (n := min (G \ G1).card (Γ.M - Q.card - (F \ F1).card)) (Nat.min_le_left _ _)
  have c6 := card_sdiff_add_card_eq_card h5
  refine Γ.cover As [P ∪ F1 ∪ G1, Q ∪ (F \ F1) ∪ G2, R ∪ ((G \ G1) \ G2)] (by simp; omega) hne hA
    (fun B hB => ?_) (fun x y h => ?_)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    have u1 := card_union_le P F1
    have u2 := card_union_le (P ∪ F1) G1
    have u3 := card_union_le Q (F \ F1)
    have u4 := card_union_le (Q ∪ (F \ F1)) G2
    have u5 := card_union_le R ((G \ G1) \ G2)
    rcases hB with rfl | rfl | rfl <;> omega
  · have := hc x y h
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      mem_union, mem_sdiff]
    clear hc h hs ht hP hQ hR c1 c2 c3 c4 c5 c6 h1 h3 h5
    rcases this with h | h | h | h | h | h | h
    · tauto
    · tauto
    · tauto
    · by_cases x ∈ F1 <;> tauto
    · by_cases y ∈ F1 <;> tauto
    · by_cases x ∈ G1 <;> by_cases x ∈ G2 <;> tauto
    · by_cases y ∈ G1 <;> by_cases y ∈ G2 <;> tauto

/-- choose `n` points of `X`, taking those of `Y` first -/
theorem prio (X Y : Finset α) (n : ℕ) (hY : Y ⊆ X) (hn : n ≤ X.card) :
    ∃ S ⊆ X, S.card = n ∧ (Y ⊆ S ∨ S ⊆ Y) := by
  rcases le_total Y.card n with h | h
  · obtain ⟨S, h1, h2, h3⟩ := exists_subsuperset_card_eq hY h hn
    exact ⟨S, h2, h3, Or.inl h1⟩
  · obtain ⟨S, h1, h2⟩ := exists_subset_card_eq (s := Y) (n := n) h
    exact ⟨S, h1.trans hY, h2, Or.inr h1⟩

/-- what `prio` gives for a reply -/
theorem prio_avoid {X Y S W : Finset α} (hY : Y ⊆ X) (hSX : S ⊆ X) (h : Y ⊆ S ∨ S ⊆ Y)
    (hav : ∀ x ∈ W, x ∉ S) :
    (X ∩ W).card + S.card ≤ X.card ∧ ((Y ∩ W).card = 0 ∨ (Y ∩ W).card + S.card ≤ Y.card) := by
  refine ⟨card_avoid hSX hav, ?_⟩
  rcases h with h | h
  · left
    rw [card_eq_zero]
    refine eq_empty_of_forall_notMem fun x hx => ?_
    rw [mem_inter] at hx
    exact hav x hx.2 (h hx.1)
  · exact Or.inr (card_avoid h hav)

/-- `pw` with the memberships written out -/
macro "pws" : tactic => `(tactic| (
  intro xx
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ind, Finset.mem_union, Finset.mem_inter,
    Finset.mem_sdiff]
  grind))

example (A B : Finset α) : (A ∪ B).card + (A ∩ B).card ≤ A.card + B.card := by
  have := pw [A ∪ B, A ∩ B] [A, B] (by pws)
  simpa using this

end Six
