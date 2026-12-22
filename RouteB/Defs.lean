import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Push
import Mathlib.Tactic.ByContra

/-!
# Definitions, and the few framework lemmas used here

The four definitions, and the lemmas of this file, are copied from the `Lean644` library
(`Defs.lean`, `Framework.lean`, `Triple.lean`) so that this folder stands on its own.

* `CoverableBy F t` means `τ(F) ≤ t`.
* `HasPropertyAtMost F 7 2` means: every subfamily with at most seven members has a transversal
  of at most two points. This is "`F` is a `(7,2)`-family".
-/

namespace Erdos644

variable {α : Type*} [DecidableEq α]

/-- `T` meets every member of `F`. -/
def IsTransversal (F : Finset (Finset α)) (T : Finset α) : Prop :=
  ∀ A ∈ F, (A ∩ T).Nonempty

/-- `τ(F) ≤ t`: some set of at most `t` points meets every member of `F`. -/
def CoverableBy (F : Finset (Finset α)) (t : ℕ) : Prop :=
  ∃ T : Finset α, T.card ≤ t ∧ IsTransversal F T

/-- Every subfamily of `F` with at most `p` members has a transversal of size at most `t`. -/
def HasPropertyAtMost (F : Finset (Finset α)) (p t : ℕ) : Prop :=
  ∀ G ⊆ F, G.card ≤ p → CoverableBy G t

/-- All members of `F` have exactly `r` elements. -/
def IsUniform (F : Finset (Finset α)) (r : ℕ) : Prop :=
  ∀ A ∈ F, A.card = r

theorem coverableBy_two_iff {F : Finset (Finset α)} (hF : F.Nonempty) :
    CoverableBy F 2 ↔ ∃ x y : α, ∀ A ∈ F, x ∈ A ∨ y ∈ A := by
  constructor
  · rintro ⟨T, hT, htr⟩
    obtain ⟨A₀, hA₀⟩ := hF
    obtain ⟨z, hz⟩ := htr A₀ hA₀
    have hzT : z ∈ T := (Finset.mem_inter.1 hz).2
    have hpos : 0 < T.card := Finset.card_pos.2 ⟨z, hzT⟩
    have h12 : T.card = 1 ∨ T.card = 2 := by omega
    rcases h12 with h | h
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 h
      refine ⟨a, a, fun A hA => ?_⟩
      obtain ⟨w, hw⟩ := htr A hA
      simp only [Finset.mem_inter, Finset.mem_singleton] at hw
      exact Or.inl (hw.2 ▸ hw.1)
    · obtain ⟨a, b, -, rfl⟩ := Finset.card_eq_two.1 h
      refine ⟨a, b, fun A hA => ?_⟩
      obtain ⟨w, hw⟩ := htr A hA
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with ⟨hwA, rfl | rfl⟩
      · exact Or.inl hwA
      · exact Or.inr hwA
  · rintro ⟨x, y, h⟩
    refine ⟨{x, y}, Finset.card_le_two, fun A hA => ?_⟩
    rcases h A hA with hx | hy
    · exact ⟨x, by simp [hx]⟩
    · exact ⟨y, by simp [hy]⟩

/-- If `H` cannot be covered by `T` points, every set of at most `T` points misses some edge. -/
theorem exists_response {H : Finset (Finset α)} {T : ℕ} (hτ : ¬ CoverableBy H T)
    {d : Finset α} (hd : d.card ≤ T) : ∃ B ∈ H, Disjoint B d := by
  by_contra h
  push Not at h
  exact hτ ⟨d, hd, fun A hA => Finset.not_disjoint_iff_nonempty_inter.1 (h A hA)⟩

/-- **Request-cover principle.** -/
theorem request_cover {H : Finset (Finset α)} (hprop : HasPropertyAtMost H 7 2)
    {E D : Finset (Finset α)} (hEH : E ⊆ H) (hEne : E.Nonempty)
    (hcard : E.card + D.card ≤ 7)
    (hresp : ∀ d ∈ D, ∃ B ∈ H, Disjoint B d)
    (hcov : ∀ x y : α, (∀ A ∈ E, x ∈ A ∨ y ∈ A) → ∃ d ∈ D, x ∈ d ∧ y ∈ d) : False := by
  classical
  choose resp hrespH hrespD using hresp
  set G := E ∪ D.attach.image (fun d => resp d.1 d.2) with hG
  have hGH : G ⊆ H := by
    intro B hB
    rcases Finset.mem_union.1 hB with hB | hB
    · exact hEH hB
    · obtain ⟨d, -, rfl⟩ := Finset.mem_image.1 hB
      exact hrespH d.1 d.2
  have hGcard : G.card ≤ 7 := by
    have h1 := Finset.card_union_le E (D.attach.image (fun d => resp d.1 d.2))
    have h2 : (D.attach.image (fun d => resp d.1 d.2)).card ≤ D.card := by
      simpa using Finset.card_image_le (s := D.attach) (f := fun d => resp d.1 d.2)
    rw [hG]; omega
  have hGne : G.Nonempty := hEne.mono Finset.subset_union_left
  obtain ⟨x, y, hxy⟩ := (coverableBy_two_iff hGne).1 (hprop G hGH hGcard)
  obtain ⟨d, hd, hxd, hyd⟩ :=
    hcov x y (fun A hA => hxy A (Finset.mem_union_left _ hA))
  have hmem : resp d hd ∈ G :=
    Finset.mem_union_right _ (Finset.mem_image.2 ⟨⟨d, hd⟩, Finset.mem_attach _ _, rfl⟩)
  rcases hxy _ hmem with h | h
  · exact Finset.disjoint_left.1 (hrespD d hd) h hxd
  · exact Finset.disjoint_left.1 (hrespD d hd) h hyd

/-- Good triple: empty common intersection (a "pencil"). -/
def IsGoodTriple (E F G : Finset α) : Prop := E ∩ F ∩ G = ∅

theorem IsGoodTriple.not_mem {E F G : Finset α} (h : IsGoodTriple E F G) (x : α) :
    ¬ (x ∈ E ∧ x ∈ F ∧ x ∈ G) := by
  intro ⟨h1, h2, h3⟩
  have : x ∈ E ∩ F ∩ G := by simp [h1, h2, h3]
  rw [h] at this
  simp at this

/-- Candidate pairs of a good triple. -/
theorem triple_candidate {E F G : Finset α} (hgood : IsGoodTriple E F G) {x y : α}
    (hE : x ∈ E ∨ y ∈ E) (hF : x ∈ F ∨ y ∈ F) (hG : x ∈ G ∨ y ∈ G) :
    (x ∈ E ∧ x ∈ F ∧ y ∈ G) ∨ (x ∈ E ∧ x ∈ G ∧ y ∈ F) ∨ (x ∈ F ∧ x ∈ G ∧ y ∈ E) ∨
    (y ∈ E ∧ y ∈ F ∧ x ∈ G) ∨ (y ∈ E ∧ y ∈ G ∧ x ∈ F) ∨ (y ∈ F ∧ y ∈ G ∧ x ∈ E) := by
  have hx := hgood.not_mem x
  have hy := hgood.not_mem y
  tauto

/-- A good triple plus four requests of size `≤ T` covering all candidate pairs contradicts
property (7,2) when `τ(H) > T`. -/
theorem closes_of_four_requests {H : Finset (Finset α)} (hprop : HasPropertyAtMost H 7 2)
    {T : ℕ} (hτ : ¬ CoverableBy H T) {E F G : Finset α} (hE : E ∈ H) (hF : F ∈ H) (hG : G ∈ H)
    (R₁ R₂ R₃ R₄ : Finset α) (h₁ : R₁.card ≤ T) (h₂ : R₂.card ≤ T) (h₃ : R₃.card ≤ T)
    (h₄ : R₄.card ≤ T)
    (hcov : ∀ x y : α, (x ∈ E ∨ y ∈ E) → (x ∈ F ∨ y ∈ F) → (x ∈ G ∨ y ∈ G) →
      (x ∈ R₁ ∧ y ∈ R₁) ∨ (x ∈ R₂ ∧ y ∈ R₂) ∨ (x ∈ R₃ ∧ y ∈ R₃) ∨ (x ∈ R₄ ∧ y ∈ R₄)) :
    False := by
  refine request_cover (E := {E, F, G}) (D := {R₁, R₂, R₃, R₄}) hprop ?_ ⟨E, by simp⟩ ?_ ?_ ?_
  · intro A hA; simp only [Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl <;> assumption
  · exact (Nat.add_le_add Finset.card_le_three Finset.card_le_four)
  · intro d hd; simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> exact exists_response hτ ‹_›
  · intro x y hxy
    have := hcov x y (hxy E (by simp)) (hxy F (by simp)) (hxy G (by simp))
    rcases this with h | h | h | h
    · exact ⟨R₁, by simp, h⟩
    · exact ⟨R₂, by simp, h⟩
    · exact ⟨R₃, by simp, h⟩
    · exact ⟨R₄, by simp, h⟩

end Erdos644
