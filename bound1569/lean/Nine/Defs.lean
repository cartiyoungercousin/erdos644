import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Basic

/-!
# Definitions, and the passage from "transversal of size ≤ 2" to a pair of points

`H` is an arbitrary (possibly infinite) set of finite sets. `Coverable H t` says `τ(H) ≤ t`.
`HasProp H p t` says that any `p` members, repetition allowed, have a transversal of size `≤ t`.
-/

namespace Nine

variable {α : Type*} [DecidableEq α]

/-- All members have exactly `k` elements. -/
def IsUniform (H : Set (Finset α)) (k : ℕ) : Prop := ∀ E ∈ H, E.card = k

/-- `τ(H) ≤ t`: some set of at most `t` points meets every member of `H`. -/
def Coverable (H : Set (Finset α)) (t : ℕ) : Prop :=
  ∃ S : Finset α, S.card ≤ t ∧ ∀ E ∈ H, (E ∩ S).Nonempty

/-- Any `p` members (repetition allowed) have a transversal of size at most `t`. -/
def HasProp (H : Set (Finset α)) (p t : ℕ) : Prop :=
  ∀ E : Fin p → Finset α, (∀ i, E i ∈ H) → Coverable (Set.range E) t

/-- If `τ(H) > t` then every set of at most `t` points is avoided by a member. -/
theorem exists_avoiding {H : Set (Finset α)} {t : ℕ} (h : ¬ Coverable H t) (S : Finset α)
    (hS : S.card ≤ t) : ∃ E ∈ H, ∀ x ∈ E, x ∉ S := by
  by_contra hc
  refine h ⟨S, hS, fun E hE => ?_⟩
  by_contra hne
  refine hc ⟨E, hE, fun x hx hxS => hne ⟨x, Finset.mem_inter.2 ⟨hx, hxS⟩⟩⟩

theorem getD_lt {β : Type*} (L : List β) (d : β) {i : ℕ} (hi : i < L.length) :
    L.getD i d = L[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl

/-- In a family with property `(p,2)`, every nonempty list of at most `p` members is hit by a pair. -/
theorem HasProp.pair {H : Set (Finset α)} {p : ℕ} (h : HasProp H p 2) (E₀ : Finset α)
    (L : List (Finset α)) (hlen : L.length + 1 ≤ p) (h₀ : E₀ ∈ H) (hL : ∀ E ∈ L, E ∈ H) :
    ∃ x y : α, (x ∈ E₀ ∨ y ∈ E₀) ∧ ∀ E ∈ L, x ∈ E ∨ y ∈ E := by
  have hmem : ∀ i : ℕ, (E₀ :: L).getD i E₀ ∈ H := by
    intro i
    by_cases hi : i < (E₀ :: L).length
    · rw [getD_lt _ _ hi]
      have := List.getElem_mem hi
      rcases List.mem_cons.1 this with h1 | h1
      · rw [h1]; exact h₀
      · exact hL _ h1
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; exact h₀
  obtain ⟨S, hS, hh⟩ := h (fun i : Fin p => (E₀ :: L).getD i E₀) (fun i => hmem i)
  have hall : ∀ E ∈ E₀ :: L, (E ∩ S).Nonempty := by
    intro E hE
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hE
    refine hh _ ⟨⟨i, by simp only [List.length_cons] at hi; omega⟩, ?_⟩
    exact getD_lt _ _ hi
  have hpair : ∃ x y : α, ∀ z ∈ S, z = x ∨ z = y := by
    obtain ⟨z, hz⟩ := hall E₀ List.mem_cons_self
    have hzS := (Finset.mem_inter.1 hz).2
    have h1 : (S.erase z).card ≤ 1 := by rw [Finset.card_erase_of_mem hzS]; omega
    rcases Finset.eq_empty_or_nonempty (S.erase z) with h2 | ⟨w, hw⟩
    · refine ⟨z, z, fun u hu => ?_⟩
      by_contra hne
      have : u ∈ S.erase z := Finset.mem_erase.2 ⟨fun h => hne (Or.inl h), hu⟩
      rw [h2] at this
      simp at this
    · refine ⟨z, w, fun u hu => ?_⟩
      by_cases huz : u = z
      · exact Or.inl huz
      · exact Or.inr (Finset.card_le_one.1 h1 u (Finset.mem_erase.2 ⟨huz, hu⟩) w hw)
  obtain ⟨x, y, hxy⟩ := hpair
  have key : ∀ E ∈ E₀ :: L, x ∈ E ∨ y ∈ E := by
    intro E hE
    obtain ⟨u, hu⟩ := hall E hE
    obtain ⟨huE, huS⟩ := Finset.mem_inter.1 hu
    rcases hxy u huS with rfl | rfl
    · exact Or.inl huE
    · exact Or.inr huE
  exact ⟨x, y, key E₀ List.mem_cons_self, fun E hE => key E (List.mem_cons_of_mem _ hE)⟩

end Nine
