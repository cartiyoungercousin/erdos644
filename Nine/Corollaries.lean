import Nine.Main
import Nine.Eleven
import Mathlib.Data.Fintype.Card

/-!
# The same theorem for finite families, in the two usual conventions for property `(p,2)`

`PropAtMost F p t`: every subfamily with at most `p` members has a transversal of size `≤ t`.
`PropExactly F p t`: every subfamily with exactly `p` members does (vacuous if `|F| < p`).
-/

namespace Nine

variable {α : Type*} [DecidableEq α]

def PropAtMost (F : Finset (Finset α)) (p t : ℕ) : Prop :=
  ∀ G ⊆ F, G.card ≤ p → ∃ S : Finset α, S.card ≤ t ∧ ∀ E ∈ G, (E ∩ S).Nonempty

def PropExactly (F : Finset (Finset α)) (p t : ℕ) : Prop :=
  ∀ G ⊆ F, G.card = p → ∃ S : Finset α, S.card ≤ t ∧ ∀ E ∈ G, (E ∩ S).Nonempty

theorem PropAtMost.hasProp {F : Finset (Finset α)} {p t : ℕ} (h : PropAtMost F p t) :
    HasProp (F : Set (Finset α)) p t := by
  intro E hE
  obtain ⟨S, hS, hh⟩ := h (Finset.univ.image E)
    (fun G hG => by obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hG; exact hE i)
    (Finset.card_image_le.trans (by simp))
  refine ⟨S, hS, ?_⟩
  rintro _ ⟨i, rfl⟩
  exact hh _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))

/-- 9-member theorem, finite families, "at most 9 members". -/
theorem nine_atMost {F : Finset (Finset α)} {k : ℕ} (hu : ∀ E ∈ F, E.card = k)
    (hp : PropAtMost F 9 2) :
    ∃ S : Finset α, S.card ≤ 3 * k / 4 + 18 ∧ ∀ E ∈ F, (E ∩ S).Nonempty :=
  nine (H := (F : Set (Finset α))) hu hp.hasProp

/-- 9-member theorem, finite families, "exactly 9 members", for `k ≥ 1`. -/
theorem nine_exactly {F : Finset (Finset α)} {k : ℕ} (hk : 0 < k) (hu : ∀ E ∈ F, E.card = k)
    (hp : PropExactly F 9 2) :
    ∃ S : Finset α, S.card ≤ 3 * k / 4 + 18 ∧ ∀ E ∈ F, (E ∩ S).Nonempty := by
  by_cases hF : 9 ≤ F.card
  · refine nine_atMost hu fun G hG hG9 => ?_
    obtain ⟨G', h1, h2, h3⟩ := Finset.exists_subsuperset_card_eq hG hG9 hF
    obtain ⟨S, hS, hh⟩ := hp G' h2 h3
    exact ⟨S, hS, fun E hE => hh E (h1 hE)⟩
  · -- at most eight members: take one point from each
    rcases F.eq_empty_or_nonempty with rfl | ⟨E₀, hE₀⟩
    · exact ⟨∅, by simp, by simp⟩
    · have hne : ∀ E ∈ F, E.Nonempty := fun E hE => Finset.card_pos.1 (by rw [hu E hE]; exact hk)
      obtain ⟨x₀, -⟩ := hne E₀ hE₀
      have hg : ∀ E : Finset α, ∃ x, E ∈ F → x ∈ E := by
        intro E
        by_cases hE : E ∈ F
        · obtain ⟨x, hx⟩ := hne E hE
          exact ⟨x, fun _ => hx⟩
        · exact ⟨x₀, fun h => (hE h).elim⟩
      choose g hg using hg
      refine ⟨F.image g, ?_, fun E hE => ⟨g E, Finset.mem_inter.2 ⟨hg E hE,
        Finset.mem_image_of_mem g hE⟩⟩⟩
      have := Finset.card_image_le (s := F) (f := g)
      omega

/-- 11-member theorem, finite families, "at most 11 members". -/
theorem eleven_atMost {F : Finset (Finset α)} {k : ℕ} (hu : ∀ E ∈ F, E.card = k)
    (hp : PropAtMost F 11 2) :
    ∃ S : Finset α, S.card ≤ 3 * k / 4 + 2 ∧ ∀ E ∈ F, (E ∩ S).Nonempty :=
  eleven (H := (F : Set (Finset α))) hu hp.hasProp

end Nine

#print axioms Nine.eleven
#print axioms Nine.nine
#print axioms Nine.nine_atMost
#print axioms Nine.nine_exactly
