import Cert087.Cover
import Cert087.Loose

/-!
# Every k-uniform (7,2)-family has transversal number at most (87/100) k + 52

`Erdos644.bound_87` is the theorem; `Erdos644.bound_87'` states it with the hypothesis on exactly
seven members, and `Erdos644.bound_87_ceil` with an explicit number of points.
-/

namespace Cert087
open Erdos644

variable {α : Type*} [DecidableEq α]

/-- a family with `τ > T ≥ k/2` contains a pencil -/
lemma exists_pencil {H : Finset (Finset α)} {k T : ℕ} (hunif : IsUniform H k) (hτ : ¬ CoverableBy H T)
    (hT : k ≤ 2 * T) : ∃ A ∈ H, ∃ B ∈ H, ∃ C ∈ H, IsGoodTriple A B C := by
  obtain ⟨A, hA, -⟩ := exists_response hτ (d := ∅) (by simp)
  obtain ⟨D, hDA, hDc⟩ := Finset.exists_subset_card_eq (show min T k ≤ A.card by rw [hunif A hA]; omega)
  obtain ⟨B, hB, hBD⟩ := exists_response hτ (d := D) (by omega)
  have h1 : (A ∩ B).card ≤ T := by
    have h2 : (A ∩ B) ∪ D ⊆ A := Finset.union_subset Finset.inter_subset_left hDA
    have h3 : Disjoint (A ∩ B) D := Finset.disjoint_of_subset_left Finset.inter_subset_right hBD
    have h4 := Finset.card_le_card h2
    rw [Finset.card_union_of_disjoint h3, hunif A hA] at h4
    omega
  obtain ⟨C, hC, hCd⟩ := exists_response hτ h1
  exact ⟨A, hA, B, hB, C, hC, Finset.disjoint_iff_inter_eq_empty.1 hCd.symm⟩

/-- potential of an ordered triple -/
def pot (t : Finset α × Finset α × Finset α) : ℕ := 8 * (t.1 ∩ t.2.1).card + (t.1 ∩ t.2.2).card

def Sorted (t : Finset α × Finset α × Finset α) : Prop :=
  IsGoodTriple t.1 t.2.1 t.2.2 ∧ (t.1 ∩ t.2.2).card ≤ (t.1 ∩ t.2.1).card ∧
    (t.2.1 ∩ t.2.2).card ≤ (t.1 ∩ t.2.2).card

lemma good_perm {A B C E F G : Finset α} (h : IsGoodTriple A B C)
    (hs : ∀ x, x ∈ E → x ∈ F → x ∈ G → x ∈ A ∧ x ∈ B ∧ x ∈ C) : IsGoodTriple E F G := by
  unfold IsGoodTriple
  apply Finset.eq_empty_of_forall_notMem
  intro x hx
  simp only [Finset.mem_inter] at hx
  exact h.not_mem x (hs x hx.1.1 hx.1.2 hx.2)

/-- every pencil can be sorted -/
lemma sort_pencil {H : Finset (Finset α)} {A B C : Finset α} (hA : A ∈ H) (hB : B ∈ H) (hC : C ∈ H)
    (h : IsGoodTriple A B C) :
    ∃ t ∈ H ×ˢ H ×ˢ H, Sorted t ∧ ∃ ij ∈ pairs, pot t = 8 * wt A B C ij.1 + wt A B C ij.2 := by
  have mk : ∀ E ∈ H, ∀ F ∈ H, ∀ G ∈ H, (∀ x, x ∈ E → x ∈ F → x ∈ G → x ∈ A ∧ x ∈ B ∧ x ∈ C) →
      ∀ ij ∈ pairs, (E ∩ F).card = wt A B C ij.1 → (E ∩ G).card = wt A B C ij.2 →
      wt A B C ij.2 ≤ wt A B C ij.1 → (F ∩ G).card ≤ wt A B C ij.2 →
      ∃ t ∈ H ×ˢ H ×ˢ H, Sorted t ∧ ∃ ij ∈ pairs, pot t = 8 * wt A B C ij.1 + wt A B C ij.2 := by
    intro E hE F hF G hG hs ij hij e1 e2 h1 h2
    refine ⟨(E, F, G), Finset.mem_product.2 ⟨hE, Finset.mem_product.2 ⟨hF, hG⟩⟩,
      ⟨good_perm h hs, ?_, ?_⟩, ij, hij, ?_⟩
    · show (E ∩ G).card ≤ (E ∩ F).card; omega
    · show (F ∩ G).card ≤ (E ∩ G).card; omega
    · show 8 * (E ∩ F).card + (E ∩ G).card = _; rw [e1, e2]
  have w0 : wt A B C 0 = (A ∩ B).card := rfl
  have w1 : wt A B C 1 = (C ∩ A).card := rfl
  have w2 : wt A B C 2 = (C ∩ B).card := rfl
  have c0 : (B ∩ A).card = (A ∩ B).card := by rw [Finset.inter_comm]
  have c1 : (A ∩ C).card = (C ∩ A).card := by rw [Finset.inter_comm]
  have c2 : (B ∩ C).card = (C ∩ B).card := by rw [Finset.inter_comm]
  rcases le_total (wt A B C 0) (wt A B C 1) with h01 | h01 <;>
    rcases le_total (wt A B C 0) (wt A B C 2) with h02 | h02 <;>
    rcases le_total (wt A B C 1) (wt A B C 2) with h12 | h12
  -- in each case name the largest and the second largest
  · exact mk C hC B hB A hA (fun x a b c => ⟨c, b, a⟩) (2, 1) (by decide) (by simp only [w2])
      (by simp only [w1]) h12 (by simp only; omega)
  · exact mk C hC A hA B hB (fun x a b c => ⟨b, c, a⟩) (1, 2) (by decide) (by simp only [w1])
      (by simp only [w2]) h12 (by simp only; omega)
  · exact mk A hA C hC B hB (fun x a b c => ⟨a, c, b⟩) (1, 0) (by decide) (by simp only [w1]; omega)
      (by simp only [w0]) h01 (by simp only; omega)
  · exact mk A hA C hC B hB (fun x a b c => ⟨a, c, b⟩) (1, 0) (by decide) (by simp only [w1]; omega)
      (by simp only [w0]) h01 (by simp only; omega)
  · exact mk B hB C hC A hA (fun x a b c => ⟨c, a, b⟩) (2, 0) (by decide) (by simp only [w2]; omega)
      (by simp only [w0]; omega) h02 (by simp only; omega)
  · exact mk B hB C hC A hA (fun x a b c => ⟨c, a, b⟩) (2, 0) (by decide) (by simp only [w2]; omega)
      (by simp only [w0]; omega) h02 (by simp only; omega)
  · exact mk B hB A hA C hC (fun x a b c => ⟨b, a, c⟩) (0, 2) (by decide) (by simp only [w0]; omega)
      (by simp only [w2]; omega) h02 (by simp only; omega)
  · exact mk A hA B hB C hC (fun x a b c => ⟨a, b, c⟩) (0, 1) (by decide) (by simp only [w0])
      (by simp only [w1]; omega) h01 (by simp only; omega)

/-- a counterexample gives an anchor -/
theorem exists_anchor {H : Finset (Finset α)} {k T : ℕ} (hunif : IsUniform H k)
    (hprop : HasPropertyAtMost H 7 2) (hT : 87 * k + 5200 ≤ 100 * T) (hτ : ¬ CoverableBy H T) :
    Nonempty (Anchor α) := by
  classical
  obtain ⟨A, hA, B, hB, C, hC, hg⟩ := exists_pencil hunif hτ (by omega)
  have hk : 0 < k := by
    obtain ⟨S, -, hS⟩ := hprop {A} (by simpa using hA) (by simp)
    obtain ⟨x, hx⟩ := hS A (by simp)
    rw [← hunif A hA]
    exact Finset.card_pos.2 ⟨x, (Finset.mem_inter.1 hx).1⟩
  obtain ⟨t₀, ht₀, hs₀, -⟩ := sort_pencil hA hB hC hg
  obtain ⟨t, ht, hmin⟩ := exists_min_on ((H ×ˢ H ×ˢ H).filter Sorted) (fun t => (pot t : ℚ))
    ⟨t₀, Finset.mem_filter.2 ⟨ht₀, hs₀⟩⟩
  obtain ⟨htH, hs⟩ := Finset.mem_filter.1 ht
  obtain ⟨h1, h2⟩ := Finset.mem_product.1 htH
  obtain ⟨h2, h3⟩ := Finset.mem_product.1 h2
  exact ⟨{ H := H, k := k, T := T, E := t.1, F := t.2.1, G := t.2.2, hprop := hprop, hτ := hτ, hunif := hunif
           hk := hk, hT := hT, hE := h1, hF := h2, hG := h3, good := hs.1, yx := hs.2.1, zy := hs.2.2
           least := by
             intro A hA B hB C hC hg
             obtain ⟨t', ht', hs', ij, hij, e⟩ := sort_pencil hA hB hC hg
             exact ⟨ij, hij, by 
               rw [← e]
               have := hmin t' (Finset.mem_filter.2 ⟨ht', hs'⟩)
               exact_mod_cast this⟩
           loose := fun A hA B hB C hC hg => goodTriple_S_le hprop hτ hunif hA hB hC hg }⟩

end Cert087

namespace Erdos644

variable {α : Type*} [DecidableEq α]

/-- **Theorem.** Let `H` be a finite family of `k`-sets such that any at most seven members have a
transversal of at most two points.  If `T ≥ (87/100) k + 52` then some set of at most `T` points
meets every member of `H`. -/
theorem bound_87 (H : Finset (Finset α)) (k T : ℕ) (hunif : IsUniform H k)
    (hprop : HasPropertyAtMost H 7 2) (hT : 87 * k + 5200 ≤ 100 * T) : CoverableBy H T := by
  by_contra hτ
  obtain ⟨A⟩ := Cert087.exists_anchor hunif hprop hT hτ
  exact Cert087.cover A (fun q hq => by simp at hq)

/-- the same with an explicit number of points: `τ(H) ≤ ⌈87k/100⌉ + 52` -/
theorem bound_87_ceil (H : Finset (Finset α)) (k : ℕ) (hunif : IsUniform H k)
    (hprop : HasPropertyAtMost H 7 2) : CoverableBy H ((87 * k + 99) / 100 + 52) :=
  bound_87 H k _ hunif hprop (by omega)

/-- the same from the hypothesis on exactly seven members (`k ≥ 1`, any number of members), with all
definitions unfolded -/
theorem bound_87' (H : Finset (Finset α)) (k : ℕ) (hk : 0 < k) (hunif : ∀ A ∈ H, A.card = k)
    (h72 : ∀ S ⊆ H, S.card = 7 → ∃ P : Finset α, P.card ≤ 2 ∧ ∀ A ∈ S, (A ∩ P).Nonempty) :
    ∃ P : Finset α, 100 * P.card ≤ 87 * k + 5299 ∧ ∀ A ∈ H, (A ∩ P).Nonempty := by
  classical
  by_cases h7 : 7 ≤ H.card
  · have hprop : HasPropertyAtMost H 7 2 := by
      intro S hS hSc
      obtain ⟨S', h1, h2, h3⟩ := Finset.exists_subsuperset_card_eq hS hSc h7
      obtain ⟨P, hP, hPS⟩ := h72 S' h2 h3
      exact ⟨P, hP, fun A hA => hPS A (h1 hA)⟩
    obtain ⟨P, hP, hPH⟩ := bound_87_ceil H k hunif hprop
    exact ⟨P, by omega, hPH⟩
  · have ne : ∀ A ∈ H, ∃ x, x ∈ A := fun A hA => Finset.card_pos.1 (by rw [hunif A hA]; exact hk)
    choose f hf using ne
    refine ⟨H.attach.image (fun A => f A.1 A.2), ?_, fun A hA => ⟨f A hA, ?_⟩⟩
    · have h1 := Finset.card_image_le (s := H.attach) (f := fun A => f A.1 A.2)
      rw [Finset.card_attach] at h1; omega
    · exact Finset.mem_inter.2 ⟨hf A hA, Finset.mem_image.2 ⟨⟨A, hA⟩, Finset.mem_attach _ _, rfl⟩⟩

end Erdos644

#print axioms Erdos644.bound_87
#print axioms Erdos644.bound_87_ceil
#print axioms Erdos644.bound_87'
