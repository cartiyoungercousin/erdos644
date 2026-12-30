import Bound157.Lemma3

/-!
Built on F. Moreno Ruiz's proof of 157k/187 ("A bound of 157/187 for property (7,2)",
https://github.com/f3rnandomoreno/erdos-644-transversal-bounds): its Lemmas 1-4 (formalised here with the
budget variable), and, as moves of the computer search, its first request (G) and 12 of its covering patterns.
No later lemma of that proof is assumed.

# Section 2, Lemma 4: minimising the middle double
-/

namespace Bound157

set_option maxHeartbeats 1000000

variable {α : Type*} [DecidableEq α] {C : Ctx α} {A B E P Q R W : Finset α}

/-- largest of three -/
def mx (a b c : ℕ) : ℕ := max a (max b c)
/-- middle of three -/
def md (a b c : ℕ) : ℕ := max (min a b) (min (max a b) c)

def mxT (A B E : Finset α) : ℕ := mx (A ∩ B).card (A ∩ E).card (B ∩ E).card
def mdT (A B E : Finset α) : ℕ := md (A ∩ B).card (A ∩ E).card (B ∩ E).card

/-- split `n` points over two rooms -/
theorem split2 (n r1 r2 : ℕ) (h : n ≤ r1 + r2) : ∃ a b, a + b = n ∧ a ≤ r1 ∧ b ≤ r2 := by
  rcases le_total n r1 with h1 | h1
  · exact ⟨n, 0, rfl, h1, Nat.zero_le _⟩
  · exact ⟨r1, n - r1, by omega, le_rfl, by omega⟩

/-- split `n` points over three rooms -/
theorem split3 (n r1 r2 r3 : ℕ) (h : n ≤ r1 + r2 + r3) :
    ∃ a b c, a + b + c = n ∧ a ≤ r1 ∧ b ≤ r2 ∧ c ≤ r3 := by
  obtain ⟨d, c, e, hd, hc⟩ := split2 n (r1 + r2) r3 h
  obtain ⟨a, b, e', ha, hb⟩ := split2 d r1 r2 hd
  exact ⟨a, b, c, by omega, ha, hb, hc⟩

/-- there is a good triple -/
theorem exists_good (C : Ctx α) : ∃ A B E, Good C A B E := by
  obtain ⟨A, hA, -⟩ := C.hav ∅ (by simp)
  have hAk := C.hu A hA
  have hM1 := C.hM1
  have hlo := C.hlo
  have hhi := C.hhi
  obtain ⟨S, hS, cS⟩ := Finset.exists_subset_card_eq (s := A) (n := min C.M C.k) (by omega)
  obtain ⟨B, hB, hav⟩ := C.hav S (by omega)
  have h1 := card_avoid (W := B) hS hav
  have hk := C.hk
  obtain ⟨E, hE, hav'⟩ := C.hav (A ∩ B) (by omega)
  exact ⟨A, B, E, hA, hB, hE, fun x a b e => hav' x e (Finset.mem_inter.2 ⟨a, b⟩)⟩

/-- two edges `P`, `Q` meeting in `s` points: a third edge meeting each of them in fewer than `x`
points and missing `P ∩ Q` -/
theorem pair_step (hP : P ∈ C.H) (hQ : Q ∈ C.H) {s x : ℕ} (hs : (P ∩ Q).card = s)
    (hsx : s ≤ x) (hsM : s ≤ C.M) (hx : (187 * (2 * C.k - C.t)) < 187 * (2 * x + s)) :
    ∃ R, Good C P Q R ∧ (P ∩ R).card < x ∧ (Q ∩ R).card < x := by
  have hM1 := C.hM1
  have hlo := C.hlo
  have hhi := C.hhi
  have hM2 := C.hM2
  have hk := C.hk
  have hPk := C.hu P hP
  have hQk := C.hu Q hQ
  have hsk : s ≤ C.k := hs ▸ hPk ▸ Finset.card_le_card Finset.inter_subset_left
  obtain ⟨n, hn⟩ : ∃ n, n = max s (C.k + 1 - x) := ⟨_, rfl⟩
  have hx1 : 1 ≤ x := by omega
  have hnk : n ≤ C.k := by omega
  have sel : ∀ U : Finset α, U.card = C.k → P ∩ Q ⊆ U → ∃ S, P ∩ Q ⊆ S ∧ S ⊆ U ∧ S.card = n := by
    intro U hU hsub
    exact Finset.exists_subsuperset_card_eq hsub (by omega) (by omega)
  obtain ⟨SP, a1, a2, a3⟩ := sel P hPk Finset.inter_subset_left
  obtain ⟨SQ, b1, b2, b3⟩ := sel Q hQk Finset.inter_subset_right
  have hu : (SP ∪ SQ).card + s ≤ n + n := by
    have h1 := Finset.card_union_add_card_inter SP SQ
    have h2 : s ≤ (SP ∩ SQ).card := hs ▸ Finset.card_le_card (Finset.subset_inter a1 b1)
    omega
  obtain ⟨R, hR, hav⟩ := C.hav (SP ∪ SQ) (by omega)
  have c1 := card_avoid (W := R) a2 (fun y hy h => hav y hy (Finset.mem_union_left _ h))
  have c2 := card_avoid (W := R) b2 (fun y hy h => hav y hy (Finset.mem_union_right _ h))
  refine ⟨R, ⟨hP, hQ, hR, fun y yp yq yr => ?_⟩, by omega, by omega⟩
  exact hav y yr (Finset.mem_union_left _ (a1 (Finset.mem_inter.2 ⟨yp, yq⟩)))

/-- the cut used for pairs of edges meeting in `s > 2(k-t)` points (units of k/187) -/
theorem cut_step (hP : P ∈ C.H) (hQ : Q ∈ C.H) {s : ℕ} (hs : (P ∩ Q).card = s)
    (hsM : s ≤ C.M) :
    ∃ R, Good C P Q R ∧ 187 * (2 * (P ∩ R).card + s) ≤ max (187 * s) ((187 * (2 * C.k - C.t))) ∧
      187 * (2 * (Q ∩ R).card + s) ≤ max (187 * s) ((187 * (2 * C.k - C.t))) := by
  have hM1 := C.hM1
  have hlo := C.hlo
  have hhi := C.hhi
  have hM2 := C.hM2
  have hPk := C.hu P hP
  have hQk := C.hu Q hQ
  have hsk : s ≤ C.k := hs ▸ hPk ▸ Finset.card_le_card Finset.inter_subset_left
  obtain ⟨c, hc⟩ : ∃ c, c = min (C.k - s) ((C.M - s) / 2) := ⟨_, rfl⟩
  have sel : ∀ U : Finset α, U.card = C.k → P ∩ Q ⊆ U →
      ∃ S, P ∩ Q ⊆ S ∧ S ⊆ U ∧ S.card = s + c := by
    intro U hU hsub
    exact Finset.exists_subsuperset_card_eq hsub (by omega) (by omega)
  obtain ⟨SP, a1, a2, a3⟩ := sel P hPk Finset.inter_subset_left
  obtain ⟨SQ, b1, b2, b3⟩ := sel Q hQk Finset.inter_subset_right
  have hu : (SP ∪ SQ).card + s ≤ (s + c) + (s + c) := by
    have h1 := Finset.card_union_add_card_inter SP SQ
    have h2 : s ≤ (SP ∩ SQ).card := hs ▸ Finset.card_le_card (Finset.subset_inter a1 b1)
    omega
  obtain ⟨R, hR, hav⟩ := C.hav (SP ∪ SQ) (by omega)
  have c1 := card_avoid (W := R) a2 (fun y hy h => hav y hy (Finset.mem_union_left _ h))
  have c2 := card_avoid (W := R) b2 (fun y hy h => hav y hy (Finset.mem_union_right _ h))
  refine ⟨R, ⟨hP, hQ, hR, fun y yp yq yr => ?_⟩, by omega, by omega⟩
  exact hav y yr (Finset.mem_union_left _ (a1 (Finset.mem_inter.2 ⟨yp, yq⟩)))

/-- relabel a good triple so that `|A∩E|` is the largest double and `|A∩B|` the middle one -/
theorem sort3 (h : Good C P Q R) : ∃ A B E, Good C A B E ∧ (B ∩ E).card ≤ (A ∩ B).card ∧
    (A ∩ B).card ≤ (A ∩ E).card ∧ (A ∩ E).card = mxT P Q R ∧ (A ∩ B).card = mdT P Q R := by
  have e1 : (Q ∩ P).card = (P ∩ Q).card := by rw [Finset.inter_comm]
  have e2 : (R ∩ P).card = (P ∩ R).card := by rw [Finset.inter_comm]
  have e3 : (R ∩ Q).card = (Q ∩ R).card := by rw [Finset.inter_comm]
  unfold mxT mdT mx md
  have key : ∀ A B E : Finset α, Good C A B E → (B ∩ E).card ≤ (A ∩ B).card →
      (A ∩ B).card ≤ (A ∩ E).card →
      (A ∩ E).card = max (P ∩ Q).card (max (P ∩ R).card (Q ∩ R).card) →
      (A ∩ B).card = max (min (P ∩ Q).card (P ∩ R).card)
        (min (max (P ∩ Q).card (P ∩ R).card) (Q ∩ R).card) →
      ∃ A B E, Good C A B E ∧ (B ∩ E).card ≤ (A ∩ B).card ∧ (A ∩ B).card ≤ (A ∩ E).card ∧
        (A ∩ E).card = max (P ∩ Q).card (max (P ∩ R).card (Q ∩ R).card) ∧
        (A ∩ B).card = max (min (P ∩ Q).card (P ∩ R).card)
          (min (max (P ∩ Q).card (P ∩ R).card) (Q ∩ R).card) :=
    fun A B E g a b c d => ⟨A, B, E, g, a, b, c, d⟩
  rcases le_total (P ∩ Q).card (P ∩ R).card with c1 | c1 <;>
    rcases le_total (P ∩ Q).card (Q ∩ R).card with c2 | c2 <;>
    rcases le_total (P ∩ R).card (Q ∩ R).card with c3 | c3
  · exact key R P Q h.rot' (by omega) (by omega) (by omega) (by omega)
  · exact key R Q P h.swap13 (by omega) (by omega) (by omega) (by omega)
  · exact key P Q R h (by omega) (by omega) (by omega) (by omega)
  · exact key P Q R h (by omega) (by omega) (by omega) (by omega)
  · exact key Q P R h.swap12 (by omega) (by omega) (by omega) (by omega)
  · exact key Q P R h.swap12 (by omega) (by omega) (by omega) (by omega)
  · exact key Q R P h.rot (by omega) (by omega) (by omega) (by omega)
  · exact key P R Q h.swap23 (by omega) (by omega) (by omega) (by omega)

end Bound157
