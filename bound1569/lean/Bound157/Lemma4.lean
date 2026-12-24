import Bound157.Lemma3

/-!
Built on F. Moreno Ruiz's proof of 157k/187 ("A bound of 157/187 for property (7,2)",
https://github.com/f3rnandomoreno/erdos-644-transversal-bounds): its Lemmas 1-4 (formalised here with the
budget variable), and, as moves of the computer search, its requests and 13 of its covering patterns.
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

/-- the lexicographic minimum of `(largest, middle)` satisfies `largest ≤ (4t-2k)/3` (units of k/187) -/
theorem exists_small (C : Ctx α) : ∃ A B E, Good C A B E ∧ 561 * mxT A B E ≤ (187 * (4 * C.t - 2 * C.k)) := by
  have hM1 := C.hM1
  have hlo := C.hlo
  have hhi := C.hhi
  have hM2 := C.hM2
  have hk := C.hk
  have ex1 : ∃ n, ∃ A B E, Good C A B E ∧ mxT A B E = n := by
    obtain ⟨A, B, E, g⟩ := exists_good C
    exact ⟨_, A, B, E, g, rfl⟩
  classical
  obtain ⟨xm, hxm, minx⟩ : ∃ xm, (∃ A B E, Good C A B E ∧ mxT A B E = xm) ∧
      ∀ P Q R, Good C P Q R → xm ≤ mxT P Q R :=
    ⟨Nat.find ex1, Nat.find_spec ex1, fun P Q R g => Nat.find_min' ex1 ⟨P, Q, R, g, rfl⟩⟩
  have ex2 : ∃ n, ∃ A B E, Good C A B E ∧ mxT A B E = xm ∧ mdT A B E = n := by
    obtain ⟨A, B, E, g, e⟩ := hxm
    exact ⟨_, A, B, E, g, e, rfl⟩
  obtain ⟨ym, hym, miny⟩ : ∃ ym, (∃ A B E, Good C A B E ∧ mxT A B E = xm ∧ mdT A B E = ym) ∧
      ∀ P Q R, Good C P Q R → mxT P Q R = xm → ym ≤ mdT P Q R :=
    ⟨Nat.find ex2, Nat.find_spec ex2, fun P Q R g e => Nat.find_min' ex2 ⟨P, Q, R, g, e, rfl⟩⟩
  obtain ⟨P0, Q0, R0, g0, ex, ey⟩ := hym
  obtain ⟨A, B, E, g, zy, yx, eX, eY⟩ := sort3 g0
  rw [ex] at eX
  rw [ey] at eY
  refine ⟨A, B, E, g, ?_⟩
  have hmx : mxT A B E = xm := by unfold mxT mx; omega
  have hmd : mdT A B E = ym := by unfold mdT md; omega
  rw [hmx]
  have hK := two_M_le g
  have hyM : ym ≤ C.M := by omega
  -- `2x + y ≤ 2k - t`
  have h217 : 187 * (2 * xm + ym) ≤ (187 * (2 * C.k - C.t)) := by
    by_contra hc
    obtain ⟨R, gR, r1, r2⟩ := pair_step (x := xm) g.mA g.mB eY (by omega) hyM (by omega)
    have m1 := minx A B R gR
    have e : mxT A B R = xm ∧ mdT A B R < ym := by
      unfold mxT mx at m1 ⊢
      unfold mdT md
      omega
    have m2 := miny A B R gR e.1
    omega
  -- every smaller pair intersection obeys the same bound
  have h4 : ∀ P Q : Finset α, P ∈ C.H → Q ∈ C.H → (P ∩ Q).card < xm →
      187 * (2 * xm + (P ∩ Q).card) ≤ (187 * (2 * C.k - C.t)) := by
    intro P Q hP hQ hlt
    by_contra hc
    obtain ⟨R, gR, r1, r2⟩ := pair_step (x := xm) hP hQ rfl (by omega) (by omega) (by omega)
    have m1 := minx P Q R gR
    unfold mxT mx at m1
    omega
  by_contra hbig
  rw [not_le] at hbig
  obtain ⟨x, ex'⟩ : ∃ n, (A ∩ E).card = n := ⟨_, rfl⟩
  obtain ⟨y, ey'⟩ : ∃ n, (A ∩ B).card = n := ⟨_, rfl⟩
  obtain ⟨z, ez⟩ : ∃ n, (B ∩ E).card = n := ⟨_, rfl⟩
  have hx : x = xm := by omega
  have hy : y = ym := by omega
  have hzy : z ≤ y := by omega
  subst hx hy
  obtain ⟨cA, cB, cE⟩ := g.cards
  rw [ex', ey'] at cA
  rw [ey', ez] at cB
  rw [ex', ez] at cE
  rw [ex', ey', ez] at hK
  obtain ⟨pa, hpa⟩ : ∃ n, (B \ (A ∪ E)).card = n := ⟨_, rfl⟩
  obtain ⟨pe, hpe⟩ : ∃ n, (E \ (A ∪ B)).card = n := ⟨_, rfl⟩
  obtain ⟨pc, hpc⟩ : ∃ n, (A \ (B ∪ E)).card = n := ⟨_, rfl⟩
  rw [hpc] at cA
  rw [hpa] at cB
  rw [hpe] at cE
  clear eX eY zy yx ex ey hmx hmd hyM g0
  have hyx : y < x := by omega
  by_cases hcase : (187 * (3 * C.t - 2 * C.k)) + 187 * y ≤ 187 * x
  · -- query all the doubles and part of `A₀`
    obtain ⟨n, hn⟩ : ∃ n, n = min pa (C.M - (x + y + z)) := ⟨_, rfl⟩
    obtain ⟨S0, hS0, cS0⟩ := Finset.exists_subset_card_eq (s := B \ (A ∪ E)) (n := n) (by omega)
    have hsM : x + y + z ≤ C.M := by omega
    obtain ⟨W, hW, hav⟩ := C.hav ((A ∩ B) ∪ (A ∩ E) ∪ (B ∩ E) ∪ S0) (by
      have u1 := Finset.card_union_le ((A ∩ B) ∪ (A ∩ E) ∪ (B ∩ E)) S0
      have u2 := Finset.card_union_le ((A ∩ B) ∪ (A ∩ E)) (B ∩ E)
      have u3 := Finset.card_union_le (A ∩ B) (A ∩ E)
      omega)
    have h1 : ∀ u ∈ W, u ∈ A → u ∈ B → False := fun u hu a b => hav u hu (by simp [a, b])
    have h2 : ∀ u ∈ W, u ∈ B → u ∈ E → False := fun u hu a b => hav u hu (by simp [a, b])
    have h3 : ∀ u ∈ W, u ∈ A → u ∈ E → False := fun u hu a b => hav u hu (by simp [a, b])
    have hA0 := card_avoid (W := W) hS0 (fun u hu h => hav u hu (by simp [h]))
    obtain ⟨a, ea⟩ : ∃ n, ((B \ (A ∪ E)) ∩ W).card = n := ⟨_, rfl⟩
    obtain ⟨b, eb⟩ : ∃ n, ((E \ (A ∪ B)) ∩ W).card = n := ⟨_, rfl⟩
    obtain ⟨d, ed⟩ : ∃ n, ((A \ (B ∪ E)) ∩ W).card = n := ⟨_, rfl⟩
    rw [ea, cS0, hpa] at hA0
    have lb : b ≤ pe := hpe ▸ eb ▸ Finset.card_le_card Finset.inter_subset_left
    have ld' : d ≤ pc := hpc ▸ ed ▸ Finset.card_le_card Finset.inter_subset_left
    have eE : E ∩ W = (E \ (A ∪ B)) ∩ W := by
      ext u
      have := h2 u
      have := h3 u
      simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union]
      tauto
    have eA : A ∩ W = (A \ (B ∪ E)) ∩ W := by
      ext u
      have := h1 u
      have := h3 u
      simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union]
      tauto
    have q1 : 187 * (2 * x + b) ≤ (187 * (2 * C.k - C.t)) := by
      have := h4 E W g.mE hW (by rw [eE, eb]; omega)
      rwa [eE, eb] at this
    have q2 : 187 * (2 * x + d) ≤ (187 * (2 * C.k - C.t)) := by
      have := h4 A W g.mA hW (by rw [eA, ed]; omega)
      rwa [eA, ed] at this
    have fa : 187 * a ≤ 187 * x + (187 * (C.k - C.t)) := by
      have : a + C.M ≤ C.k + x ∨ a = 0 := by
        clear q1 q2 h4 minx miny
        omega
      omega
    clear h4 minx miny hn lb ld' hA0 cS0 hS0
    exact rule3 g hW h1 h2 h3 ex' ey' ez ea eb ed (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (fun _ => by omega) (fun _ => by omega) (fun _ => by omega)
  · -- query `X₁`, `Z₁`, `C₀`, part of `A₀` and one point of `Y₁`
    rw [not_le] at hcase
    obtain ⟨w, hw⟩ : ∃ w, w + x = C.k + z := ⟨C.k + z - x, by omega⟩
    obtain ⟨n, hn⟩ : ∃ n, n + w + 1 = C.M := ⟨C.M - w - 1, by omega⟩
    obtain ⟨S0, hS0, cS0⟩ := Finset.exists_subset_card_eq (s := B \ (A ∪ E)) (n := n) (by omega)
    obtain ⟨S1, hS1, cS1⟩ := Finset.exists_subset_card_eq (s := A ∩ E) (n := 1) (by omega)
    obtain ⟨W, hW, hav⟩ := C.hav ((A ∩ B) ∪ (B ∩ E) ∪ (A \ (B ∪ E)) ∪ S0 ∪ S1) (by
      have u1 := Finset.card_union_le ((A ∩ B) ∪ (B ∩ E) ∪ (A \ (B ∪ E)) ∪ S0) S1
      have u2 := Finset.card_union_le ((A ∩ B) ∪ (B ∩ E) ∪ (A \ (B ∪ E))) S0
      have u3 := Finset.card_union_le ((A ∩ B) ∪ (B ∩ E)) (A \ (B ∪ E))
      have u4 := Finset.card_union_le (A ∩ B) (B ∩ E)
      omega)
    have h1 : ∀ u ∈ W, u ∈ A → u ∈ B → False := fun u hu a b => hav u hu (by simp [a, b])
    have h2 : ∀ u ∈ W, u ∈ B → u ∈ E → False := fun u hu a b => hav u hu (by simp [a, b])
    have h3 : ∀ u ∈ W, u ∈ A → u ∉ B → u ∉ E → False := fun u hu a b e =>
      hav u hu (by simp [a, b, e])
    have hA0 := card_avoid (W := W) hS0 (fun u hu h => hav u hu (by simp [h]))
    have hY := card_avoid (W := W) hS1 (fun u hu h => hav u hu (by simp [h]))
    clear hav
    obtain ⟨hh, eh⟩ : ∃ n, (A ∩ E ∩ W).card = n := ⟨_, rfl⟩
    obtain ⟨a, ea⟩ : ∃ n, ((B \ (A ∪ E)) ∩ W).card = n := ⟨_, rfl⟩
    obtain ⟨b, eb⟩ : ∃ n, ((E \ (A ∪ B)) ∩ W).card = n := ⟨_, rfl⟩
    rw [ea, cS0, hpa] at hA0
    rw [eh, cS1, ex'] at hY
    have ed : (A \ (B ∪ E)) ∩ W = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun u hu => ?_
      simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union, not_or] at hu
      exact h3 u hu.2 hu.1.1 hu.1.2.1 hu.1.2.2
    have eAW : A ∩ W = A ∩ E ∩ W := by
      ext u
      have := h1 u
      have := h3 u
      simp only [Finset.mem_inter]
      tauto
    have eBW : B ∩ W = (B \ (A ∪ E)) ∩ W := by
      ext u
      have := h1 u
      have := h2 u
      simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union]
      tauto
    have eEW : E ∩ W = (A ∩ E ∩ W) ∪ ((E \ (A ∪ B)) ∩ W) := by
      ext u
      have := h2 u
      simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union]
      tauto
    have cEW : (E ∩ W).card ≤ hh + b := by
      rw [eEW, ← eh, ← eb]
      exact Finset.card_union_le _ _
    -- minimality on the good triple `A B W`
    have gW : Good C A B W := ⟨g.mA, g.mB, hW, fun u a b w => h1 u w a b⟩
    have m1 := minx A B W gW
    unfold mxT mx at m1
    rw [ey', eAW, eh, eBW, ea] at m1
    have hax : x ≤ a := by omega
    have sum := card_four (P := A ∩ E) (Q := B \ (A ∪ E)) (R := E \ (A ∪ B))
      (S := A \ (B ∪ E)) (W := W) (fun u hu => by
        simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union]; tauto)
    rw [eh, ea, eb, C.hu W hW] at sum
    have fa : 187 * a + 187 * x + 187 * y ≤ (187 * (2 * C.k - C.t)) := by
      have : a + x + y + C.M ≤ 2 * C.k + 1 := by
        clear m1 h4 minx miny cEW sum
        omega
      omega
    have hEW : 187 * x < (187 * (3 * C.t - 2 * C.k)) ∨ 187 * (2 * x + (hh + b)) ≤ (187 * (2 * C.k - C.t)) := by
      by_cases hx97 : 187 * x < (187 * (3 * C.t - 2 * C.k))
      · exact Or.inl hx97
      · have eEW' : (E ∩ W).card = hh + b := by
          rw [eEW, Finset.card_union_of_disjoint, eh, eb]
          rw [Finset.disjoint_left]
          intro u u1 u2
          simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union, not_or] at u1 u2
          exact u2.1.2.1 u1.1.1
        have := h4 E W g.mE hW (by omega)
        rw [eEW'] at this
        exact Or.inr this
    -- the assignment
    obtain ⟨c0, hc0⟩ : ∃ n, n = ((B \ (A ∪ E)) \ W).card := ⟨_, rfl⟩
    have cA0 := (card_part (W := W) g).2
    rw [← hc0, ea, ey', ez] at cA0
    have cY := (card_part (W := W) g).1
    rw [eh, ex'] at cY
    clear h4 minx miny m1 hA0 cS0 hS0 cS1 hS1 hn hw hK cEW
    have t1 : hh + y + b ≤ C.M := by
      clear hEW fa
      omega
    have t2 : 2 * x + a ≤ 2 * C.M := by
      clear hEW sum t1
      omega
    have tt : C.k + 2 * x + hh + b ≤ 3 * C.M := by
      clear fa t1 t2
      omega
    obtain ⟨yh, hyh⟩ : ∃ n, hh + n = x := ⟨x - hh, by omega⟩
    obtain ⟨r1, hr1⟩ : ∃ n, hh + y + b + n = C.M := ⟨C.M - (hh + y + b), by omega⟩
    obtain ⟨a1, a2, r2, r3, ha, hr2, hr3⟩ : ∃ a1 a2 r2 r3 : ℕ, a1 + a2 = a ∧ x + a1 + r2 = C.M ∧
        x + a2 + r3 = C.M := by
      obtain ⟨a1, a2, e, l1, l2⟩ := split2 a (C.M - x) (C.M - x) (by
        clear hEW sum t1 tt
        omega)
      exact ⟨a1, a2, C.M - x - a1, C.M - x - a2, e, by omega, by omega⟩
    have room : z + c0 ≤ r1 + r2 + r3 := by
      clear hEW sum t1 t2 fa hax
      omega
    obtain ⟨u1, u2, u3, eu, l1, l2, l3⟩ := split3 z r1 r2 r3 (by omega)
    obtain ⟨w1, w2, w3, ew, m1, m2, m3⟩ := split3 c0 (r1 - u1) (r2 - u2) (r3 - u3) (by
      clear hEW sum t1 t2 tt fa hax cY cA0 hc0
      omega)
    clear hEW sum t1 t2 tt fa hax room
    refine four g hW h1 h2 [({0, 1, 2}, hh)] [({1, 2}, yh)] [({0}, y)]
      [({0}, u1), ({1}, u2), ({2}, u3)]
      [({1}, a1), ({2}, a2)] [({0}, w1), ({1}, w2), ({2}, w3)]
      [({0}, b)] [] ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by rw [ed]; simp) (by unfold meets; simp)
      (by unfold meets; simp) (by unfold meets; simp) (by unfold meets; simp)
      (by unfold meets; simp) (by unfold meets; simp) (by unfold meets; simp) (fun j => ?_)
    iterate 7
      simp only [tot_cons, tot_nil]
      clear cA0 m1 m2 m3 l1 l2 l3 hr1 hr2 hr3
      omega
    clear cY cA0 ew eu
    fin_cases j <;> simp [ld] <;> omega

/-- The triple of Lemma 4: `x = |B∩E| ≥ y = |B∩G| ≥ z = |G∩E|`. -/
structure Chosen (C : Ctx α) (B G E : Finset α) : Prop where
  g : Good C B G E
  zy : (G ∩ E).card ≤ (B ∩ G).card
  yx : (B ∩ G).card ≤ (B ∩ E).card
  xy : 187 * (2 * (B ∩ E).card + (B ∩ G).card) ≤ (187 * (2 * C.k - C.t))
  ylb : (187 * (2 * C.t - C.k)) < 374 * (B ∩ G).card
  zw : 187 * (G ∩ E).card + (187 * (3 * C.t - 2 * C.k)) < 187 * ((B ∩ E).card + (B ∩ G).card)
  gap : ∀ P Q : Finset α, P ∈ C.H → Q ∈ C.H → (187 * (2 * C.k - 2 * C.t)) < 187 * (P ∩ Q).card →
    (B ∩ G).card ≤ (P ∩ Q).card
  min : ∀ P Q R : Finset α, Good C P Q R → 561 * mxT P Q R ≤ (187 * (4 * C.t - 2 * C.k)) →
    (B ∩ G).card ≤ mdT P Q R ∧ (mdT P Q R = (B ∩ G).card → (B ∩ E).card ≤ mxT P Q R)

/-- **Lemma 4.** -/
theorem exists_chosen (C : Ctx α) : ∃ B G E, Chosen C B G E := by
  have hM1 := C.hM1
  have hlo := C.hlo
  have hhi := C.hhi
  have hM2 := C.hM2
  have hk := C.hk
  classical
  have ex1 : ∃ n, ∃ A B E, Good C A B E ∧ 561 * mxT A B E ≤ (187 * (4 * C.t - 2 * C.k)) ∧ mdT A B E = n := by
    obtain ⟨A, B, E, g, h⟩ := exists_small C
    exact ⟨_, A, B, E, g, h, rfl⟩
  obtain ⟨ym, hym, miny⟩ : ∃ ym,
      (∃ A B E, Good C A B E ∧ 561 * mxT A B E ≤ (187 * (4 * C.t - 2 * C.k)) ∧ mdT A B E = ym) ∧
      ∀ P Q R, Good C P Q R → 561 * mxT P Q R ≤ (187 * (4 * C.t - 2 * C.k)) → ym ≤ mdT P Q R :=
    ⟨Nat.find ex1, Nat.find_spec ex1, fun P Q R g h => Nat.find_min' ex1 ⟨P, Q, R, g, h, rfl⟩⟩
  have ex2 : ∃ n, ∃ A B E, Good C A B E ∧ 561 * mxT A B E ≤ (187 * (4 * C.t - 2 * C.k)) ∧ mdT A B E = ym ∧
      mxT A B E = n := by
    obtain ⟨A, B, E, g, h, e⟩ := hym
    exact ⟨_, A, B, E, g, h, e, rfl⟩
  obtain ⟨xm, hxm, minx⟩ : ∃ xm,
      (∃ A B E, Good C A B E ∧ 561 * mxT A B E ≤ (187 * (4 * C.t - 2 * C.k)) ∧ mdT A B E = ym ∧ mxT A B E = xm) ∧
      ∀ P Q R, Good C P Q R → 561 * mxT P Q R ≤ (187 * (4 * C.t - 2 * C.k)) → mdT P Q R = ym → xm ≤ mxT P Q R :=
    ⟨Nat.find ex2, Nat.find_spec ex2,
      fun P Q R g h e => Nat.find_min' ex2 ⟨P, Q, R, g, h, e, rfl⟩⟩
  obtain ⟨P0, Q0, R0, g0, small, ey, ex⟩ := hxm
  obtain ⟨A, B, E, g, zy, yx, eX, eY⟩ := sort3 g0
  rw [ex] at eX small
  rw [ey] at eY
  obtain ⟨x, ex'⟩ : ∃ n, (A ∩ E).card = n := ⟨_, rfl⟩
  obtain ⟨y, ey'⟩ : ∃ n, (A ∩ B).card = n := ⟨_, rfl⟩
  obtain ⟨z, ez⟩ : ∃ n, (B ∩ E).card = n := ⟨_, rfl⟩
  have hx : x = xm := by omega
  have hy : y = ym := by omega
  have hzy : z ≤ y := by omega
  have hyx : y ≤ x := by omega
  subst hx hy
  clear eX eY zy yx ex ey
  have hyM : y ≤ C.M := by omega
  -- two of the doubles exceed `t - k/2`
  have hylb : (187 * (2 * C.t - C.k)) < 374 * y := by
    have := lemma3 g (by rw [ey']; omega) (by rw [ex']; omega) (by rw [ez]; omega)
    rw [ex', ey', ez] at this
    omega
  -- the cut
  have cut : ∀ P Q : Finset α, P ∈ C.H → Q ∈ C.H → (187 * (2 * C.k - 2 * C.t)) < 187 * (P ∩ Q).card →
      (P ∩ Q).card ≤ y → ∃ R, Good C P Q R ∧
        187 * (2 * (P ∩ R).card + (P ∩ Q).card) ≤ (187 * (2 * C.k - C.t)) ∧
        187 * (2 * (Q ∩ R).card + (P ∩ Q).card) ≤ (187 * (2 * C.k - C.t)) ∧
        561 * mxT P Q R ≤ (187 * (4 * C.t - 2 * C.k)) ∧ mdT P Q R = y ∧ (P ∩ Q).card = y := by
    intro P Q hP hQ h60 hsy
    obtain ⟨s, es⟩ : ∃ n, (P ∩ Q).card = n := ⟨_, rfl⟩
    rw [es] at h60 hsy
    obtain ⟨R, gR, r1, r2⟩ := cut_step hP hQ es (by omega)
    obtain ⟨u, eu⟩ : ∃ n, (P ∩ R).card = n := ⟨_, rfl⟩
    obtain ⟨v, ev⟩ : ∃ n, (Q ∩ R).card = n := ⟨_, rfl⟩
    rw [eu] at r1
    rw [ev] at r2
    have r1' : 187 * (2 * u + s) ≤ (187 * (2 * C.k - C.t)) := by omega
    have r2' : 187 * (2 * v + s) ≤ (187 * (2 * C.k - C.t)) := by omega
    have small' : 561 * mxT P Q R ≤ (187 * (4 * C.t - 2 * C.k)) := by
      unfold mxT mx; rw [es, eu, ev]; omega
    have hmd := miny P Q R gR small'
    have hle : mdT P Q R ≤ s := by
      unfold mdT md
      rw [es, eu, ev]
      by_contra hc
      have hu : s < u := by omega
      have hv : s < v := by omega
      have l3 := lemma3 gR (by rw [es]; omega) (by rw [eu]; omega) (by rw [ev]; omega)
      rw [es, eu, ev] at l3
      have lu : (187 * (2 * C.t - C.k)) < 374 * u := by omega
      have lv : (187 * (2 * C.t - C.k)) < 374 * v := by omega
      have l2 := two_arms_lt gR
      rw [es, eu, ev] at l2
      have l2' := l2 (by omega) (by omega) (by omega)
      omega
    have hs : s = y := by omega
    exact ⟨R, gR, by rw [eu, es]; exact r1', by rw [ev, es]; exact r2', small', by omega,
      by rw [es]; exact hs⟩
  have h217 : 187 * (2 * x + y) ≤ (187 * (2 * C.k - C.t)) := by
    obtain ⟨R, gR, r1, r2, sm, hmd, -⟩ := cut A B g.mA g.mB (by rw [ey']; omega) (by rw [ey'])
    by_contra hc
    rw [ey'] at r1 r2
    have hm := minx A B R gR sm hmd
    unfold mxT mx at hm
    unfold mdT md at hmd
    rw [ey'] at hm hmd
    omega
  have gap : ∀ P Q : Finset α, P ∈ C.H → Q ∈ C.H → (187 * (2 * C.k - 2 * C.t)) < 187 * (P ∩ Q).card →
      y ≤ (P ∩ Q).card := by
    intro P Q hP hQ h60
    by_contra hc
    obtain ⟨R, -, -, -, -, -, e⟩ := cut P Q hP hQ h60 (by omega)
    omega
  have hz97 : 187 * z + (187 * (3 * C.t - 2 * C.k)) < 187 * (x + y) := by
    have l2 := two_arms_lt g
    rw [ex', ey', ez] at l2
    have l2' := l2 (by omega) (by omega) (by omega)
    omega
  -- relabel: `(B, G, E)` of the structure is `(A, B, E)` here
  refine ⟨A, B, E, ⟨g, by rw [ez, ey']; exact hzy, by rw [ey', ex']; exact hyx,
    by rw [ex', ey']; exact h217, by rw [ey']; exact hylb, by rw [ez, ex', ey']; exact hz97,
    fun P Q hP hQ h => by rw [ey']; exact gap P Q hP hQ h, fun P Q R gP sm => ?_⟩⟩
  rw [ey', ex']
  exact ⟨miny P Q R gP sm, fun e => minx P Q R gP sm e⟩

end Bound157
