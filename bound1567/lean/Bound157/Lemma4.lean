import Bound157.Lemma4b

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
