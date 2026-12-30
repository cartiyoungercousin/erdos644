import Cand.Run
import Bound157.Lemma4

/-!
# `τ ≤ ⌈BUDGET k / 187000⌉ + 2·10¹²` for `k`-uniform families with property `(7,2)`

Built on F. Moreno Ruiz's proof of 157k/187 ("A bound of 157/187 for property (7,2)",
https://github.com/f3rnandomoreno/erdos-644-transversal-bounds): its Lemmas 1-4 (formalised here with the
budget variable), and, as moves of the computer search, its first request (G) and 12 of its covering patterns.
No later lemma of that proof is assumed.
The upper gap (`upper_gap`) and the requests R (second reply), N (Lemma C4 query), D (forcing query C9) and
O (third trace cut) used by the certificate are due to L. Lopez Sanz (direction) and OpenAI Codex (repository
`erdos-644-adaptive`, sixth note).  Only the choice of those questions is used; every reply is rebuilt here.
`Bound157` is that port of Lemmas 1-4 (the changes to it are ours); the certificate `Cand.root_sound`
excludes the triple for `k ≥ 10¹²`.

The budget is the single constant `Cand.BUDGET` (`Cand/Check.lean`).  Another value needs new data
(`Cand/Data`, `Cand/P`, `Cand/Top.lean`, `Cand/Run.lean`) and nothing else in this file; `Cand/Bound1567.lean`
states the present value with numerals.  The port of Lemmas 1-4 needs `31 k ≤ 37 t` and `7 t ≤ 6 k`, so
`156681 ≤ BUDGET ≤ 160286`.

The constant `2·10¹²` comes from using the trivial bound `τ ≤ 2k` for `k < 10¹²`.
-/

namespace Cand

open Finset

variable {α : Type*} [DecidableEq α]

/-- **The upper gap** (L. Lopez Sanz / OpenAI Codex): two members meet in at most `2k - t - 2y` points or in at
least `(4t - 2k) / 3`, where `y` is the middle double of the chosen triple.  Otherwise a balanced request on the
pair gives a good triple with a smaller middle double. -/
theorem upper_gap (C : Bound157.Ctx α) (B G E : Finset α) (hc : Bound157.Chosen C B G E) (P Q : Finset α)
    (hP : P ∈ C.H) (hQ : Q ∈ C.H) :
    (P ∩ Q).card + C.t + 2 * (B ∩ G).card ≤ 2 * C.k ∨
      4 * (C.t : ℤ) - 2 * C.k ≤ 3 * ((P ∩ Q).card : ℕ) := by
  by_contra hcon
  rw [not_or, not_le, not_le] at hcon
  obtain ⟨h1, h2⟩ := hcon
  have hM1 := C.hM1
  have hM2 := C.hM2
  have hlo := C.hlo
  have hhi := C.hhi
  have hk := C.hk
  have hylb := hc.ylb
  obtain ⟨s, es⟩ : ∃ n, (P ∩ Q).card = n := ⟨_, rfl⟩
  obtain ⟨y, ey⟩ : ∃ n, (B ∩ G).card = n := ⟨_, rfl⟩
  rw [es] at h1 h2
  rw [ey] at h1 hylb
  obtain ⟨R, gR, r1, r2⟩ := Bound157.cut_step hP hQ es (by omega)
  obtain ⟨u, eu⟩ : ∃ n, (P ∩ R).card = n := ⟨_, rfl⟩
  obtain ⟨v, ev⟩ : ∃ n, (Q ∩ R).card = n := ⟨_, rfl⟩
  rw [eu] at r1
  rw [ev] at r2
  have hu : u < y := by omega
  have hv : v < y := by omega
  have hxy := hc.xy
  have hyx := hc.yx
  rw [ey] at hxy hyx
  have hm := hc.min P Q R gR (by
    unfold Bound157.mxT Bound157.mx
    rw [es, eu, ev]
    omega)
  have hm1 := hm.1
  unfold Bound157.mdT Bound157.md at hm1
  rw [es, eu, ev, ey] at hm1
  omega

/-- no chosen triple exists when `k` is large: the certificate applies to it -/
theorem chosen_false (C : Bound157.Ctx α) (hk : KMIN ≤ C.k) (htT : C.t = T1N * C.k / 187000)
    (M : ℕ) (hM : M = C.t + C.k / 187000 + DELTA + 1)
    (hav : ∀ S : Finset α, S.card ≤ M → ∃ E ∈ C.H, ∀ z ∈ E, z ∉ S)
    (B G E : Finset α) (hc : Bound157.Chosen C B G E) : False := by
  have hyx := hc.yx
  have hzy := hc.zy
  have hylb := hc.ylb
  have hxy := hc.xy
  have hzw := hc.zw
  have hlo := C.hlo
  have hhi := C.hhi
  let S : Sys α :=
    { H := C.H, k := C.k, M := M, T := C.t, x := (B ∩ E).card, y := (B ∩ G).card
      hu := C.hu, hp := C.hp, hav := hav, hk := hk
      hM := by unfold ETAD DELTA at *; omega
      gap := by
        intro P hP Q hQ
        by_cases h : 187 * (2 * C.k - 2 * C.t) < 187 * (P ∩ Q).card
        · exact Or.inr (hc.gap P Q hP hQ h)
        · exact Or.inl (by omega)
      up := fun P hP Q hQ => upper_gap C B G E hc P Q hP hQ
      tri1 := by
        intro P hP Q hQ R hR hg
        have good : Bound157.Good C P Q R := ⟨hP, hQ, hR, fun w h1 h2 h3 => hg w h1 h2 h3⟩
        by_cases h : 561 * Bound157.mxT P Q R ≤ 187 * (4 * C.t - 2 * C.k)
        · have h1 := (hc.min P Q R good h).1
          unfold Bound157.mdT Bound157.md at h1
          right
          omega
        · left
          unfold Bound157.mxT Bound157.mx at h
          unfold Big
          omega
      tri2 := by
        intro P hP Q hQ R hR hg hy
        have good : Bound157.Good C P Q R := ⟨hP, hQ, hR, fun w h1 h2 h3 => hg w h1 h2 h3⟩
        by_cases h : 561 * Bound157.mxT P Q R ≤ 187 * (4 * C.t - 2 * C.k)
        · have h1 := hc.min P Q R good h
          unfold Bound157.mdT Bound157.md Bound157.mxT Bound157.mx at h1
          right
          omega
        · left
          unfold Bound157.mxT Bound157.mx at h
          unfold Big
          omega }
  have h3 : ∀ w ∈ B, w ∈ G → w ∉ E := fun w h1 h2 h3 => hc.g.e w h1 h2 h3
  refine root_false (root_sound S) B G E hc.g.mA hc.g.mB hc.g.mE h3 rfl rfl ?_ ?_ ?_ hyx ?_ ?_ ?_
  all_goals
    dsimp only [S]
    omega

/-- the trivial bound -/
theorem two_k (H : Set (Finset α)) (k : ℕ) (hu : Nine.IsUniform H k) (hp : Nine.HasProp H 7 2) :
    Nine.Coverable H (2 * k) := by
  by_cases h0 : ∃ A, A ∈ H
  swap
  · exact ⟨∅, by simp, fun E hE => absurd ⟨E, hE⟩ h0⟩
  obtain ⟨A, hA⟩ := h0
  by_cases h1 : ∀ E ∈ H, (E ∩ A).Nonempty
  · exact ⟨A, by rw [hu A hA]; omega, h1⟩
  push Not at h1
  obtain ⟨B, hB, hBA⟩ := h1
  refine ⟨A ∪ B, le_trans (card_union_le _ _) (by rw [hu A hA, hu B hB]; omega), fun E hE => ?_⟩
  obtain ⟨x, y, h2, h3⟩ := hp.pair A [B, E] (by simp) hA (by
    intro F hF
    rcases List.mem_cons.1 hF with rfl | hF
    · exact hB
    · rw [List.mem_singleton] at hF; subst hF; exact hE)
  have dis : ∀ w, w ∈ B → w ∉ A := fun w hw hwA => by
    have : w ∈ B ∩ A := mem_inter.2 ⟨hw, hwA⟩
    rw [hBA] at this
    simp at this
  have hB' := h3 B List.mem_cons_self
  have hE' := h3 E (List.mem_cons_of_mem _ List.mem_cons_self)
  rcases hE' with h | h
  · refine ⟨x, mem_inter.2 ⟨h, mem_union.2 ?_⟩⟩
    rcases h2 with hxA | hyA
    · exact Or.inl hxA
    · rcases hB' with hxB | hyB
      · exact Or.inr hxB
      · exact absurd hyA (dis y hyB)
  · refine ⟨y, mem_inter.2 ⟨h, mem_union.2 ?_⟩⟩
    rcases h2 with hxA | hyA
    · rcases hB' with hxB | hyB
      · exact absurd hxA (dis x hxB)
      · exact Or.inr hyB
    · exact Or.inl hyA

/-- **Large `k`**: `τ(H) ≤ ⌈BUDGET k / 187000⌉ + 1000002` when `k ≥ 10¹²`. -/
theorem bound_large (H : Set (Finset α)) (k : ℕ) (hk : 1000000000000 ≤ k) (hu : Nine.IsUniform H k)
    (hp : Nine.HasProp H 7 2) :
    Nine.Coverable H (⌈(BUDGET * k : ℚ) / 187000⌉₊ + 1000002) := by
  set N := ⌈(BUDGET * k : ℚ) / 187000⌉₊ + 1000002 with hN
  have hk' : KMIN ≤ k := hk
  have hk0 : 0 < k := by omega
  by_contra hc
  have hav : ∀ M, M ≤ N → ∀ S : Finset α, S.card ≤ M → ∃ E ∈ H, ∀ z ∈ E, z ∉ S :=
    fun M hM S hS => Nine.exists_avoiding hc S (le_trans hS hM)
  -- the budget: `t = ⌊(BUDGET - 1) k / 187000⌋`
  set t := T1N * k / 187000 with ht
  have hBud : BUDGET = T1N + 1 := by decide
  -- the range of budgets for which the port of Lemmas 1-4 applies
  have hr : 156680 ≤ T1N ∧ T1N ≤ 160285 := by decide
  have hr1 : 156680 * k ≤ T1N * k := Nat.mul_le_mul_right k hr.1
  have hr2 : T1N * k ≤ 160285 * k := Nat.mul_le_mul_right k hr.2
  have hsum : 187000 * (t + k / 187000) ≤ BUDGET * k := by
    have h1 : 187000 * t ≤ T1N * k := Nat.mul_div_le _ _
    have h2 : 187000 * (k / 187000) ≤ k := Nat.mul_div_le _ _
    rw [hBud, Nat.add_mul, Nat.one_mul, Nat.mul_add]
    exact Nat.add_le_add h1 h2
  have hMN : t + k / 187000 + DELTA + 1 ≤ N := by
    have hq : ((t + k / 187000 : ℕ) : ℚ) ≤ (BUDGET * k : ℚ) / 187000 := by
      have : (187000 : ℚ) * ((t + k / 187000 : ℕ) : ℚ) ≤ BUDGET * k := by exact_mod_cast hsum
      linarith
    have := Nat.ceil_mono hq
    rw [Nat.ceil_natCast] at this
    unfold DELTA
    omega
  let C : Bound157.Ctx α :=
    { H := H, k := k, M := t + 1, t := t
      hlo := by omega
      hhi := by omega
      hk := hk0, hu := hu, hp := hp
      hav := hav (t + 1) (by unfold DELTA at hMN; omega)
      hM1 := by omega
      hM2 := by omega }
  obtain ⟨B, G, E, hch⟩ := Bound157.exists_chosen C
  exact chosen_false C hk' ht _ rfl (hav _ hMN) B G E hch

/-- `τ(H) ≤ ⌈BUDGET k / 187000⌉ + 2·10¹²`, for every `k`. -/
theorem bound_budget (H : Set (Finset α)) (k : ℕ) (hu : Nine.IsUniform H k)
    (hp : Nine.HasProp H 7 2) :
    Nine.Coverable H (⌈(BUDGET * k : ℚ) / 187000⌉₊ + 2000000000000) := by
  by_cases hk : k < 1000000000000
  · obtain ⟨S, hS, h⟩ := two_k H k hu hp
    exact ⟨S, le_trans hS (by omega), h⟩
  · obtain ⟨S, hS, h⟩ := bound_large H k (not_lt.1 hk) hu hp
    exact ⟨S, le_trans hS (by omega), h⟩

end Cand
