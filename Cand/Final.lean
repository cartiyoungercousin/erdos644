import Cand.Run
import Paper156977.Final

/-!
# `τ ≤ ⌈156977 k / 187000⌉ + 2·10¹²` for `k`-uniform families with property `(7,2)`

`Paper156977` is a modified copy of the steps of F. Moreno Ruiz's proof, moved to `t = 847/1009` (of `k`); the changes
are not that author's. It excludes every chosen triple with `x = |B ∩ E| < 398k/1009`. The certificate
`Cand.root_sound` excludes, for `k ≥ 10¹²`, every chosen triple with `x ≥ 398k/1009`; it starts from that proof's chosen
triple and method, and its covering patterns include the proof's 14.

The constant `2·10¹²` comes from using the trivial bound `τ ≤ 2k` for `k < 10¹²`.
-/

namespace Cand

open Finset Paper156977

variable {α : Type*} [DecidableEq α]

/-- the region of large `x`: the certificate applies to the chosen triple -/
theorem engine_region (C : Paper156977.Ctx α) (hk : KMIN ≤ C.k) (M : ℕ)
    (hM : M = 156976 * C.k / 187000 + C.k / 187000 + DELTA + 1)
    (hav : ∀ S : Finset α, S.card ≤ M → ∃ E ∈ C.H, ∀ z ∈ E, z ∉ S)
    (B G E : Finset α) (hc : Chosen C B G E) (hx : 398 * C.k ≤ 1009 * (B ∩ E).card) : False := by
  have hyx := hc.yx
  have hylb := hc.ylb
  have hxy := hc.xy
  have hzw := hc.zw
  let S : Sys α :=
    { H := C.H, k := C.k, M := M, T := 156976 * C.k / 187000, x := (B ∩ E).card, y := (B ∩ G).card
      hu := C.hu, hp := C.hp, hav := hav, hk := hk
      hM := by unfold ETAD DELTA at *; omega
      gap := by
        intro P hP Q hQ
        by_cases h : 324 * C.k < 1009 * (P ∩ Q).card
        · exact Or.inr (hc.gap P Q hP hQ h)
        · exact Or.inl (by omega)
      tri1 := by
        intro P hP Q hQ R hR hg
        have good : Good C P Q R := ⟨hP, hQ, hR, fun w h1 h2 h3 => hg w h1 h2 h3⟩
        by_cases h : 3027 * mxT P Q R ≤ 1370 * C.k
        · have h1 := (hc.min P Q R good h).1
          unfold mdT md at h1
          right
          omega
        · left
          unfold mxT mx at h
          unfold Big
          omega
      tri2 := by
        intro P hP Q hQ R hR hg hy
        have good : Good C P Q R := ⟨hP, hQ, hR, fun w h1 h2 h3 => hg w h1 h2 h3⟩
        by_cases h : 3027 * mxT P Q R ≤ 1370 * C.k
        · have h1 := hc.min P Q R good h
          unfold mdT md mxT mx at h1
          right
          omega
        · left
          unfold mxT mx at h
          unfold Big
          omega }
  have h3 : ∀ w ∈ B, w ∈ G → w ∉ E := fun w h1 h2 h3 => hc.g.e w h1 h2 h3
  refine root_false (root_sound S) B G E hc.g.mA hc.g.mB hc.g.mE h3 rfl rfl ?_ ?_ ?_ hyx ?_ ?_ ?_ ?_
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

/-- **Large `k`**: `τ(H) ≤ ⌈156977 k / 187000⌉ + 1000002` when `k ≥ 10¹²`. -/
theorem bound_large (H : Set (Finset α)) (k : ℕ) (hk : 1000000000000 ≤ k) (hu : Nine.IsUniform H k)
    (hp : Nine.HasProp H 7 2) :
    Nine.Coverable H (⌈(156977 * k : ℚ) / 187000⌉₊ + 1000002) := by
  set N := ⌈(156977 * k : ℚ) / 187000⌉₊ + 1000002 with hN
  have hk' : KMIN ≤ k := hk
  have hk0 : 0 < k := by omega
  by_contra hc
  have hav : ∀ M, M ≤ N → ∀ S : Finset α, S.card ≤ M → ∃ E ∈ H, ∀ z ∈ E, z ∉ S :=
    fun M hM S hS => Nine.exists_avoiding hc S (le_trans hS hM)
  -- the budget of the paper side
  set MP := ⌈(847 * k : ℚ) / 1009⌉₊ + 1 with hMP
  have h1 : (847 * k : ℚ) / 1009 ≤ ⌈(847 * k : ℚ) / 1009⌉₊ := Nat.le_ceil _
  have h2 : (⌈(847 * k : ℚ) / 1009⌉₊ : ℚ) < (847 * k : ℚ) / 1009 + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hM1 : 847 * k + 1009 ≤ 1009 * MP := by
    have : (847 * k : ℚ) + 1009 ≤ 1009 * (⌈(847 * k : ℚ) / 1009⌉₊ + 1) := by linarith
    rw [hMP]; exact_mod_cast this
  have hM2 : 1009 * MP < 847 * k + 2018 := by
    have : (1009 : ℚ) * (⌈(847 * k : ℚ) / 1009⌉₊ + 1) < 847 * k + 2018 := by linarith
    rw [hMP]; exact_mod_cast this
  have hMPN : MP ≤ N := by
    have hle : (847 * k : ℚ) / 1009 ≤ (156977 * k : ℚ) / 187000 := by
      have : (0 : ℚ) ≤ k := Nat.cast_nonneg _
      linarith
    have := Nat.ceil_mono hle
    omega
  let C : Paper156977.Ctx α :=
    { H := H, k := k, M := MP, hk := hk0, hu := hu, hp := hp, hav := hav MP hMPN
      hM1 := hM1, hM2 := hM2 }
  by_cases hx : ∃ B G E, Chosen C B G E ∧ 398 * C.k ≤ 1009 * (B ∩ E).card
  · obtain ⟨B, G, E, hch, hx⟩ := hx
    refine engine_region C hk' _ rfl (hav _ ?_) B G E hch hx
    show 156976 * k / 187000 + k / 187000 + DELTA + 1 ≤ N
    have hsum : 187000 * (156976 * k / 187000 + k / 187000) ≤ 156977 * k := by omega
    have hq : ((156976 * k / 187000 + k / 187000 : ℕ) : ℚ) ≤ (156977 * k : ℚ) / 187000 := by
      have : (187000 : ℚ) * ((156976 * k / 187000 + k / 187000 : ℕ) : ℚ) ≤ 156977 * k := by
        exact_mod_cast hsum
      linarith
    have := Nat.ceil_mono hq
    rw [Nat.ceil_natCast] at this
    unfold DELTA
    omega
  · refine Paper156977.Ctx.contradiction C fun B G E hch => ?_
    by_contra h
    exact hx ⟨B, G, E, hch, not_lt.1 h⟩

/-- **The theorem**: `τ(H) ≤ ⌈156977 k / 187000⌉ + 2·10¹²`, for every `k`. -/
theorem bound_156977 (H : Set (Finset α)) (k : ℕ) (hu : Nine.IsUniform H k)
    (hp : Nine.HasProp H 7 2) :
    Nine.Coverable H (⌈(156977 * k : ℚ) / 187000⌉₊ + 2000000000000) := by
  by_cases hk : k < 1000000000000
  · obtain ⟨S, hS, h⟩ := two_k H k hu hp
    exact ⟨S, le_trans hS (by omega), h⟩
  · obtain ⟨S, hS, h⟩ := bound_large H k (not_lt.1 hk) hu hp
    exact ⟨S, le_trans hS (by omega), h⟩

#print axioms bound_large
#print axioms bound_156977

end Cand
