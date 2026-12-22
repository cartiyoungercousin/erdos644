import Cert8575.Cells

/-!
# The game: anchor, reply, leaves

`Anchor α` packages a hypothetical counterexample with a pencil `E, F, G` of least potential
`8 s₁ + s₂` (`s₁ ≥ s₂` the two largest pairwise intersections).
`Good A cuts` says: the profile of the anchor does not satisfy all of `cuts`.
-/

namespace Cert8575
open Erdos644 Cert087

/-- the three numbers entering the potential of a triple `(A, B, C)`: `|A∩B|, |C∩A|, |C∩B|` -/
def wt {α : Type*} [DecidableEq α] (A B C : Finset α) : ℕ → ℕ
  | 0 => (A ∩ B).card
  | 1 => (C ∩ A).card
  | _ => (C ∩ B).card

/-- a counterexample together with a pencil of least potential -/
structure Anchor (α : Type*) [DecidableEq α] where
  H : Finset (Finset α)
  k : ℕ
  T : ℕ
  E : Finset α
  F : Finset α
  G : Finset α
  hprop : HasPropertyAtMost H 7 2
  hτ : ¬ CoverableBy H T
  hunif : IsUniform H k
  hk : 0 < k
  hT : 3001 * k + 10500 ≤ 3500 * T
  hE : E ∈ H
  hF : F ∈ H
  hG : G ∈ H
  good : IsGoodTriple E F G
  yx : (E ∩ G).card ≤ (E ∩ F).card
  zy : (F ∩ G).card ≤ (E ∩ G).card
  least : ∀ A ∈ H, ∀ B ∈ H, ∀ C ∈ H, IsGoodTriple A B C →
    ∃ ij ∈ pairs, 1000 * (E ∩ F).card + (E ∩ G).card ≤ 1000 * wt A B C ij.1 + wt A B C ij.2
  loose : ∀ A ∈ H, ∀ B ∈ H, ∀ C ∈ H, IsGoodTriple A B C →
    2 * T + ((A ∩ B).card + (A ∩ C).card + (B ∩ C).card) ≤ 3 * k + 1

section
variable {α : Type*} [DecidableEq α] (A : Anchor α)

/-- the anchor's profile satisfies the cut `q` -/
def Sat (q : Cut) : Prop :=
  q.h0 * ((A.E ∩ A.F).card : ℤ) + q.h1 * ((A.E ∩ A.G).card : ℤ) + q.h2 * ((A.F ∩ A.G).card : ℤ) ≤ q.c * (A.k : ℤ)

/-- the anchor's profile is not in the cell given by `cuts` -/
def Good (cuts : List Cut) : Prop := (∀ q ∈ cuts, Sat A q) → False

variable {A}

theorem good_split {cuts : List Cut} (q : Cut) (h1 : Good A (cuts ++ [q])) (h2 : Good A (cuts ++ [q.neg])) :
    Good A cuts := by
  intro h
  have app : ∀ q', Sat A q' → ∀ r ∈ cuts ++ [q'], Sat A r := by
    intro q' hq r hr
    rcases List.mem_append.1 hr with hr | hr
    · exact h r hr
    · rw [List.mem_singleton.1 hr]; exact hq
  by_cases hq : Sat A q
  · exact h1 (app q hq)
  · refine h2 (app q.neg ?_)
    unfold Sat at hq ⊢
    simp only [Cut.neg]
    linarith

lemma Anchor.quad (A : Anchor α) {K : Finset α} (hK : K ∈ A.H) : Quad A.E A.F A.G K A.k :=
  ⟨fun x a b c => A.good.not_mem x ⟨a, b, c⟩, A.hunif _ A.hE, A.hunif _ A.hF, A.hunif _ A.hG, A.hunif _ hK⟩

set_option linter.unusedTactic false in
lemma prof_holds {K : Finset α} (hK : K ∈ A.H) {cuts : List Cut} (h : ∀ q ∈ cuts, Sat A q) :
    ∀ r ∈ profRows cuts, r.holds (cnt A.E A.F A.G K) A.k := by
  have hl := A.loose _ A.hE _ A.hF _ A.hG A.good
  have hT := A.hT
  have hyx := A.yx
  have hzy := A.zy
  have q := A.quad hK
  have h3 := part3 A.E A.F A.G (fun x a b c => q.good x a b c)
  rw [q.cE] at h3
  intro r hr
  rcases List.mem_append.1 hr with hr | hr
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      -- `simp` closes some of the rows
      (rw [holds_le]; simp [ev, evl, cnt]; try omega)
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hr
    have := h c hc
    unfold Sat at this
    unfold Cut.row
    rw [holds_le]; simp [ev, evl, cnt]; linarith

lemma hT' (A : Anchor α) : 3001 * (A.k:ℤ) + 10500 ≤ 3500 * (A.T:ℤ) := by exact_mod_cast A.hT

/-! ## requests -/

lemma round_up {d D : ℤ} {s : ℕ} (hD : 0 < D) (h0 : 0 ≤ d) (h1 : d ≤ D * s) :
    ∃ n : ℕ, n ≤ s ∧ d ≤ D * n ∧ D * n ≤ d + (D - 1) ∧ (D ∣ d → D * n ≤ d) := by
  have a1 := Int.emod_add_mul_ediv (d + D - 1) D
  have a2 := Int.emod_nonneg (d + D - 1) hD.ne'
  have a3 := Int.emod_lt_of_pos (d + D - 1) hD
  set n := (d + D - 1) / D
  have n0 : 0 ≤ n := Int.ediv_nonneg (by linarith) hD.le
  have ns : n ≤ s := by
    by_contra hc
    have h2 : (s:ℤ) + 1 ≤ n := by linarith [not_le.1 hc]
    have := mul_le_mul_of_nonneg_left h2 hD.le
    linarith
  refine ⟨n.toNat, by omega, ?_, ?_, ?_⟩ <;> rw [Int.toNat_of_nonneg n0]
  · linarith
  · linarith
  · rintro ⟨e, rfl⟩
    refine mul_le_mul_of_nonneg_left ?_ hD.le
    by_contra hc
    have := mul_le_mul_of_nonneg_left (show e + 1 ≤ n by linarith [not_le.1 hc]) hD.le
    linarith

/-- a cell that is not marked by `rnd` has a requested amount that is a whole number of points -/
lemma rnd_dvd (u : ℕ → ℤ) (κ : ℤ) {P : Plan} {c : ℕ} (h : rnd P c = false) :
    (P.dp : ℤ) ∣ ev u κ (reqAff P c) := by
  unfold reqAff
  split_ifs with hs
  · rw [ev_smul]; exact ⟨_, rfl⟩
  · simp only [rnd, hs, Bool.not_false, Bool.true_and, Bool.not_eq_false', Bool.and_eq_true,
      decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, ⟨c', hc⟩⟩, ⟨d, hd⟩⟩ :=
      And.imp (And.imp (And.imp Int.dvd_of_emod_eq_zero Int.dvd_of_emod_eq_zero) Int.dvd_of_emod_eq_zero)
        Int.dvd_of_emod_eq_zero h
    refine ⟨b * u 0 + c' * u 1 + d * u 2 + a * κ, ?_⟩
    simp only [ev, evl, ha, hb, hc, hd]
    ring

lemma checkValid_sound {u : ℕ → ℤ} {κ : ℤ} (hκ : 0 < κ) {rows : List Row} (h : ∀ r ∈ rows, r.holds u κ) :
    ∀ (tgs : List Aff) (ys : List ℕ), checkValidAux rows tgs ys = true → ∀ tg ∈ tgs, ev u κ tg ≤ 0
  | [], _, _, tg, htg => by simp at htg
  | f :: tgs, [], hc, _, _ => by simp [checkValidAux] at hc
  | f :: tgs, y :: ys, hc, tg, htg => by
    simp only [checkValidAux, Bool.and_eq_true] at hc
    rcases List.mem_cons.1 htg with rfl | htg
    · exact checkDual_sound u κ hκ h hc.1
    · exact checkValid_sound hκ h tgs ys hc.2 tg htg

lemma branch_exists {u : ℕ → ℤ} {κ : ℤ} : ∀ cs : List ℕ, (∀ c ∈ cs, ∃ ij ∈ pairs, (potRow c ij).holds u κ) →
    ∃ br ∈ branches cs, ∀ r ∈ br, r.holds u κ
  | [], _ => ⟨[], by simp [branches], by simp⟩
  | c :: cs, h => by
    obtain ⟨ij, hij, h1⟩ := h c List.mem_cons_self
    obtain ⟨br, hbr, h2⟩ := branch_exists cs (fun c hc => h c (List.mem_cons_of_mem _ hc))
    refine ⟨potRow c ij :: br, ?_, fun r hr => ?_⟩
    · simp only [branches]
      exact List.mem_flatMap.2 ⟨ij, hij, List.mem_map.2 ⟨br, hbr, rfl⟩⟩
    · rcases List.mem_cons.1 hr with rfl | hr
      · exact h1
      · exact h2 r hr

lemma roots_sound {w : ℕ → ℕ → Tree → Bool} {R c : ℕ} : ∀ (brs : List (List Row)) (ts : List Tree),
    checkRoots w R c brs ts = true → ∀ br ∈ brs, smallRows br = true ∧
      ∃ t, w (R + BW ^ c * encRows br) (c + br.length) t = true
  | [], _, _, br, h => by simp at h
  | b :: brs, [], hc, _, _ => by simp [checkRoots] at hc
  | b :: brs, t :: ts, hc, br, h => by
    simp only [checkRoots, Bool.and_eq_true] at hc
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨hc.1.1, t, hc.1.2⟩
    · exact roots_sound brs ts hc.2 br h

lemma sum6 (f : ℕ → ℤ) : ((List.range 6).map f).sum = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  simp [List.range, List.range.loop]; ring

lemma ev_tr (κ : ℤ) {E F G K : Finset α} {k : ℕ} (hκ : κ = k) (q : Quad E F G K k) :
    ev (cnt E F G K) κ (tr 1) = ((K ∩ E).card : ℤ) ∧ ev (cnt E F G K) κ (tr 2) = ((K ∩ F).card : ℤ) ∧
    ev (cnt E F G K) κ (tr 4) = ((K ∩ G).card : ℤ) := by
  subst hκ
  obtain ⟨t1, t2, t3, -⟩ := traces q
  have e1 : (List.range 6).filter (fun c => mem c &&& 1 != 0) = [0, 1, 3] := by decide
  have e2 : (List.range 6).filter (fun c => mem c &&& 2 != 0) = [0, 2, 4] := by decide
  have e4 : (List.range 6).filter (fun c => mem c &&& 4 != 0) = [1, 2, 5] := by decide
  refine ⟨?_, ?_, ?_⟩
  · unfold tr; rw [e1, ev_sum, t1]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ev_kv (show 0 < 6 by decide),
      ev_kv (show 1 < 6 by decide), ev_kv (show 3 < 6 by decide)]
    push_cast; ring
  · unfold tr; rw [e2, ev_sum, t2]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ev_kv (show 0 < 6 by decide),
      ev_kv (show 2 < 6 by decide), ev_kv (show 4 < 6 by decide)]
    push_cast; ring
  · unfold tr; rw [e4, ev_sum, t3]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ev_kv (show 1 < 6 by decide),
      ev_kv (show 2 < 6 by decide), ev_kv (show 5 < 6 by decide)]
    push_cast; ring

/-- the rows of a sealed cell: its two members and the reply form a pencil -/
lemma sealed_rows {K : Finset α} (hK : K ∈ A.H) {c : ℕ} (hc : c < 3) (h0 : K ∩ cell A.E A.F A.G c = ∅) :
    ev (cnt A.E A.F A.G K) A.k ((Aff.smul 1750 (Aff.sum [size c, tr (edge1 c), tr (edge2 c)])).add (cst (-2249))) ≤ 0 ∧
    ∃ ij ∈ pairs, (potRow c ij).holds (cnt A.E A.F A.G K) A.k := by
  have q := A.quad hK
  obtain ⟨t1, t2, t4⟩ := ev_tr A.k rfl q
  have s := ev_size q c
  have hT := A.hT
  have hx : ev (cnt A.E A.F A.G K) A.k (var 0) = ((A.E ∩ A.F).card : ℤ) := ev_size q 0
  have hy : ev (cnt A.E A.F A.G K) A.k (var 1) = ((A.E ∩ A.G).card : ℤ) := ev_size q 1
  -- the general statement for the two members through the cell
  have gen : ∀ P ∈ A.H, ∀ Q ∈ A.H, cell A.E A.F A.G c = P ∩ Q →
      ev (cnt A.E A.F A.G K) A.k (tr (edge1 c)) = ((K ∩ P).card : ℤ) →
      ev (cnt A.E A.F A.G K) A.k (tr (edge2 c)) = ((K ∩ Q).card : ℤ) →
      ev (cnt A.E A.F A.G K) A.k ((Aff.smul 1750 (Aff.sum [size c, tr (edge1 c), tr (edge2 c)])).add (cst (-2249))) ≤ 0 ∧
      ∃ ij ∈ pairs, (potRow c ij).holds (cnt A.E A.F A.G K) A.k := by
    intro P hP Q hQ hcell e1 e2
    have hg : IsGoodTriple P Q K := by
      unfold IsGoodTriple; rw [← hcell, Finset.inter_comm]; exact h0
    rw [hcell] at s
    constructor
    · have hl := A.loose P hP Q hQ K hK hg
      rw [Finset.inter_comm P K, Finset.inter_comm Q K] at hl
      rw [ev_add, ev_smul, ev_sum, ev_cst]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s, e1, e2]
      omega
    · obtain ⟨ij, hij, hle⟩ := A.least P hP Q hQ K hK hg
      refine ⟨ij, hij, ?_⟩
      have w : ∀ i, ev (cnt A.E A.F A.G K) A.k (weightW c i) = (wt P Q K i : ℤ) := by
        intro i
        match i with
        | 0 => exact s
        | 1 => exact e1
        | n + 2 => exact e2
      unfold potRow
      rw [holds_le, ev_sub, ev_sub, ev_add, ev_smul, ev_smul, w, w, hx, hy]
      omega
  have hc' : c = 0 ∨ c = 1 ∨ c = 2 := by omega
  rcases hc' with rfl | rfl | rfl
  · exact gen _ A.hE _ A.hF rfl t1 t2
  · exact gen _ A.hE _ A.hG rfl t1 t4
  · exact gen _ A.hF _ A.hG rfl t2 t4

lemma sealed_lt {sl c : ℕ} (h : sealedB sl c = true) : c < 3 := by
  simp only [sealedB, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1

/-- the request of a valid plan has a reply, and all rows of the plan hold for it -/
lemma reply_exists {cuts : List Cut} (h : ∀ q ∈ cuts, Sat A q) (P : Plan) (hdp : 0 < P.dp)
    (hrn : rndN P 0 + rndN P 1 + rndN P 2 + rndN P 3 + rndN P 4 + rndN P 5 ≤ 4) (valid : List ℕ)
    (hv : checkValidAux (profRows cuts) (validTargets P) valid = true) :
    ∃ K ∈ A.H, (∀ c, sealedB P.sl c = true → K ∩ cell A.E A.F A.G c = ∅) ∧
      ∀ c < 6, ev (cnt A.E A.F A.G K) A.k ((Aff.smul P.dp ((kv c).sub (size c))).add (reqAff P c)) ≤ 0 := by
  classical
  have hκ : (0:ℤ) < A.k := by exact_mod_cast A.hk
  have hD : (0:ℤ) < P.dp := by exact_mod_cast hdp
  -- the request amounts do not depend on the reply
  have indep : ∀ K c, ev (cnt A.E A.F A.G K) A.k (reqAff P c) = ev (cnt A.E A.F A.G A.E) A.k (reqAff P c) := by
    intro K c
    unfold reqAff
    split_ifs with hs
    · have hc := sealed_lt hs
      rw [ev_smul, ev_smul]
      have hc' : c = 0 ∨ c = 1 ∨ c = 2 := by omega
      rcases hc' with rfl | rfl | rfl <;> simp [size, var, ev, evl, List.range, List.range.loop, cnt]
    · simp [ev, evl, cnt]
  have q := A.quad A.hE
  set u := cnt A.E A.F A.G A.E with hu
  have val := checkValid_sound hκ (prof_holds A.hE h) _ _ hv
  have bounds : ∀ c < 6, 0 ≤ ev u A.k (reqAff P c) ∧
      ev u A.k (reqAff P c) ≤ P.dp * ((cell A.E A.F A.G c).card : ℤ) := by
    intro c hc
    cases hs : sealedB P.sl c with
    | true =>
      have : reqAff P c = Aff.smul P.dp (size c) := by simp [reqAff, hs]
      rw [this, ev_smul, hu, ev_size q]
      exact ⟨mul_nonneg hD.le (Int.natCast_nonneg _), le_rfl⟩
    | false =>
      have mem : ∀ f ∈ [Aff.smul (-1) (reqAff P c), (reqAff P c).sub (Aff.smul P.dp (size c))],
          f ∈ validTargets P := fun f hf => List.mem_append_left _
        (List.mem_flatMap.2 ⟨c, List.mem_filter.2 ⟨List.mem_range.2 hc, by simp [hs]⟩, hf⟩)
      have h1 := val _ (mem (Aff.smul (-1) (reqAff P c)) (by simp))
      have h2 := val _ (mem ((reqAff P c).sub (Aff.smul P.dp (size c))) (by simp))
      rw [ev_smul] at h1
      rw [ev_sub, ev_smul, ev_size q] at h2
      exact ⟨by linarith, by linarith⟩
  have budget : 3500 * (ev u A.k (reqAff P 0) + ev u A.k (reqAff P 1) + ev u A.k (reqAff P 2) +
      ev u A.k (reqAff P 3) + ev u A.k (reqAff P 4) + ev u A.k (reqAff P 5)) ≤ 3001 * P.dp * A.k := by
    have := val _ (List.mem_append_right _ (List.mem_singleton.2 rfl))
    rw [ev_add, ev_smul, ev_cst, ev_sum, List.map_map, sum6] at this
    simp only [Function.comp] at this
    linarith
  have pick : ∀ c, ∃ R : Finset α, R ⊆ cell A.E A.F A.G c ∧ (c < 6 →
      ev u A.k (reqAff P c) ≤ P.dp * (R.card : ℤ) ∧ P.dp * (R.card : ℤ) ≤ ev u A.k (reqAff P c) + rndN P c * ((P.dp : ℤ) - 1)) := by
    intro c
    by_cases hc : c < 6
    · obtain ⟨b1, b2⟩ := bounds c hc
      obtain ⟨n, n1, n2, n3, n4⟩ := round_up hD b1 b2
      obtain ⟨R, hR, hRc⟩ := Finset.exists_subset_card_eq n1
      refine ⟨R, hR, fun _ => ?_⟩
      rw [hRc]
      refine ⟨n2, ?_⟩
      unfold rndN
      cases hr : rnd P c with
      | true => simpa using n3
      | false => simpa using n4 (rnd_dvd u A.k hr)
    · exact ⟨∅, Finset.empty_subset _, fun h => absurd h hc⟩
  choose R hRs hR using pick
  set D := (Finset.range 6).biUnion R with hDdef
  have Dcard : D.card ≤ A.T := by
    have h1 : D.card ≤ ∑ c ∈ Finset.range 6, (R c).card := Finset.card_biUnion_le
    have h2 : (∑ c ∈ Finset.range 6, (R c).card) =
        (R 0).card + (R 1).card + (R 2).card + (R 3).card + (R 4).card + (R 5).card := by
      simp [Finset.sum_range_succ]
    have r0 := (hR 0 (by decide)).2
    have r1 := (hR 1 (by decide)).2
    have r2 := (hR 2 (by decide)).2
    have r3 := (hR 3 (by decide)).2
    have r4 := (hR 4 (by decide)).2
    have r5 := (hR 5 (by decide)).2
    set N : ℤ := ((R 0).card : ℤ) + (R 1).card + (R 2).card + (R 3).card + (R 4).card + (R 5).card with hN
    have hrn' : (rndN P 0 : ℤ) + rndN P 1 + rndN P 2 + rndN P 3 + rndN P 4 + rndN P 5 ≤ 4 := by exact_mod_cast hrn
    have h0 := mul_le_mul_of_nonneg_right hrn' (show (0:ℤ) ≤ (P.dp : ℤ) - 1 by linarith)
    have h3 : (P.dp : ℤ) * (3500 * N) < P.dp * (3001 * A.k + 14000) := by rw [hN]; linarith
    have h4 := lt_of_mul_lt_mul_left h3 hD.le
    have := hT' A
    omega
  obtain ⟨K, hK, hKD⟩ := exists_response A.hτ Dcard
  have miss : ∀ c < 6, ∀ x ∈ K, x ∉ R c := fun c hc x hx hxR =>
    Finset.disjoint_left.1 hKD hx (Finset.mem_biUnion.2 ⟨c, Finset.mem_range.2 hc, hxR⟩)
  refine ⟨K, hK, fun c hs => ?_, fun c hc => ?_⟩
  · have hc : c < 6 := by have := sealed_lt hs; omega
    have e : ev u A.k (reqAff P c) = P.dp * ((cell A.E A.F A.G c).card : ℤ) := by
      have : reqAff P c = Aff.smul P.dp (size c) := by simp [reqAff, hs]
      rw [this, ev_smul, hu, ev_size q]
    have h1 := (hR c hc).1
    rw [e] at h1
    have h2 := le_of_mul_le_mul_left h1 hD
    have full : R c = cell A.E A.F A.G c := Finset.eq_of_subset_of_card_le (hRs c) (by exact_mod_cast h2)
    apply Finset.eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨a, b⟩ := Finset.mem_inter.1 hx
    exact miss c hc x a (full ▸ b)
  · have qK := A.quad hK
    rw [ev_add, ev_smul, ev_sub, ev_kv hc, ev_size qK, indep K c]
    have h1 := (hR c hc).1
    have h2 : (K ∩ cell A.E A.F A.G c).card + (R c).card ≤ (cell A.E A.F A.G c).card := by
      rw [← Finset.card_union_of_disjoint]
      · exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_right (hRs c))
      · rw [Finset.disjoint_left]
        exact fun x hx => miss c hc x (Finset.mem_inter.1 hx).1
    have h3 : ((K ∩ cell A.E A.F A.G c).card : ℤ) - (cell A.E A.F A.G c).card ≤ -((R c).card : ℤ) := by omega
    have := mul_le_mul_of_nonneg_left h3 hD.le
    linarith

lemma base_holds {K : Finset α} (hK : K ∈ A.H) (P : Plan)
    (hs : ∀ c, sealedB P.sl c = true → K ∩ cell A.E A.F A.G c = ∅)
    (hcap : ∀ c < 6, ev (cnt A.E A.F A.G K) A.k ((Aff.smul P.dp ((kv c).sub (size c))).add (reqAff P c)) ≤ 0) :
    ∀ r ∈ baseRows P, r.holds (cnt A.E A.F A.G K) A.k := by
  have q := A.quad hK
  have tot : ev (cnt A.E A.F A.G K) A.k (Aff.sum ((List.range 7).map kv)) = A.k := by
    obtain ⟨-, -, -, t⟩ := traces q
    have e : (List.range 7).map kv = [kv 0, kv 1, kv 2, kv 3, kv 4, kv 5, kv 6] := rfl
    rw [e, ev_sum]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ev_kv (show 0 < 6 by decide),
      ev_kv (show 1 < 6 by decide), ev_kv (show 2 < 6 by decide), ev_kv (show 3 < 6 by decide),
      ev_kv (show 4 < 6 by decide), ev_kv (show 5 < 6 by decide), ev_kv6]
    omega
  intro r hr
  unfold baseRows at hr
  rcases List.mem_append.1 hr with hr | hr
  · rcases List.mem_append.1 hr with hr | hr
    · rcases List.mem_append.1 hr with hr | hr
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hr
        rw [holds_le, ev_smul]
        have : 0 ≤ ev (cnt A.E A.F A.G K) A.k (kv c) := by
          by_cases h6 : c < 6
          · rw [ev_kv h6]; exact Int.natCast_nonneg _
          · have : c = 6 := by have := List.mem_range.1 hc; omega
            rw [this, ev_kv6]; exact Int.natCast_nonneg _
        linarith
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hr
        rw [holds_le]; exact hcap c (List.mem_range.1 hc)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · rw [holds_le, ev_add, tot, ev_cst]; linarith
      · rw [holds_le, ev_sub, tot, ev_cst]; linarith
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hr
    have := (List.mem_filter.1 hc).2
    rw [holds_le]; exact (sealed_rows hK (sealed_lt this) (hs c this)).1

theorem good_leaf (cuts : List Cut) (d : Leaf) (hd : checkLeaf cuts d = true) : Good A cuts := by
  intro h
  have hκ : (0:ℤ) < A.k := by exact_mod_cast A.hk
  cases d with
  | static t =>
    simp only [checkLeaf, Bool.and_eq_true] at hd
    obtain ⟨hsm, hd⟩ := hd
    refine walk_sound (u := cnt A.E A.F A.G A.E) (κ := A.k) hκ 0 isStatic (fun s l hs hl => ?_) _ _ _ t hd
      (encRows_ok _ hsm (prof_holds A.hE h))
    have : s = 4 := by simpa [isStatic] using hs
    subst this
    exact closeS A.hprop A.hτ (hT' A) A.hE A.hF A.hG (A.quad A.hE) l hl
  | plan P valid roots =>
    simp only [checkLeaf, Bool.and_eq_true, decide_eq_true_eq] at hd
    obtain ⟨⟨⟨⟨hrn, hdp⟩, hv⟩, hsm⟩, hroots⟩ := hd
    obtain ⟨K, hK, hs, hcap⟩ := reply_exists h P hdp hrn valid hv
    have q := A.quad hK
    obtain ⟨br, hbr, hbrh⟩ := branch_exists (u := cnt A.E A.F A.G K) (κ := A.k)
      ((List.range 3).filter (sealedB P.sl)) (fun c hc => by
        have := (List.mem_filter.1 hc).2
        exact (sealed_rows hK (sealed_lt this) (hs c this)).2)
    obtain ⟨hsb, t, ht⟩ := roots_sound _ _ hroots br hbr
    refine walk_sound (u := cnt A.E A.F A.G K) (κ := A.k) hκ P.sl (stratOK P.sl) (fun s l hok hl => ?_) _ _ _ t ht ?_
    · match s with
      | 0 => exact closeQ A.hprop A.hτ (hT' A) A.hE A.hF A.hG hK q hs l hl
      | 1 => exact closeT A.hprop A.hτ (hT' A) A.hE A.hF A.hG hK q hs (by decide) hok l hl
      | 2 => exact closeT A.hprop A.hτ (hT' A) A.hE A.hF A.hG hK q hs (by decide) hok l hl
      | 3 => exact closeT A.hprop A.hτ (hT' A) A.hE A.hF A.hG hK q hs (by decide) hok l hl
      | n + 4 => exact closeS A.hprop A.hτ (hT' A) A.hE A.hF A.hG q l hl
    · refine rows_append (encRows_ok _ hsm (fun r hr => ?_)) (encRows_ok _ hsb hbrh)
      rcases List.mem_append.1 hr with hr | hr
      · exact prof_holds hK h r hr
      · exact base_holds hK P hs hcap r hr

end

end Cert8575
