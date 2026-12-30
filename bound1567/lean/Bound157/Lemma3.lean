import Bound157.Anchors

/-!
Built on F. Moreno Ruiz's proof of 157k/187 ("A bound of 157/187 for property (7,2)",
https://github.com/f3rnandomoreno/erdos-644-transversal-bounds): its Lemmas 1-4 (formalised here with the
budget variable), and, as moves of the computer search, its first request (G) and 12 of its covering patterns.
No later lemma of that proof is assumed.

# Section 2, Lemma 3: a good triple with all doubles `≤ (4t-2k)/3` has two doubles `> t - k/2` (units of k/187)
-/

namespace Bound157

set_option maxHeartbeats 1000000

variable {α : Type*} [DecidableEq α] {C : Ctx α} {A B E W : Finset α}

/-- avoiding `S' ⊆ R` removes `|S'|` points from `R` -/
theorem card_avoid {R S W : Finset α} (hS : S ⊆ R) (h : ∀ x ∈ W, x ∉ S) :
    (R ∩ W).card + S.card ≤ R.card := by
  have h1 : R ∩ W ⊆ R \ S := fun x hx => by
    rw [Finset.mem_inter] at hx
    exact Finset.mem_sdiff.2 ⟨hx.1, h x hx.2⟩
  have h2 := Finset.card_le_card h1
  have h3 := Finset.card_sdiff_add_card_eq_card hS
  omega

theorem card_four {P Q R S W : Finset α} (h : ∀ x ∈ W,
    (x ∈ P → x ∉ Q ∧ x ∉ R ∧ x ∉ S) ∧ (x ∈ Q → x ∉ R ∧ x ∉ S) ∧ (x ∈ R → x ∉ S)) :
    (P ∩ W).card + (Q ∩ W).card + (R ∩ W).card + (S ∩ W).card ≤ W.card := by
  have d : ∀ U V : Finset α, (∀ x ∈ W, x ∈ U → x ∉ V) → Disjoint (U ∩ W) (V ∩ W) := by
    intro U V huv
    rw [Finset.disjoint_left]
    intro x h1 h2
    rw [Finset.mem_inter] at h1 h2
    exact huv x h1.2 h1.1 h2.1
  have d1 := d P Q (fun x hx a => ((h x hx).1 a).1)
  have d2 := d P R (fun x hx a => ((h x hx).1 a).2.1)
  have d3 := d P S (fun x hx a => ((h x hx).1 a).2.2)
  have d4 := d Q R (fun x hx a => ((h x hx).2.1 a).1)
  have d5 := d Q S (fun x hx a => ((h x hx).2.1 a).2)
  have d6 := d R S (fun x hx a => (h x hx).2.2 a)
  have e : (P ∩ W) ∪ (Q ∩ W) ∪ (R ∩ W) ∪ (S ∩ W) ⊆ W := by
    intro x hx
    simp only [Finset.mem_union, Finset.mem_inter] at hx
    tauto
  have h1 := Finset.card_le_card e
  rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
    Finset.card_union_of_disjoint d1] at h1
  · exact h1
  · exact Finset.disjoint_union_left.2 ⟨d2, d4⟩
  · exact Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2 ⟨d3, d5⟩, d6⟩

/-- Lemma 2, second assertion, as an inequality -/
theorem two_arms_lt (h : Good C A B E)
    (hp : 187 * (A ∩ B).card ≤ (187 * (2 * C.t - C.k))) (hq : 187 * (A ∩ E).card ≤ (187 * (2 * C.t - C.k)))
    (hr : 187 * (B ∩ E).card ≤ (187 * (2 * C.t - C.k))) :
    187 * ((A ∩ B).card + (A ∩ E).card + (B ∩ E).card) <
      (374 * (A ∩ B).card - (187 * (2 * C.t - C.k))) + (374 * (A ∩ E).card - (187 * (2 * C.t - C.k))) +
        (374 * (B ∩ E).card - (187 * (2 * C.t - C.k))) + (187 * C.t) := by
  by_contra hc
  exact two_arms h hp hq hr (by omega)

/-! ## the two special assignments of Lemma 3 -/

section assignments

variable (h : Good C A B E) (hW : W ∈ C.H)
  (h1 : ∀ x ∈ W, x ∈ A → x ∈ B → False) (h2 : ∀ x ∈ W, x ∈ B → x ∈ E → False)
  {hh p q r a b d : ℕ}
  (eh : (A ∩ E ∩ W).card = hh) (ep : (A ∩ E).card = p) (eq' : (A ∩ B).card = q)
  (er : (B ∩ E).card = r) (ea : ((B \ (A ∪ E)) ∩ W).card = a)
  (eb : ((E \ (A ∪ B)) ∩ W).card = b) (ed : ((A \ (B ∪ E)) ∩ W).card = d)

include h hW h1 h2 eh ep eq' er ea eb ed

/-- the first assignment: `ℓ` points of `A'` go to the first two blocks -/
theorem rowL {l : ℕ} (hl : p + a = C.M + l) (hpM : p ≤ C.M)
    (t1 : hh + q + b + l ≤ C.M) (t2 : hh + r + d + l ≤ C.M)
    (t3 : p + q + r + hh + b + d + 2 * l ≤ 2 * C.M)
    (tt : C.k + 2 * p + hh + b + d + l ≤ 3 * C.M) : False := by
  obtain ⟨cY, cA0⟩ := card_part (W := W) h
  obtain ⟨c0, hc0⟩ : ∃ n, n = ((B \ (A ∪ E)) \ W).card := ⟨_, rfl⟩
  rw [eh, ep] at cY
  rw [← hc0, ea, eq', er] at cA0
  obtain ⟨y1, y2, hy, hy1, hy2⟩ : ∃ y1 y2 : ℕ, hh + y1 + y2 = p ∧ hh + q + b + l + y1 ≤ C.M ∧
      hh + r + d + l + y2 ≤ C.M := by
    refine ⟨min (p - hh) (C.M - (hh + q + b + l)), p - hh - min (p - hh) (C.M - (hh + q + b + l)),
      ?_, ?_, ?_⟩ <;> omega
  obtain ⟨c1, c2, hc, hc1, hc2⟩ : ∃ c1 c2 : ℕ, c1 + c2 = c0 ∧ hh + q + b + l + y1 + c1 ≤ C.M ∧
      hh + r + d + l + y2 + c2 ≤ C.M := by
    have key : c0 ≤ (C.M - (hh + q + b + l + y1)) + (C.M - (hh + r + d + l + y2)) := by omega
    refine ⟨min c0 (C.M - (hh + q + b + l + y1)), c0 - min c0 (C.M - (hh + q + b + l + y1)),
      ?_, ?_, ?_⟩ <;> omega
  refine four h hW h1 h2 [({0, 1, 2}, hh)] [({0, 2}, y1), ({1, 2}, y2)] [({0}, q)] [({1}, r)]
    [({0, 1}, l), ({2}, a - l)] [({0}, c1), ({1}, c2)] [({0}, b)] [({1}, d)] ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ (by unfold meets; simp) (by unfold meets; simp) (by unfold meets; simp)
    (by unfold meets; simp) (by unfold meets; simp) (by unfold meets; simp)
    (by unfold meets; simp) (fun j => ?_)
  iterate 8 (simp only [tot_cons, tot_nil]; omega)
  fin_cases j <;> simp [ld] <;> omega

/-- the second assignment -/
theorem rowS (t1 : hh + q + b ≤ C.M) (t2 : p + r + d ≤ C.M) (t3 : p + r + d + p + a ≤ 2 * C.M)
    (tt : C.k + 2 * p + hh + b + d ≤ 3 * C.M) : False := by
  obtain ⟨cY, cA0⟩ := card_part (W := W) h
  obtain ⟨c0, hc0⟩ : ∃ n, n = ((B \ (A ∪ E)) \ W).card := ⟨_, rfl⟩
  rw [eh, ep] at cY
  rw [← hc0, ea, eq', er] at cA0
  obtain ⟨y, hy⟩ : ∃ y, hh + y = p := ⟨p - hh, by omega⟩
  have hpM : p ≤ C.M := by omega
  obtain ⟨a1, a2, ha, ha1, ha2⟩ : ∃ a1 a2 : ℕ, a1 + a2 = a ∧ p + r + d + a1 ≤ C.M ∧
      p + a2 ≤ C.M := by
    refine ⟨min a (C.M - (p + r + d)), a - min a (C.M - (p + r + d)), ?_, ?_, ?_⟩ <;> omega
  obtain ⟨c1, c2, c3, hc, hc1, hc2, hc3⟩ : ∃ c1 c2 c3 : ℕ, c1 + c2 + c3 = c0 ∧
      hh + q + b + c1 ≤ C.M ∧ p + r + d + a1 + c2 ≤ C.M ∧ p + a2 + c3 ≤ C.M := by
    have key : c0 ≤ (C.M - (hh + q + b)) + (C.M - (p + r + d + a1)) + (C.M - (p + a2)) := by
      omega
    obtain ⟨c1, hc1⟩ : ∃ c, c = min c0 (C.M - (hh + q + b)) := ⟨_, rfl⟩
    obtain ⟨c2, hc2⟩ : ∃ c, c = min (c0 - c1) (C.M - (p + r + d + a1)) := ⟨_, rfl⟩
    refine ⟨c1, c2, c0 - c1 - c2, ?_, ?_, ?_, ?_⟩ <;> omega
  refine four h hW h1 h2 [({0, 1, 2}, hh)] [({1, 2}, y)] [({0}, q)] [({1}, r)]
    [({1}, a1), ({2}, a2)] [({0}, c1), ({1}, c2), ({2}, c3)] [({0}, b)] [({1}, d)] ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ (by unfold meets; simp) (by unfold meets; simp) (by unfold meets; simp)
    (by unfold meets; simp) (by unfold meets; simp) (by unfold meets; simp)
    (by unfold meets; simp) (fun j => ?_)
  iterate 8 (simp only [tot_cons, tot_nil]; omega)
  fin_cases j <;> simp [ld] <;> omega

end assignments

/-- **Lemma 3**, sorted form: `p = |A∩E| ≥ q = |A∩B| ≥ r = |B∩E|`. -/
theorem lemma3_sorted (h : Good C A B E) (hpq : (A ∩ B).card ≤ (A ∩ E).card)
    (hqr : (B ∩ E).card ≤ (A ∩ B).card) (hp : 561 * (A ∩ E).card ≤ (187 * (4 * C.t - 2 * C.k))) :
    (187 * (2 * C.t - C.k)) < 374 * (A ∩ B).card := by
  by_contra hq
  rw [not_lt] at hq
  have hM1 := C.hM1
  have hlo := C.hlo
  have hhi := C.hhi
  have hM2 := C.hM2
  have hk := C.hk
  have hA := two_arms_lt h (by omega) (by omega) (by omega)
  have hK := two_M_le h
  obtain ⟨cA, cB, cE⟩ := h.cards
  obtain ⟨p, ep⟩ : ∃ n, (A ∩ E).card = n := ⟨_, rfl⟩
  obtain ⟨q, eq'⟩ : ∃ n, (A ∩ B).card = n := ⟨_, rfl⟩
  obtain ⟨r, er⟩ : ∃ n, (B ∩ E).card = n := ⟨_, rfl⟩
  rw [eq'] at hpq hqr cA cB hA hK hq
  rw [ep] at hpq hp cA cE hA hK
  rw [er] at hqr cB cE hA hK
  have hsig : 187 * (p + q + r) < (187 * C.t) ∨ 187 * (p + q + r) < 374 * p + (187 * (C.k - C.t)) := by
    omega
  clear hA
  by_cases hpf : 187 * p ≤ (187 * (C.k - C.t))
  · -- query all the doubles
    obtain ⟨W, hW, hav⟩ := C.hav ((A ∩ B) ∪ (A ∩ E) ∪ (B ∩ E)) (by
      have u1 := Finset.card_union_le ((A ∩ B) ∪ (A ∩ E)) (B ∩ E)
      have u2 := Finset.card_union_le (A ∩ B) (A ∩ E)
      omega)
    have h1 : ∀ x ∈ W, x ∈ A → x ∈ B → False := fun x hx a b =>
      hav x hx (by simp [a, b])
    have h2 : ∀ x ∈ W, x ∈ B → x ∈ E → False := fun x hx a b =>
      hav x hx (by simp [a, b])
    have h3 : ∀ x ∈ W, x ∈ A → x ∈ E → False := fun x hx a b =>
      hav x hx (by simp [a, b])
    obtain ⟨a, ea⟩ : ∃ n, ((B \ (A ∪ E)) ∩ W).card = n := ⟨_, rfl⟩
    obtain ⟨b, eb⟩ : ∃ n, ((E \ (A ∪ B)) ∩ W).card = n := ⟨_, rfl⟩
    obtain ⟨d, ed⟩ : ∃ n, ((A \ (B ∪ E)) ∩ W).card = n := ⟨_, rfl⟩
    have sum := card_four (P := A ∩ E) (Q := B \ (A ∪ E)) (R := E \ (A ∪ B))
      (S := A \ (B ∪ E)) (W := W) (fun x hx => by
        simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union]; tauto)
    rw [ea, eb, ed, C.hu W hW] at sum
    have la : a ≤ (B \ (A ∪ E)).card := ea ▸ Finset.card_le_card Finset.inter_subset_left
    have lb : b ≤ (E \ (A ∪ B)).card := eb ▸ Finset.card_le_card Finset.inter_subset_left
    have ld' : d ≤ (A \ (B ∪ E)).card := ed ▸ Finset.card_le_card Finset.inter_subset_left
    exact rule3 h hW h1 h2 h3 ep eq' er ea eb ed (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (fun _ => by omega) (fun _ => by omega) (fun _ => by omega)
  · -- query `X₁`, `Z₁`, then as much as possible of `Y₁`, then of `B₀`
    rw [not_le] at hpf
    obtain ⟨n1, hn1⟩ : ∃ n, n = min p (C.M - q - r) := ⟨_, rfl⟩
    obtain ⟨n2, hn2⟩ : ∃ n, n = min (E \ (A ∪ B)).card (C.M - q - r - n1) := ⟨_, rfl⟩
    have hqrM : q + r ≤ C.M := by omega
    obtain ⟨Y', hY', cY'⟩ := Finset.exists_subset_card_eq (s := A ∩ E) (n := n1) (by omega)
    obtain ⟨B', hB', cB'⟩ := Finset.exists_subset_card_eq (s := E \ (A ∪ B)) (n := n2) (by omega)
    obtain ⟨W, hW, hav⟩ := C.hav ((A ∩ B) ∪ (B ∩ E) ∪ Y' ∪ B') (by
      have u1 := Finset.card_union_le ((A ∩ B) ∪ (B ∩ E) ∪ Y') B'
      have u2 := Finset.card_union_le ((A ∩ B) ∪ (B ∩ E)) Y'
      have u3 := Finset.card_union_le (A ∩ B) (B ∩ E)
      omega)
    have h1 : ∀ x ∈ W, x ∈ A → x ∈ B → False := fun x hx a b =>
      hav x hx (by simp [a, b])
    have h2 : ∀ x ∈ W, x ∈ B → x ∈ E → False := fun x hx a b =>
      hav x hx (by simp [a, b])
    have hY := card_avoid (W := W) hY' (fun x hx h => hav x hx (by simp [h]))
    have hB := card_avoid (W := W) hB' (fun x hx h => hav x hx (by simp [h]))
    obtain ⟨hh, eh⟩ : ∃ n, (A ∩ E ∩ W).card = n := ⟨_, rfl⟩
    obtain ⟨a, ea⟩ : ∃ n, ((B \ (A ∪ E)) ∩ W).card = n := ⟨_, rfl⟩
    obtain ⟨b, eb⟩ : ∃ n, ((E \ (A ∪ B)) ∩ W).card = n := ⟨_, rfl⟩
    obtain ⟨d, ed⟩ : ∃ n, ((A \ (B ∪ E)) ∩ W).card = n := ⟨_, rfl⟩
    rw [eh, cY', ep] at hY
    rw [eb, cB'] at hB
    have sum := card_four (P := A ∩ E) (Q := B \ (A ∪ E)) (R := E \ (A ∪ B))
      (S := A \ (B ∪ E)) (W := W) (fun x hx => by
        simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union]; tauto)
    rw [eh, ea, eb, ed, C.hu W hW] at sum
    have la : a ≤ (B \ (A ∪ E)).card := ea ▸ Finset.card_le_card Finset.inter_subset_left
    have lb : b ≤ (E \ (A ∪ B)).card := eb ▸ Finset.card_le_card Finset.inter_subset_left
    have ld' : d ≤ (A \ (B ∪ E)).card := ed ▸ Finset.card_le_card Finset.inter_subset_left
    obtain ⟨pb, hpb⟩ : ∃ n, (E \ (A ∪ B)).card = n := ⟨_, rfl⟩
    obtain ⟨pa, hpa⟩ : ∃ n, (B \ (A ∪ E)).card = n := ⟨_, rfl⟩
    obtain ⟨pc, hpc⟩ : ∃ n, (A \ (B ∪ E)).card = n := ⟨_, rfl⟩
    rw [hpb] at hn2 hB lb cE
    rw [hpa] at la cB
    rw [hpc] at ld' cA
    have facts : hh + q + b ≤ C.M ∧ hh + r + d ≤ C.M ∧ (hh = 0 ∨ hh + C.M ≤ p + q + r) := by
      have : (n1 = p ∧ p + q + r ≤ C.M) ∨ (n1 + q + r = C.M ∧ C.M ≤ p + q + r) := by omega
      rcases this with ⟨e1, l1⟩ | ⟨e1, l1⟩
      · have : n2 = pb ∨ (n2 + p + q + r = C.M) := by omega
        rcases this with e2 | e2 <;> omega
      · have : n2 = 0 := by omega
        omega
    obtain ⟨f1, f2, f3⟩ := facts
    clear hn1 hn2 hY hB cY' cB' hY' hB'
    have hpM : p ≤ C.M := by omega
    by_cases hpa' : p + a ≤ C.M
    · by_cases h0 : hh = 0
      · have h3 : ∀ x ∈ W, x ∈ A → x ∈ E → False := by
          intro x hx xa xe
          have : x ∈ A ∩ E ∩ W := by simp [xa, xe, hx]
          rw [h0, Finset.card_eq_zero] at eh
          simp [eh] at this
        exact rule3 h hW h1 h2 h3 ep eq' er ea eb ed hpM (by omega) (by omega) (by omega)
          (by omega) (by omega) (fun _ => by omega) (fun _ => by omega) (fun _ => by omega)
      · exact rowI h hW h1 h2 eh ep eq' er ea eb ed f1 f2 hpa' (by omega)
    · obtain ⟨l, hl⟩ : ∃ l, p + a = C.M + l := ⟨p + a - C.M, by omega⟩
      have cap1 : p + q + r + hh + b + d + 2 * l ≤ 2 * C.M := by omega
      have cap2 : C.k + 2 * p + hh + b + d + l ≤ 3 * C.M := by omega
      by_cases t1 : hh + q + b + l ≤ C.M
      · by_cases t2 : hh + r + d + l ≤ C.M
        · exact rowL h hW h1 h2 eh ep eq' er ea eb ed hl hpM t1 t2 cap1 cap2
        · -- the first load fails on the other side
          have hb : b + 2 * C.M < C.k + p + r := by omega
          have t5 : p + q + b ≤ C.M := by omega
          have t6 : p + q + b + p + a ≤ 2 * C.M := by omega
          refine rowS h.swap13 hW (fun x hx u v => h2 x hx v u) (fun x hx u v => h1 x hx v u)
            (hh := hh) (p := p) (q := r) (r := q) (a := a) (b := d) (d := b)
            (by rw [Finset.inter_comm E A]; exact eh) (by rw [Finset.inter_comm]; exact ep)
            (by rw [Finset.inter_comm]; exact er) (by rw [Finset.inter_comm]; exact eq')
            (by rw [Finset.union_comm]; exact ea) (by rw [Finset.union_comm]; exact ed)
            (by rw [Finset.union_comm]; exact eb) (by omega) t5 t6 (by omega)
      · have hd : d + 2 * C.M < C.k + p + q := by omega
        have t5 : p + r + d ≤ C.M := by omega
        have t6 : p + r + d + p + a ≤ 2 * C.M := by omega
        exact rowS h hW h1 h2 eh ep eq' er ea eb ed (by omega) t5 t6 (by omega)

/-- **Lemma 3.** If all doubles of a good triple are at most `(4t-2k)/3`, two of them exceed `t - k/2` (units of k/187). -/
theorem lemma3 (h : Good C A B E) (hab : 561 * (A ∩ B).card ≤ (187 * (4 * C.t - 2 * C.k)))
    (hae : 561 * (A ∩ E).card ≤ (187 * (4 * C.t - 2 * C.k))) (hbe : 561 * (B ∩ E).card ≤ (187 * (4 * C.t - 2 * C.k))) :
    ((187 * (2 * C.t - C.k)) < 374 * (A ∩ B).card ∧ (187 * (2 * C.t - C.k)) < 374 * (A ∩ E).card) ∨
    ((187 * (2 * C.t - C.k)) < 374 * (A ∩ B).card ∧ (187 * (2 * C.t - C.k)) < 374 * (B ∩ E).card) ∨
    ((187 * (2 * C.t - C.k)) < 374 * (A ∩ E).card ∧ (187 * (2 * C.t - C.k)) < 374 * (B ∩ E).card) := by
  have e1 : (B ∩ A).card = (A ∩ B).card := by rw [Finset.inter_comm]
  have e2 : (E ∩ A).card = (A ∩ E).card := by rw [Finset.inter_comm]
  have e3 : (E ∩ B).card = (B ∩ E).card := by rw [Finset.inter_comm]
  -- apply the sorted form to a relabelling `(P, Q, R)`: largest `P∩R`, second `P∩Q`
  have key : ∀ P Q R : Finset α, Good C P Q R → (P ∩ Q).card ≤ (P ∩ R).card →
      (Q ∩ R).card ≤ (P ∩ Q).card → 561 * (P ∩ R).card ≤ (187 * (4 * C.t - 2 * C.k)) →
      (187 * (2 * C.t - C.k)) < 374 * (P ∩ Q).card ∧ (187 * (2 * C.t - C.k)) < 374 * (P ∩ R).card := by
    intro P Q R g a b c
    have := lemma3_sorted g a b c
    exact ⟨this, by omega⟩
  rcases le_total (A ∩ B).card (A ∩ E).card with c1 | c1 <;>
    rcases le_total (A ∩ B).card (B ∩ E).card with c2 | c2 <;>
    rcases le_total (A ∩ E).card (B ∩ E).card with c3 | c3
  · -- AB ≤ AE ≤ BE : largest BE, second AE
    have := key E A B h.rot' (by omega) (by omega) (by omega)
    omega
  · -- AB ≤ BE ≤ AE : largest AE, second BE
    have := key E B A h.swap13 (by omega) (by omega) (by omega)
    omega
  · have := key A B E h (by omega) (by omega) (by omega)
    omega
  · -- BE ≤ AB ≤ AE
    have := key A B E h (by omega) (by omega) (by omega)
    omega
  · have := key B A E h.swap12 (by omega) (by omega) (by omega)
    omega
  · have := key B A E h.swap12 (by omega) (by omega) (by omega)
    omega
  · -- AE ≤ BE ≤ AB : largest AB, second BE
    have := key B E A h.rot (by omega) (by omega) (by omega)
    omega
  · -- BE ≤ AE ≤ AB : largest AB, second AE
    have := key A E B h.swap23 (by omega) (by omega) (by omega)
    omega

end Bound157
