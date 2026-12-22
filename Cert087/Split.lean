import Cert087.Lam

/-!
# From load bounds to requests

* `gordan`: a theorem of the alternative over `ℚ` (Fourier-Motzkin elimination).
* `fractional`: if every weight vector `l` of the label simplex admits a choice of labels of total
  weight at most `B`, then the masses can be split over the labels with every load at most `B`.
* `exists_quota`: a finite set can be split along integer quotas.
-/

namespace Cert087

/-- positive combinations of a set of vectors -/
inductive Pos {n : ℕ} (A : Set (Fin n → ℚ)) : (Fin n → ℚ) → Prop
  | of {a} : a ∈ A → Pos A a
  | add {a b} : Pos A a → Pos A b → Pos A (fun j => a j + b j)
  | smul {a} (c : ℚ) : 0 < c → Pos A a → Pos A (fun j => c * a j)

lemma dot_add_left {n : ℕ} (a b l : Fin n → ℚ) : dot (fun j => a j + b j) l = dot a l + dot b l := by
  unfold dot; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun _ _ => by ring)

lemma dot_smul_left {n : ℕ} (c : ℚ) (a l : Fin n → ℚ) : dot (fun j => c * a j) l = c * dot a l := by
  unfold dot; rw [mul_sumF]; exact Finset.sum_congr rfl (fun _ _ => by ring)

lemma dot_cons {n : ℕ} (a : Fin (n+1) → ℚ) (x : ℚ) (l : Fin n → ℚ) :
    dot a (Fin.cons (α := fun _ => ℚ) x l) = a 0 * x + dot (fun j => a j.succ) l := by
  unfold dot; rw [sumFin_succ]; simp

lemma exists_between_finsets (S U : Finset ℚ) (h : ∀ s ∈ S, ∀ u ∈ U, s < u) :
    ∃ x, (∀ s ∈ S, s < x) ∧ ∀ u ∈ U, x < u := by
  by_cases hS : S.Nonempty
  · obtain ⟨s, hs, hsm⟩ := exists_min_on S (fun x => -x) hS
    by_cases hU : U.Nonempty
    · obtain ⟨u, hu, hum⟩ := exists_min_on U id hU
      have := h s hs u hu
      refine ⟨(s + u) / 2, fun t ht => ?_, fun t ht => ?_⟩
      · have := hsm t ht; linarith
      · have := hum t ht; simp only [id] at this; linarith
    · exact ⟨s + 1, fun t ht => by have := hsm t ht; linarith, fun t ht => absurd ⟨t, ht⟩ hU⟩
  · by_cases hU : U.Nonempty
    · obtain ⟨u, hu, hum⟩ := exists_min_on U id hU
      exact ⟨u - 1, fun t ht => absurd ⟨t, ht⟩ hS, fun t ht => by
        have := hum t ht; simp only [id] at this; linarith⟩
    · exact ⟨0, fun t ht => absurd ⟨t, ht⟩ hS, fun t ht => absurd ⟨t, ht⟩ hU⟩

/-- **Gordan's alternative** over `ℚ`. -/
theorem gordan : ∀ (n : ℕ) (A : Finset (Fin n → ℚ)),
    (∃ l : Fin n → ℚ, ∀ a ∈ A, 0 < dot a l) ∨ Pos (↑A : Set (Fin n → ℚ)) (fun _ => 0) := by
  classical
  intro n
  induction n with
  | zero =>
    intro A
    by_cases h : A.Nonempty
    · obtain ⟨a, ha⟩ := h
      right
      have : a = fun _ => 0 := funext fun i => i.elim0
      rw [← this]; exact Pos.of ha
    · exact Or.inl ⟨fun _ => 0, fun a ha => absurd ⟨a, ha⟩ h⟩
  | succ n ih =>
    intro A
    set tl : (Fin (n+1) → ℚ) → (Fin n → ℚ) := fun a j => a j.succ with htl
    set P := A.filter (fun a => 0 < a 0) with hP
    set N := A.filter (fun a => a 0 < 0) with hN
    set Z := A.filter (fun a => a 0 = 0) with hZ
    set mix : (Fin (n+1) → ℚ) × (Fin (n+1) → ℚ) → (Fin n → ℚ) :=
      fun p j => (-p.2 0) * p.1 j.succ + p.1 0 * p.2 j.succ with hmix
    set A' : Finset (Fin n → ℚ) := Z.image tl ∪ (P ×ˢ N).image mix with hA'
    rcases ih A' with ⟨l, hl⟩ | h
    · left
      obtain ⟨x, hx1, hx2⟩ := exists_between_finsets
        (P.image (fun a => -dot (tl a) l / a 0)) (N.image (fun a => -dot (tl a) l / a 0)) (by
          intro s hs u hu
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hs
          obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hu
          have a0 := (Finset.mem_filter.1 ha).2
          have b0 := (Finset.mem_filter.1 hb).2
          have := hl (mix (a, b)) (Finset.mem_union_right _
            (Finset.mem_image_of_mem _ (Finset.mem_product.2 ⟨ha, hb⟩)))
          have e : dot (mix (a, b)) l = (-b 0) * dot (tl a) l + a 0 * dot (tl b) l := by
            rw [← dot_smul_left, ← dot_smul_left, ← dot_add_left]
          rw [e] at this
          have b0' : 0 < -b 0 := by linarith
          have e2 : -dot (tl b) l / b 0 = dot (tl b) l / (-b 0) := by
            rw [div_neg, neg_div]
          rw [e2, div_lt_div_iff₀ a0 b0']
          linarith)
      refine ⟨Fin.cons (α := fun _ => ℚ) x l, fun a ha => ?_⟩
      rw [dot_cons]
      rcases lt_trichotomy (a 0) 0 with h0 | h0 | h0
      · have := hx2 _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨ha, h0⟩))
        rw [lt_div_iff_of_neg h0] at this
        simp only [htl] at this; linarith
      · have := hl (tl a) (Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨ha, h0⟩)))
        rw [h0]; simp only [htl] at this; linarith
      · have := hx1 _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨ha, h0⟩))
        rw [div_lt_iff₀ h0] at this
        simp only [htl] at this; linarith
    · right
      have key : ∀ v, Pos (↑A' : Set (Fin n → ℚ)) v →
          Pos (↑A : Set (Fin (n+1) → ℚ)) (Fin.cons (α := fun _ => ℚ) 0 v) := by
        intro v hv
        induction hv with
        | of ha =>
          rcases Finset.mem_union.1 (Finset.mem_coe.1 ha) with ha | ha
          · obtain ⟨a, haZ, rfl⟩ := Finset.mem_image.1 ha
            obtain ⟨haA, h0⟩ := Finset.mem_filter.1 haZ
            have : (Fin.cons (α := fun _ => ℚ) 0 (tl a)) = a := by
              funext j; refine Fin.cases ?_ (fun j => ?_) j
              · simp [h0]
              · simp [htl]
            rw [this]; exact Pos.of haA
          · obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.1 ha
            obtain ⟨ha, hb⟩ := Finset.mem_product.1 hab
            obtain ⟨haA, a0⟩ := Finset.mem_filter.1 ha
            obtain ⟨hbA, b0⟩ := Finset.mem_filter.1 hb
            have pa : Pos (↑A : Set (Fin (n+1) → ℚ)) a := Pos.of haA
            have pb : Pos (↑A : Set (Fin (n+1) → ℚ)) b := Pos.of hbA
            have b0' : 0 < -b 0 := by have : b 0 < 0 := b0; linarith
            have p := Pos.add (Pos.smul (-b 0) b0' pa) (Pos.smul (a 0) a0 pb)
            convert p using 1
            funext j; refine Fin.cases ?_ (fun j => ?_) j
            · simp; ring
            · simp [hmix]
        | add _ _ h1 h2 =>
          convert Pos.add h1 h2 using 1
          funext j; refine Fin.cases ?_ (fun j => ?_) j <;> simp
        | smul c hc _ h1 =>
          convert Pos.smul c hc h1 using 1
          funext j; refine Fin.cases ?_ (fun j => ?_) j <;> simp
      have := key _ h
      convert this using 1
      funext j; refine Fin.cases ?_ (fun j => ?_) j <;> simp

lemma sum_ite_bit {r : ℕ} (l : Fin r → ℚ) (L : ℕ) :
    lsum l L = ∑ j : Fin r, (if L.testBit j then (1:ℚ) else 0) * l j := by
  unfold lsum; exact Finset.sum_congr rfl (fun j _ => by split_ifs <;> simp)

/-- load of request `j` -/
def loadOf {ι : Type*} [Fintype ι] (w : ι → Fin 16 → ℚ) (j : ℕ) : ℚ :=
  ∑ i, ∑ L : Fin 16, if (L : ℕ).testBit j then w i L else 0

/-- the vectors reached by choice functions form a finite set -/
lemma choice_finset {ι : Type*} [DecidableEq ι] {r : ℕ} (F : ι → Finset (Fin 16))
    (t : ι → Fin 16 → Fin r → ℚ) (s : Finset ι) :
    ∃ V : Finset (Fin r → ℚ), ∀ v, v ∈ V ↔
      ∃ ch : ι → Fin 16, (∀ i ∈ s, ch i ∈ F i) ∧ v = fun j => ∑ i ∈ s, t i (ch i) j := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨{fun _ => 0}, fun v => ?_⟩
    simp only [Finset.mem_singleton, Finset.sum_empty]
    exact ⟨fun h => ⟨fun _ => 0, by simp, h⟩, fun ⟨_, _, h⟩ => h⟩
  | insert a s ha ih =>
    obtain ⟨V, hV⟩ := ih
    refine ⟨(V ×ˢ F a).image (fun p j => t a p.2 j + p.1 j), fun v => ⟨fun h => ?_, ?_⟩⟩
    · obtain ⟨⟨u, L⟩, hp, rfl⟩ := Finset.mem_image.1 h
      obtain ⟨hu, hL⟩ := Finset.mem_product.1 hp
      obtain ⟨ch, h1, h2⟩ := (hV u).1 hu
      have ne : ∀ i ∈ s, i ≠ a := fun i hi e => ha (e ▸ hi)
      refine ⟨fun i => if i = a then L else ch i, fun i hi => ?_, ?_⟩
      · by_cases e : i = a
        · subst e; simpa using hL
        · simpa [e] using h1 i ((Finset.mem_insert.1 hi).resolve_left e)
      · funext j
        rw [Finset.sum_insert ha]
        simp only [h2, ite_true]
        congr 1
        exact Finset.sum_congr rfl (fun i hi => by simp [ne i hi])
    · rintro ⟨ch, h1, rfl⟩
      refine Finset.mem_image.2 ⟨(fun j => ∑ i ∈ s, t i (ch i) j, ch a), Finset.mem_product.2
        ⟨(hV _).2 ⟨ch, fun i hi => h1 i (Finset.mem_insert_of_mem hi), rfl⟩,
          h1 a (Finset.mem_insert_self _ _)⟩, ?_⟩
      funext j
      rw [Finset.sum_insert ha]

/-- the fractional splitting lemma -/
theorem fractional {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ} (hr : 0 < r) (m : ι → ℚ) (hm : ∀ i, 0 ≤ m i)
    (F : ι → Finset (Fin 16)) (B : ℚ)
    (h : ∀ l : Fin r → ℚ, (∀ j, 0 ≤ l j) → ∑ j, l j = 1 →
      ∃ ch : ι → Fin 16, (∀ i, ch i ∈ F i) ∧ ∑ i, m i * lsum l (ch i) ≤ B) :
    ∃ w : ι → Fin 16 → ℚ, (∀ i L, 0 ≤ w i L) ∧ (∀ i L, L ∉ F i → w i L = 0) ∧
      (∀ i, ∑ L, w i L = m i) ∧ ∀ j : Fin r, loadOf w j ≤ B := by
  classical
  obtain ⟨V, hV⟩ := choice_finset (r := r) F
    (fun i L j => if (L : ℕ).testBit j then m i else 0) Finset.univ
  set vec : (ι → Fin 16) → (Fin r → ℚ) :=
    fun ch j => (∑ i, if ((ch i : Fin 16) : ℕ).testBit j then m i else 0) - B with hvec
  set Ch : Finset (Fin r → ℚ) := V.image (fun v j => v j - B) with hCh
  have memCh : ∀ v, v ∈ Ch ↔ ∃ ch : ι → Fin 16, (∀ i, ch i ∈ F i) ∧ v = vec ch := by
    intro v
    constructor
    · intro h
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 h
      obtain ⟨ch, h1, rfl⟩ := (hV u).1 hu
      exact ⟨ch, fun i => h1 i (Finset.mem_univ i), rfl⟩
    · rintro ⟨ch, h1, rfl⟩
      exact Finset.mem_image.2 ⟨_, (hV _).2 ⟨ch, fun i _ => h1 i, rfl⟩, rfl⟩
  set A : Finset (Fin r → ℚ) := Ch ∪ Finset.univ.image (fun j : Fin r => Pi.single j (1:ℚ)) with hA
  rcases gordan r A with ⟨l, hl⟩ | hpos
  · exfalso
    have lpos : ∀ j, 0 < l j := by
      intro j
      have := hl (Pi.single j 1) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
      unfold dot at this
      rw [Finset.sum_eq_single j (fun i _ hi => by rw [Pi.single_eq_of_ne hi]; ring) (by simp)] at this
      simpa using this
    set s := ∑ j, l j with hs
    have spos : 0 < s := Finset.sum_pos (fun j _ => lpos j) ⟨⟨0, hr⟩, Finset.mem_univ _⟩
    obtain ⟨ch, hch, hle⟩ := h (fun j => l j / s) (fun j => div_nonneg (lpos j).le spos.le) (by
      have : ∀ j, l j / s = l j * s⁻¹ := fun j => div_eq_mul_inv _ _
      simp only [this]; rw [← sumF_mul, ← hs, mul_inv_cancel₀ spos.ne'])
    have h1 := hl (vec ch) (Finset.mem_union_left _ ((memCh _).2 ⟨ch, hch, rfl⟩))
    have e1 : dot (vec ch) l = ∑ i, m i * lsum l (ch i) - B * s := by
      unfold dot
      simp only [hvec, sub_mul]
      rw [Finset.sum_sub_distrib, ← mul_sumF]
      congr 1
      simp only [sumF_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [lsum, mul_sumF]
      exact Finset.sum_congr rfl (fun j _ => by split_ifs <;> simp)
    have e2 : ∑ i, m i * lsum (fun j => l j / s) (ch i) = (∑ i, m i * lsum l (ch i)) / s := by
      rw [div_eq_mul_inv, sumF_mul]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [mul_assoc]; congr 1
      unfold lsum; rw [sumF_mul]
      exact Finset.sum_congr rfl (fun j _ => by split_ifs <;> simp [div_eq_mul_inv])
    rw [e2, div_le_iff₀ spos] at hle
    linarith
  · have key : ∀ v, Pos (↑A : Set (Fin r → ℚ)) v → ∃ (c : ℚ) (w : ι → Fin 16 → ℚ) (d : Fin r → ℚ),
        0 ≤ c ∧ (∀ j, 0 ≤ d j) ∧ (0 < c ∨ 0 < ∑ j, d j) ∧ (∀ i L, 0 ≤ w i L) ∧
        (∀ i L, L ∉ F i → w i L = 0) ∧ (∀ i, ∑ L, w i L = c * m i) ∧
        ∀ j : Fin r, v j = loadOf w j - c * B + d j := by
      intro v hv
      induction hv with
      | of ha =>
        rcases Finset.mem_union.1 (Finset.mem_coe.1 ha) with ha | ha
        · obtain ⟨ch, hch, rfl⟩ := (memCh _).1 ha
          refine ⟨1, fun i L => if L = ch i then m i else 0, fun _ => 0, by norm_num, fun _ => le_rfl,
            Or.inl (by norm_num), fun i L => ?_, fun i L hL => ?_, fun i => ?_, fun j => ?_⟩
          · show 0 ≤ if L = ch i then m i else 0
            split_ifs; exacts [hm i, le_rfl]
          · show (if L = ch i then m i else 0) = 0
            rw [ite_eq_right]; rintro rfl; exact hL (hch i)
          · rw [one_mul, Finset.sum_eq_single (ch i) (fun L _ hL => by simp [hL]) (by simp)]
            simp
          · simp only [hvec, loadOf, one_mul, add_zero]
            congr 1
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [Finset.sum_eq_single (ch i) (fun L _ hL => by simp [hL]) (by simp)]
            simp
        · obtain ⟨j₀, -, rfl⟩ := Finset.mem_image.1 ha
          have nn : ∀ j, 0 ≤ (Pi.single j₀ (1:ℚ) : Fin r → ℚ) j := by
            intro j; by_cases hj : j = j₀
            · subst hj; simp
            · simp [Pi.single_eq_of_ne hj]
          refine ⟨0, fun _ _ => 0, Pi.single j₀ 1, le_rfl, nn, Or.inr ?_, fun _ _ => le_rfl,
            fun _ _ _ => rfl, fun i => by simp, fun j => by simp [loadOf]⟩
          exact Finset.sum_pos' (fun j _ => nn j) ⟨j₀, Finset.mem_univ _, by simp⟩
      | add _ _ h1 h2 =>
        obtain ⟨c1, w1, d1, a1, a2, a3, a4, a5, a6, a7⟩ := h1
        obtain ⟨c2, w2, d2, b1, b2, b3, b4, b5, b6, b7⟩ := h2
        refine ⟨c1 + c2, fun i L => w1 i L + w2 i L, fun j => d1 j + d2 j, by linarith,
          fun j => add_nonneg (a2 j) (b2 j), ?_, fun i L => add_nonneg (a4 i L) (b4 i L),
          fun i L hL => by show w1 i L + w2 i L = 0; rw [a5 i L hL, b5 i L hL, add_zero], fun i => ?_, fun j => ?_⟩
        · rw [Finset.sum_add_distrib]
          have s1 : 0 ≤ ∑ j, d1 j := Finset.sum_nonneg (fun j _ => a2 j)
          have s2 : 0 ≤ ∑ j, d2 j := Finset.sum_nonneg (fun j _ => b2 j)
          rcases a3 with h | h
          · left; linarith
          · right; linarith
        · rw [Finset.sum_add_distrib, a6, b6]; ring
        · have : loadOf (fun i L => w1 i L + w2 i L) j = loadOf w1 j + loadOf w2 j := by
            unfold loadOf
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl (fun L _ => by split_ifs <;> simp)
          show _ + _ = _
          rw [this, a7, b7]; ring
      | smul c hc _ h1 =>
        obtain ⟨c1, w1, d1, a1, a2, a3, a4, a5, a6, a7⟩ := h1
        refine ⟨c * c1, fun i L => c * w1 i L, fun j => c * d1 j, mul_nonneg hc.le a1,
          fun j => mul_nonneg hc.le (a2 j), ?_, fun i L => mul_nonneg hc.le (a4 i L),
          fun i L hL => by show c * w1 i L = 0; rw [a5 i L hL, mul_zero], fun i => ?_, fun j => ?_⟩
        · rw [← mul_sumF]
          exact a3.imp (mul_pos hc) (mul_pos hc)
        · rw [← mul_sumF, a6]; ring
        · have : loadOf (fun i L => c * w1 i L) j = c * loadOf w1 j := by
            unfold loadOf
            rw [mul_sumF]
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [mul_sumF]
            exact Finset.sum_congr rfl (fun L _ => by split_ifs <;> simp)
          show c * _ = _
          rw [this, a7]; ring
    obtain ⟨c, w, d, h1, h2, h3, h4, h5, h6, h7⟩ := key _ hpos
    have load0 : ∀ j : ℕ, 0 ≤ loadOf w j := fun j =>
      Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun L _ => by split_ifs; exacts [h4 i L, le_rfl]))
    have cpos : 0 < c := by
      rcases h3 with h | h
      · exact h
      · rcases lt_or_eq_of_le h1 with h' | h'
        · exact h'
        · exfalso
          have : ∀ j, d j ≤ 0 := by
            intro j
            have a := h7 j
            rw [← h'] at a
            have := load0 j
            linarith
          have := Finset.sum_nonpos (fun j (_ : j ∈ Finset.univ) => this j)
          linarith
    refine ⟨fun i L => w i L / c, fun i L => div_nonneg (h4 i L) h1,
      fun i L hL => by show w i L / c = 0; rw [h5 i L hL, zero_div], fun i => ?_, fun j => ?_⟩
    · have : ∀ L, w i L / c = w i L * c⁻¹ := fun L => div_eq_mul_inv _ _
      simp only [this]
      rw [← sumF_mul, h6]; field_simp
    · have : loadOf (fun i L => w i L / c) j = loadOf w j / c := by
        unfold loadOf
        rw [div_eq_mul_inv, sumF_mul]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [sumF_mul]
        exact Finset.sum_congr rfl (fun L _ => by split_ifs <;> simp [div_eq_mul_inv])
      rw [this, div_le_iff₀ cpos]
      have a := h7 j
      have := h2 j
      linarith

/-- splitting a finite set along quotas -/
theorem exists_quota {α β : Type*} [DecidableEq α] [DecidableEq β] [Inhabited β] (q : β → ℕ) (s : Finset β) :
    ∀ C : Finset α, C.card ≤ ∑ b ∈ s, q b →
      ∃ g : α → β, (∀ p ∈ C, g p ∈ s) ∧ ∀ b, (C.filter (fun p => g p = b)).card ≤ q b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro C hC
    have : C = ∅ := Finset.card_eq_zero.1 (by simpa using hC)
    subst this
    exact ⟨fun _ => default, by simp, by simp⟩
  | insert a s ha ih =>
    intro C hC
    rw [Finset.sum_insert ha] at hC
    obtain ⟨D, hD, hDc⟩ := Finset.exists_subset_card_eq (min_le_right (q a) C.card)
    obtain ⟨g, g1, g2⟩ := ih (C \ D) (by
      rw [Finset.card_sdiff_of_subset hD]; omega)
    refine ⟨fun p => if p ∈ D then a else g p, fun p hp => ?_, fun b => ?_⟩
    · by_cases h : p ∈ D
      · simp [h]
      · simp only [h, ite_false]
        exact Finset.mem_insert_of_mem (g1 p (Finset.mem_sdiff.2 ⟨hp, h⟩))
    · by_cases hb : b = a
      · subst hb
        have : C.filter (fun p => (if p ∈ D then b else g p) = b) ⊆ D := by
          intro p hp
          obtain ⟨hpC, h⟩ := Finset.mem_filter.1 hp
          by_contra hD'
          simp only [hD', ite_false] at h
          exact ha (h ▸ g1 p (Finset.mem_sdiff.2 ⟨hpC, hD'⟩))
        exact (Finset.card_le_card this).trans (by omega)
      · refine (Finset.card_le_card ?_).trans (g2 b)
        intro p hp
        obtain ⟨hpC, h⟩ := Finset.mem_filter.1 hp
        by_cases hD' : p ∈ D
        · simp only [hD', ite_true] at h; exact absurd h.symm hb
        · simp only [hD', ite_false] at h
          exact Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨hpC, hD'⟩, h⟩

end Cert087
