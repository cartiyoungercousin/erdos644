import Cert087.Lam

/-!
# Soundness of the packed arithmetic

`ev u κ f` is the value of an affine function at integer counts `u`, with the constant `1` replaced
by the member size `κ`.  `Rep u κ V b x s`: the number `V` has 23 digits, all at most `b`, and
encodes an affine function of value `x`, with strictness digit `s`.
-/

namespace Cert087

/-! ## evaluation -/

def evl : List Int → (ℕ → ℤ) → ℤ
  | [], _ => 0
  | x :: a, u => x * u 0 + evl a (fun i => u (i + 1))

def ev (u : ℕ → ℤ) (κ : ℤ) (f : Aff) : ℤ := evl f.c u + f.k * κ

lemma evl_vadd : ∀ (a b : List Int) (u : ℕ → ℤ), evl (vadd a b) u = evl a u + evl b u
  | [], b, u => by simp [vadd, evl]
  | x :: a, [], u => by simp [vadd, evl]
  | x :: a, y :: b, u => by simp only [vadd, evl, evl_vadd a b]; ring

lemma evl_vsmul (n : ℤ) : ∀ (a : List Int) (u : ℕ → ℤ), evl (vsmul n a) u = n * evl a u
  | [], u => by simp [vsmul, evl]
  | x :: a, u => by simp only [vsmul, evl, evl_vsmul n a]; ring

lemma evl_vzero : ∀ (a : List Int) (u : ℕ → ℤ), vzero a = true → evl a u = 0
  | [], _, _ => rfl
  | x :: a, u, h => by
    simp only [vzero, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [evl, h.1, evl_vzero a _ h.2]; ring

variable (u : ℕ → ℤ) (κ : ℤ)

lemma ev_add (f g : Aff) : ev u κ (f.add g) = ev u κ f + ev u κ g := by
  simp only [ev, Aff.add, evl_vadd]; ring

lemma ev_smul (n : ℤ) (f : Aff) : ev u κ (Aff.smul n f) = n * ev u κ f := by
  simp only [ev, Aff.smul, evl_vsmul]; ring

lemma ev_sub (f g : Aff) : ev u κ (f.sub g) = ev u κ f - ev u κ g := by
  simp only [Aff.sub, ev_add, ev_smul]; ring

lemma ev_zero : ev u κ Aff.zero = 0 := by simp [ev, Aff.zero, evl]

lemma ev_cst (n : ℤ) : ev u κ (cst n) = n * κ := by simp [ev, cst, evl]

lemma ev_sum : ∀ l : List Aff, ev u κ (Aff.sum l) = (l.map (ev u κ)).sum
  | [] => by simp [Aff.sum, ev_zero]
  | f :: l => by
    have := ev_sum l
    simp only [Aff.sum, List.foldr_cons, ev_add, List.map_cons, List.sum_cons] at this ⊢
    rw [this]

/-- a row holds at `(u, κ)` -/
def Row.holds (r : Row) : Prop := if r.s then ev u κ r.f < 0 else ev u κ r.f ≤ 0

lemma holds_le (f : Aff) : (le f).holds u κ ↔ ev u κ f ≤ 0 := by simp [Row.holds, le]

/-! ## the list form of the dual check (used for the validity of requests) -/

lemma rowAt_holds {rows : List Row} (h : ∀ r ∈ rows, r.holds u κ) (i : ℕ) : (rowAt rows i).holds u κ := by
  unfold rowAt
  by_cases hi : i < rows.length
  · have : rows.getD i ⟨⟨[], 0⟩, false⟩ = rows[i] := by simp [List.getD, List.getElem?_eq_getElem hi]
    rw [this]; exact h _ (List.getElem_mem hi)
  · have : rows.getD i ⟨⟨[], 0⟩, false⟩ = ⟨⟨[], 0⟩, false⟩ := by
      simp [List.getD, List.getElem?_eq_none (not_lt.1 hi)]
    rw [this]; simp [Row.holds, ev, evl]

lemma combine_ev {rows : List Row} (h : ∀ r ∈ rows, r.holds u κ) :
    ∀ l : List (ℕ × ℕ), ev u κ (combine rows l).1 + ((combine rows l).2 : ℤ) ≤ 0
  | [] => by simp [combine, ev, evl]
  | (i, n) :: l => by
    have ih := combine_ev h l
    have hr := rowAt_holds u κ h i
    simp only [combine]
    set r := rowAt rows i
    set p := combine rows l
    have e : ev u κ ⟨vadd (vsmul n r.f.c) p.1.c, n * r.f.k + p.1.k⟩ = n * ev u κ r.f + ev u κ p.1 := by
      simp only [ev, evl_vadd, evl_vsmul]; ring
    rw [e]
    have n0 : (0:ℤ) ≤ n := Int.natCast_nonneg n
    unfold Row.holds at hr
    by_cases hs : r.s = true
    · simp only [hs, ite_true] at hr ⊢
      push_cast
      have : (n:ℤ) * ev u κ r.f ≤ n * (-1) := mul_le_mul_of_nonneg_left (by linarith) n0
      linarith
    · simp only [hs] at hr ⊢
      have : (n:ℤ) * ev u κ r.f ≤ n * 0 := mul_le_mul_of_nonneg_left (by simpa using hr) n0
      simp only [mul_zero] at this
      simp; linarith

lemma checkDual_sound (hκ : 0 < κ) {rows : List Row} (h : ∀ r ∈ rows, r.holds u κ) {y : ℕ} {tg : Aff}
    (hc : checkDual rows y tg = true) : ev u κ tg ≤ 0 := by
  simp only [checkDual, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨hm, hz⟩, hk⟩ := hc
  have h1 := combine_ev u κ h (decodeL y)
  have h2 := evl_vzero _ u hz
  rw [evl_vadd, evl_vsmul] at h2
  set p := combine rows (decodeL y)
  have p0 : (0:ℤ) ≤ (p.2 : ℤ) := Int.natCast_nonneg _
  have m0 : (0:ℤ) < (decodeM y : ℤ) := by exact_mod_cast hm
  have h3 := mul_le_mul_of_nonneg_right hk hκ.le
  have : (decodeM y : ℤ) * ev u κ tg ≤ 0 := by
    simp only [ev] at h1 ⊢
    nlinarith
  by_contra hcon
  have := mul_pos m0 (not_le.1 hcon)
  linarith

/-! ## digit lists -/

def pkL : List ℕ → ℕ
  | [] => 0
  | x :: a => x + B1 * pkL a

def evN : List ℕ → (ℕ → ℤ) → ℤ
  | [], _ => 0
  | x :: a, u => (x:ℤ) * u 0 + evN a (fun i => u (i + 1))

lemma B1_pos : 0 < B1 := by decide
lemma B10_eq : B10 = B1 ^ 10 := by decide +kernel
lemma B11_eq : B11 = B1 ^ 11 := by decide +kernel
lemma B22_eq : B22 = B11 * B11 := by decide +kernel
lemma BW_eq : BW = B11 * (B11 * B1) := by decide +kernel

-- the elaborator must not compute these powers
attribute [local irreducible] B1 B10 B11 B22 BW

lemma pkL_lt : ∀ a : List ℕ, (∀ x ∈ a, x < B1) → pkL a < B1 ^ a.length
  | [], _ => by simp [pkL]
  | x :: a, h => by
    have h1 := pkL_lt a (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have h2 := h x List.mem_cons_self
    simp only [pkL, List.length_cons, pow_succ]
    calc x + B1 * pkL a < B1 + B1 * pkL a := by omega
      _ = B1 * (pkL a + 1) := by ring
      _ ≤ B1 * B1 ^ a.length := Nat.mul_le_mul_left _ h1
      _ = B1 ^ a.length * B1 := by ring

lemma pkL_inj : ∀ a b : List ℕ, a.length = b.length → (∀ x ∈ a, x < B1) → (∀ x ∈ b, x < B1) →
    pkL a = pkL b → a = b
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, h, _, _, _ => by simp at h
  | _ :: _, [], h, _, _, _ => by simp at h
  | x :: a, y :: b, hl, ha, hb, h => by
    simp only [pkL] at h
    have hx := ha x List.mem_cons_self
    have hy := hb y List.mem_cons_self
    have e1 : x = y := by
      have := congrArg (· % B1) h
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] using this
    subst e1
    have e2 : pkL a = pkL b := Nat.eq_of_mul_eq_mul_left B1_pos (Nat.add_left_cancel h)
    rw [pkL_inj a b (by simpa using hl) (fun z hz => ha z (List.mem_cons_of_mem _ hz))
      (fun z hz => hb z (List.mem_cons_of_mem _ hz)) e2]

lemma zip_add : ∀ (a b : List ℕ) (u : ℕ → ℤ), a.length = b.length →
    pkL (List.zipWith (· + ·) a b) = pkL a + pkL b ∧
    evN (List.zipWith (· + ·) a b) u = evN a u + evN b u
  | [], [], _, _ => by simp [pkL, evN]
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | x :: a, y :: b, u, h => by
    obtain ⟨h1, h2⟩ := zip_add a b (fun i => u (i + 1)) (by simpa using h)
    simp only [List.zipWith_cons_cons, pkL, evN, h1, h2]
    constructor
    · ring
    · push_cast; ring

lemma zip_bd {b₁ b₂ : ℕ} : ∀ (a b : List ℕ), (∀ x ∈ a, x ≤ b₁) → (∀ x ∈ b, x ≤ b₂) →
    ∀ x ∈ List.zipWith (· + ·) a b, x ≤ b₁ + b₂
  | [], _, _, _ => by simp
  | _ :: _, [], _, _ => by simp
  | x :: a, y :: b, ha, hb => by
    intro z hz
    simp only [List.zipWith_cons_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact Nat.add_le_add (ha x List.mem_cons_self) (hb y List.mem_cons_self)
    · exact zip_bd a b (fun w hw => ha w (List.mem_cons_of_mem _ hw))
        (fun w hw => hb w (List.mem_cons_of_mem _ hw)) z hz

lemma map_mul (n : ℕ) : ∀ (a : List ℕ) (u : ℕ → ℤ),
    pkL (a.map (n * ·)) = n * pkL a ∧ evN (a.map (n * ·)) u = n * evN a u
  | [], _ => by simp [pkL, evN]
  | x :: a, u => by
    obtain ⟨h1, h2⟩ := map_mul n a (fun i => u (i + 1))
    simp only [List.map_cons, pkL, evN, h1, h2]
    constructor
    · ring
    · push_cast; ring

/-- the counts, with `κ` first -/
def cons (i : ℕ) : ℤ := if i = 0 then κ else u (i - 1)

def Rep (V b : ℕ) (x : ℤ) (s : ℕ) : Prop :=
  ∃ p n : List ℕ, p.length = 11 ∧ n.length = 11 ∧ (∀ a ∈ p, a ≤ b) ∧ (∀ a ∈ n, a ≤ b) ∧ s ≤ b ∧
    V = pkL p + B11 * (pkL n + B11 * s) ∧ x = evN p (cons u κ) - evN n (cons u κ)

variable {u κ}

lemma Rep.mono {V b b' : ℕ} {x : ℤ} {s : ℕ} (h : Rep u κ V b x s) (hb : b ≤ b') : Rep u κ V b' x s := by
  obtain ⟨p, n, h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨p, n, h1, h2, fun a ha => (h3 a ha).trans hb, fun a ha => (h4 a ha).trans hb, h5.trans hb, h6, h7⟩

lemma Rep.add {V V' b b' : ℕ} {x x' : ℤ} {s s' : ℕ} (h : Rep u κ V b x s) (h' : Rep u κ V' b' x' s') :
    Rep u κ (V + V') (b + b') (x + x') (s + s') := by
  obtain ⟨p, n, h1, h2, h3, h4, h5, h6, h7⟩ := h
  obtain ⟨p', n', h1', h2', h3', h4', h5', h6', h7'⟩ := h'
  obtain ⟨a1, a2⟩ := zip_add p p' (cons u κ) (h1.trans h1'.symm)
  obtain ⟨b1, b2⟩ := zip_add n n' (cons u κ) (h2.trans h2'.symm)
  refine ⟨_, _, by simp [h1, h1'], by simp [h2, h2'], zip_bd p p' h3 h3', zip_bd n n' h4 h4',
    Nat.add_le_add h5 h5', ?_, ?_⟩
  · rw [a1, b1, h6, h6']; ring
  · rw [a2, b2, h7, h7']; ring

lemma Rep.mul {V b : ℕ} {x : ℤ} {s : ℕ} (n : ℕ) (h : Rep u κ V b x s) :
    Rep u κ (n * V) (n * b) (n * x) (n * s) := by
  obtain ⟨p, q, h1, h2, h3, h4, h5, h6, h7⟩ := h
  obtain ⟨a1, a2⟩ := map_mul n p (cons u κ)
  obtain ⟨b1, b2⟩ := map_mul n q (cons u κ)
  have bd : ∀ l : List ℕ, (∀ a ∈ l, a ≤ b) → ∀ a ∈ l.map (n * ·), a ≤ n * b := by
    intro l hl a ha
    obtain ⟨a', ha', rfl⟩ := List.mem_map.1 ha
    exact Nat.mul_le_mul_left _ (hl a' ha')
  refine ⟨_, _, by simp [h1], by simp [h2], bd p h3, bd q h4, Nat.mul_le_mul_left _ h5, ?_, ?_⟩
  · rw [a1, b1, h6]; ring
  · rw [a2, b2, h7]; ring

lemma Rep.zero (b : ℕ) : Rep u κ 0 b 0 0 :=
  ⟨List.replicate 11 0, List.replicate 11 0, by simp, by simp, by simp, by simp, Nat.zero_le _,
    by simp [List.replicate, pkL], by simp⟩

lemma Rep.const {d b : ℕ} (h : d ≤ b) : Rep u κ d b (d * κ) 0 :=
  ⟨d :: List.replicate 10 0, List.replicate 11 0, by simp, by simp, by
    intro a ha
    rcases List.mem_cons.1 ha with rfl | ha
    · exact h
    · rw [List.eq_of_mem_replicate ha]; exact Nat.zero_le _, by simp, Nat.zero_le _,
    by simp [List.replicate, pkL], by simp [List.replicate, evN, cons]⟩

lemma Rep.strict {b : ℕ} (h : 1 ≤ b) : Rep u κ B22 b 0 1 :=
  ⟨List.replicate 11 0, List.replicate 11 0, by simp, by simp, by simp, by simp, h,
    by rw [B22_eq]; simp [List.replicate, pkL], by simp⟩

lemma Rep.lt {V b : ℕ} {x : ℤ} {s : ℕ} (h : Rep u κ V b x s) (hb : b < B1) : V < BW := by
  obtain ⟨p, n, h1, h2, h3, h4, h5, h6, -⟩ := h
  have a1 := pkL_lt p (fun x hx => (h3 x hx).trans_lt hb)
  have a2 := pkL_lt n (fun x hx => (h4 x hx).trans_lt hb)
  rw [h1, ← B11_eq] at a1
  rw [h2, ← B11_eq] at a2
  have a3 : s + 1 ≤ B1 := by omega
  have c1 : pkL n + B11 * s < B11 * B1 := by
    calc pkL n + B11 * s < B11 + B11 * s := by omega
      _ = B11 * (s + 1) := by ring
      _ ≤ B11 * B1 := Nat.mul_le_mul_left _ a3
  rw [h6, BW_eq]
  calc pkL p + B11 * (pkL n + B11 * s) < B11 + B11 * (pkL n + B11 * s) := by omega
    _ = B11 * (pkL n + B11 * s + 1) := by ring
    _ ≤ B11 * (B11 * B1) := Nat.mul_le_mul_left _ c1

/-- reading the digits back -/
lemma Rep.read {W b : ℕ} {x : ℤ} {s : ℕ} (h : Rep u κ W b x s) (hb : b < B1) (hc : coef0 W = true) :
    x = ((cP W : ℤ) - (cN W : ℤ)) * κ ∧ Nat.div W B22 = s := by
  obtain ⟨p, n, h1, h2, h3, h4, h5, h6, h7⟩ := h
  have hp := fun x hx => (h3 x hx).trans_lt hb
  have hn := fun x hx => (h4 x hx).trans_lt hb
  obtain ⟨p0, p', rfl⟩ := List.exists_cons_of_length_eq_add_one h1
  obtain ⟨n0, n', rfl⟩ := List.exists_cons_of_length_eq_add_one h2
  have a1 := pkL_lt _ hp
  have a2 := pkL_lt _ hn
  rw [h1, ← B11_eq] at a1
  rw [h2, ← B11_eq] at a2
  have hp0 : p0 < B1 := hp p0 List.mem_cons_self
  have hn0 : n0 < B1 := hn n0 List.mem_cons_self
  have hp' : ∀ x ∈ p', x < B1 := fun x hx => hp x (List.mem_cons_of_mem _ hx)
  have hn' : ∀ x ∈ n', x < B1 := fun x hx => hn x (List.mem_cons_of_mem _ hx)
  have lp : p'.length = 10 := by simpa using h1
  have ln : n'.length = 10 := by simpa using h2
  have b1 := pkL_lt p' hp'
  have b2 := pkL_lt n' hn'
  rw [lp, ← B10_eq] at b1
  rw [ln, ← B10_eq] at b2
  have B11p : 0 < B11 := by rw [B11_eq]; exact Nat.pow_pos B1_pos
  have eB : B11 = B1 * B10 := by rw [B11_eq, B10_eq]; ring
  have d1 : W / B11 = pkL (n0 :: n') + B11 * s := by
    rw [h6, Nat.add_mul_div_left _ _ B11p, Nat.div_eq_of_lt a1, Nat.zero_add]
  have e1 : W / B1 % B10 = pkL p' := by
    have : W = p0 + B1 * (pkL p' + B10 * (pkL (n0 :: n') + B11 * s)) := by
      rw [h6]; simp only [pkL]; rw [eB]; ring
    rw [this, Nat.add_mul_div_left _ _ B1_pos, Nat.div_eq_of_lt hp0, Nat.zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b1]
  have e2 : W / (B11 * B1) % B10 = pkL n' := by
    rw [← Nat.div_div_eq_div_mul, d1]
    have : pkL (n0 :: n') + B11 * s = n0 + B1 * (pkL n' + B10 * s) := by
      simp only [pkL]; rw [eB]; ring
    rw [this, Nat.add_mul_div_left _ _ B1_pos, Nat.div_eq_of_lt hn0, Nat.zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b2]
  have e3 : cP W = p0 := by
    show W % B1 = p0
    have : W = p0 + B1 * (pkL p' + B10 * (pkL (n0 :: n') + B11 * s)) := by
      rw [h6]; simp only [pkL]; rw [eB]; ring
    rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp0]
  have e4 : cN W = n0 := by
    show W / B11 % B1 = n0
    rw [d1]
    have : pkL (n0 :: n') + B11 * s = n0 + B1 * (pkL n' + B10 * s) := by
      simp only [pkL]; rw [eB]; ring
    rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hn0]
  have hc' : W / B1 % B10 = W / (B11 * B1) % B10 := Nat.eq_of_beq_eq_true hc
  rw [e1, e2] at hc'
  have := pkL_inj _ _ (lp.trans ln.symm) hp' hn' hc'
  subst this
  refine ⟨?_, ?_⟩
  · rw [h7, e3, e4]; simp only [evN, cons]; simp; ring
  · show W / B22 = s
    rw [B22_eq, ← Nat.div_div_eq_div_mul, d1, Nat.add_mul_div_left _ _ B11p, Nat.div_eq_of_lt a2, Nat.zero_add]

/-- equal numbers encode equal values -/
lemma Rep.inj {V b b' : ℕ} {x x' : ℤ} {s s' : ℕ} (h : Rep u κ V b x s) (h' : Rep u κ V b' x' s')
    (hb : b < B1) (hb' : b' < B1) : x = x' := by
  obtain ⟨p, n, h1, h2, h3, h4, h5, h6, h7⟩ := h
  obtain ⟨p', n', h1', h2', h3', h4', h5', h6', h7'⟩ := h'
  have hp := fun x hx => (h3 x hx).trans_lt hb
  have hn := fun x hx => (h4 x hx).trans_lt hb
  have hp' := fun x hx => (h3' x hx).trans_lt hb'
  have hn' := fun x hx => (h4' x hx).trans_lt hb'
  have a1 := pkL_lt _ hp
  have a2 := pkL_lt _ hn
  have a1' := pkL_lt _ hp'
  have a2' := pkL_lt _ hn'
  rw [h1, ← B11_eq] at a1; rw [h2, ← B11_eq] at a2
  rw [h1', ← B11_eq] at a1'; rw [h2', ← B11_eq] at a2'
  have B11p : 0 < B11 := by rw [B11_eq]; exact Nat.pow_pos B1_pos
  rw [h6] at h6'
  have e1 : pkL p = pkL p' := by
    have := congrArg (· % B11) h6'
    simp only [Nat.add_mul_mod_self_left] at this
    rwa [Nat.mod_eq_of_lt a1, Nat.mod_eq_of_lt a1'] at this
  rw [e1] at h6'
  have h8 := Nat.eq_of_mul_eq_mul_left B11p (Nat.add_left_cancel h6')
  have e2 : pkL n = pkL n' := by
    have := congrArg (· % B11) h8
    simp only [Nat.add_mul_mod_self_left] at this
    rwa [Nat.mod_eq_of_lt a2, Nat.mod_eq_of_lt a2'] at this
  rw [h7, h7', pkL_inj _ _ (h1.trans h1'.symm) hp hp' e1, pkL_inj _ _ (h2.trans h2'.symm) hn hn' e2]

/-! ## encoding affine functions -/

lemma packP_eq : ∀ l : List ℤ, packP l = pkL (l.map Int.toNat)
  | [] => rfl
  | x :: l => by
    show x.toNat + B1 * packP l = _
    rw [packP_eq l]; rfl

lemma packN_eq : ∀ l : List ℤ, packN l = pkL (l.map (fun x => (-x).toNat))
  | [] => rfl
  | x :: l => by
    show (-x).toNat + B1 * packN l = _
    rw [packN_eq l]; rfl

lemma evN_sub : ∀ (l : List ℤ) (u : ℕ → ℤ),
    evN (l.map Int.toNat) u - evN (l.map (fun x => (-x).toNat)) u = evl l u
  | [], _ => by simp [evN, evl]
  | x :: l, u => by
    have := evN_sub l (fun i => u (i + 1))
    simp only [List.map_cons, evN, evl]
    have hx : ((x.toNat : ℕ) : ℤ) - (((-x).toNat : ℕ) : ℤ) = x := by omega
    rw [← this]
    calc _ = (((x.toNat : ℕ) : ℤ) - (((-x).toNat : ℕ) : ℤ)) * u 0 + (evN (l.map Int.toNat) (fun i => u (i + 1)) -
          evN (l.map (fun x => (-x).toNat)) (fun i => u (i + 1))) := by ring
      _ = _ := by rw [hx]

lemma enc_rep {f : Aff} (h : f.small = true) : Rep u κ f.enc (2 ^ 40) (ev u κ f) 0 := by
  simp only [Aff.small, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨(f.k :: f.c).map Int.toNat, (f.k :: f.c).map (fun x => (-x).toNat), by simp [h2], by simp [h2],
    ?_, ?_, Nat.zero_le _, ?_, ?_⟩
  · intro a ha
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
    have := h1 x hx; norm_num; omega
  · intro a ha
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
    have := h1 x hx; norm_num; omega
  · show packP _ + B11 * packN _ = _
    rw [packP_eq, packN_eq]; ring
  · rw [evN_sub]
    simp only [evl, ev, cons]
    simp; ring

/-! ## rows -/

/-- `V` encodes a row that holds -/
def RowOK (u : ℕ → ℤ) (κ : ℤ) (V : ℕ) : Prop := ∃ x s, Rep u κ V (2 ^ 54) x s ∧ x + (s:ℤ) ≤ 0

lemma b54 : 2 ^ 54 < B1 := by decide +kernel

lemma RowOK.zero : RowOK u κ 0 := ⟨0, 0, Rep.zero _, by simp⟩

lemma row_ok {r : Row} (hs : r.f.small = true) (h : r.holds u κ) : RowOK u κ r.enc := by
  have e := enc_rep (u := u) (κ := κ) hs
  unfold Row.holds at h
  cases hr : r.s with
  | false =>
    simp only [hr] at h
    refine ⟨ev u κ r.f, 0, ?_, by simpa using h⟩
    have : r.enc = r.f.enc := by show r.f.enc + cond r.s B22 0 = _; rw [hr]; simp
    rw [this]; exact e.mono (by norm_num)
  | true =>
    simp only [hr, ite_true] at h
    refine ⟨ev u κ r.f + 0, 0 + 1, ?_, by push_cast; linarith⟩
    have : r.enc = r.f.enc + B22 := by show r.f.enc + cond r.s B22 0 = _; rw [hr]; rfl
    rw [this]; exact (e.add (Rep.strict (b := 1) le_rfl)).mono (by norm_num)

/-- `R` packs `cnt` rows that hold -/
def RowsOK (u : ℕ → ℤ) (κ : ℤ) (R cnt : ℕ) : Prop := R < BW ^ cnt ∧ ∀ i, RowOK u κ (rowN R i)

lemma BW_pos : 0 < BW := by decide +kernel

lemma rows_append {R c R' c' : ℕ} (h : RowsOK u κ R c) (h' : RowsOK u κ R' c') :
    RowsOK u κ (R + BW ^ c * R') (c + c') := by
  have pc : 0 < BW ^ c := Nat.pow_pos BW_pos
  refine ⟨?_, fun i => ?_⟩
  · calc R + BW ^ c * R' < BW ^ c + BW ^ c * R' := Nat.add_lt_add_right h.1 _
      _ = BW ^ c * (R' + 1) := by ring
      _ ≤ BW ^ c * BW ^ c' := Nat.mul_le_mul_left _ h'.1
      _ = BW ^ (c + c') := (pow_add _ _ _).symm
  · by_cases hi : i < c
    · have : rowN (R + BW ^ c * R') i = rowN R i := by
        show (R + BW ^ c * R') / BW ^ i % BW = R / BW ^ i % BW
        obtain ⟨j, rfl⟩ : ∃ j, c = i + (j + 1) := ⟨c - i - 1, by omega⟩
        have : BW ^ (i + (j + 1)) * R' = BW ^ i * (BW * (BW ^ j * R')) := by rw [pow_add, pow_succ]; ring
        rw [this, Nat.add_mul_div_left _ _ (Nat.pow_pos BW_pos), Nat.add_mul_mod_self_left]
      rw [this]; exact h.2 i
    · have : rowN (R + BW ^ c * R') i = rowN R' (i - c) := by
        show (R + BW ^ c * R') / BW ^ i % BW = R' / BW ^ (i - c) % BW
        obtain ⟨j, rfl⟩ : ∃ j, i = c + j := ⟨i - c, by omega⟩
        rw [pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ pc, Nat.div_eq_of_lt h.1,
          Nat.zero_add, Nat.add_sub_cancel_left]
      rw [this]; exact h'.2 _

lemma rows_single {V : ℕ} (h : RowOK u κ V) : RowsOK u κ V 1 := by
  obtain ⟨x, s, hr, hx⟩ := h
  have hV := hr.lt b54
  refine ⟨by simpa using hV, fun i => ?_⟩
  cases i with
  | zero =>
    have : rowN V 0 = V := by show V / BW ^ 0 % BW = V; rw [pow_zero, Nat.div_one, Nat.mod_eq_of_lt hV]
    rw [this]; exact ⟨x, s, hr, hx⟩
  | succ i =>
    have : rowN V (i + 1) = 0 := by
      show V / BW ^ (i + 1) % BW = 0
      rw [Nat.div_eq_of_lt (lt_of_lt_of_le hV (by
        calc BW = BW ^ 1 := (pow_one _).symm
          _ ≤ BW ^ (i + 1) := Nat.pow_le_pow_right BW_pos (by omega))), Nat.zero_mod]
    rw [this]; exact RowOK.zero

lemma encRows_ok : ∀ l : List Row, smallRows l = true → (∀ r ∈ l, r.holds u κ) →
    RowsOK u κ (encRows l) l.length
  | [], _, _ => ⟨by show 0 < BW ^ 0; exact Nat.pow_pos BW_pos, fun i => by
      have : rowN (encRows []) i = 0 := by show 0 / BW ^ i % BW = 0; simp
      rw [this]; exact RowOK.zero⟩
  | r :: l, hs, h => by
    simp only [smallRows, List.all_cons, Bool.and_eq_true] at hs
    have h1 := rows_single (row_ok hs.1 (h r List.mem_cons_self))
    have h2 := encRows_ok l hs.2 (fun r hr => h r (List.mem_cons_of_mem _ hr))
    have := rows_append h1 h2
    rw [pow_one] at this
    show RowsOK u κ (r.enc + BW * encRows l) (l.length + 1)
    rw [Nat.add_comm l.length 1]; exact this

/-! ## certificates -/

lemma force_eq (f : ℕ → ℕ) (i : ℕ) : force f i = f i := by cases i <;> rfl

lemma comb_ok {R : ℕ} (h : ∀ i, RowOK u κ (rowN R i)) (y : ℕ) : ∀ os : List ℕ,
    ∃ x s, Rep u κ (comb R y os) (os.length * 2 ^ 86) x s ∧ x + (s:ℤ) ≤ 0
  | [] => ⟨0, 0, Rep.zero _, by simp⟩
  | o :: os => by
    obtain ⟨x, s, hr, hx⟩ := comb_ok h y os
    simp only [comb]
    cases hb : Nat.beq (Nat.div y o) 0 with
    | true => exact ⟨0, 0, Rep.zero _, by simp⟩
    | false =>
      set n := Nat.mod (Nat.div y (Nat.mul o 256)) 4294967296 with hn
      have nlt : n < 4294967296 := Nat.mod_lt _ (by norm_num)
      rw [force_eq]
      obtain ⟨x', s', hr', hx'⟩ := h (Nat.mod (Nat.div y o) 256)
      refine ⟨n * x' + x, n * s' + s, ?_, ?_⟩
      · refine ((hr'.mul n).add hr).mono ?_
        rw [List.length_cons]
        have : n * 2 ^ 54 ≤ 2 ^ 86 := by
          calc n * 2 ^ 54 ≤ 4294967296 * 2 ^ 54 := Nat.mul_le_mul_right _ nlt.le
            _ = 2 ^ 86 := by norm_num
        linarith
      · have : (n:ℤ) * (x' + s') ≤ n * 0 := mul_le_mul_of_nonneg_left hx' (Int.natCast_nonneg n)
        push_cast; linarith

lemma offs_len : offs.length = 64 := by simp [offs]
lemma b93 : 64 * 2 ^ 86 + 4294967296 * 2 ^ 54 < B1 := by decide +kernel

/-- a passed dual check shows that the value behind `V` is nonnegative -/
lemma dualF_sound (hκ : 0 < κ) {R y V : ℕ} {x : ℤ} (h : ∀ i, RowOK u κ (rowN R i))
    (hV : Rep u κ V (2 ^ 54) x 0) (hc : dualF R y V = true) : 0 ≤ x := by
  simp only [dualF, Bool.and_eq_true] at hc
  obtain ⟨h1, h2, h3⟩ := hc
  obtain ⟨x', s, hr, hx⟩ := comb_ok h y offs
  rw [offs_len] at hr
  set m := Nat.mod y 4294967296 with hm
  have mlt : m < 4294967296 := Nat.mod_lt _ (by norm_num)
  have m0 : 0 < m := of_decide_eq_true h1
  have hW := (hr.add (hV.mul m)).mono (Nat.add_le_add_left (Nat.mul_le_mul_right _ mlt.le) _)
  obtain ⟨e, -⟩ := hW.read b93 h2
  have h3' : cN (comb R y offs + m * V) ≤ cP (comb R y offs + m * V) := Nat.le_of_ble_eq_true h3
  have h4 : (0:ℤ) ≤ ((cP (comb R y offs + m * V) : ℤ) - (cN (comb R y offs + m * V) : ℤ)) * κ :=
    mul_nonneg (by have : (cN (comb R y offs + m * V) : ℤ) ≤ cP (comb R y offs + m * V) := by exact_mod_cast h3'
                   linarith) hκ.le
  rw [← e] at h4
  have s0 : (0:ℤ) ≤ s := Int.natCast_nonneg s
  by_contra hcon
  have : (m:ℤ) * x < 0 := mul_neg_of_pos_of_neg (by exact_mod_cast m0) (not_le.1 hcon)
  linarith

lemma emptyF_sound (hκ : 0 < κ) {R y : ℕ} (h : ∀ i, RowOK u κ (rowN R i)) (hc : emptyF R y = true) : False := by
  simp only [emptyF, Bool.and_eq_true, Bool.or_eq_true] at hc
  obtain ⟨h1, h2⟩ := hc
  obtain ⟨x, s, hr, hx⟩ := comb_ok h y offs
  rw [offs_len] at hr
  obtain ⟨e, es⟩ := (hr.mono (Nat.le_add_right _ (4294967296 * 2 ^ 54))).read b93 h1
  have s0 : (0:ℤ) ≤ s := Int.natCast_nonneg s
  rcases h2 with h2 | ⟨h2, h3⟩
  · have h2' : cN (comb R y offs) < cP (comb R y offs) := of_decide_eq_true h2
    have : (0:ℤ) < ((cP (comb R y offs) : ℤ) - (cN (comb R y offs) : ℤ)) * κ :=
      mul_pos (by have : (cN (comb R y offs) : ℤ) < cP (comb R y offs) := by exact_mod_cast h2'
                  linarith) hκ
    rw [← e] at this; linarith
  · have h2' : cN (comb R y offs) ≤ cP (comb R y offs) := Nat.le_of_ble_eq_true h2
    have h3' : 0 < Nat.div (comb R y offs) B22 := of_decide_eq_true h3
    rw [es] at h3'
    have : (0:ℤ) ≤ ((cP (comb R y offs) : ℤ) - (cN (comb R y offs) : ℤ)) * κ :=
      mul_nonneg (by have : (cN (comb R y offs) : ℤ) ≤ cP (comb R y offs) := by exact_mod_cast h2'
                     linarith) hκ.le
    rw [← e] at this
    have : (0:ℤ) < s := by exact_mod_cast h3'
    linarith

end Cert087
