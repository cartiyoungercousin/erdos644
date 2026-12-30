import Bound157.Blocks

/-!
Built on F. Moreno Ruiz's proof of 157k/187 ("A bound of 157/187 for property (7,2)",
https://github.com/f3rnandomoreno/erdos-644-transversal-bounds): its Lemmas 1-4 (formalised here with the
budget variable), and, as moves of the computer search, its first request (G) and 12 of its covering patterns.
No later lemma of that proof is assumed.

# Section 1: three anchors (Lemma 2) and four anchors (the assignments for (2) and rule (3))
-/

namespace Bound157

set_option maxHeartbeats 2000000

variable {α : Type*} [DecidableEq α]

/-- three edges with empty common intersection -/
structure Good (C : Ctx α) (A B E : Finset α) : Prop where
  mA : A ∈ C.H
  mB : B ∈ C.H
  mE : E ∈ C.H
  e : ∀ x, x ∈ A → x ∈ B → x ∈ E → False

variable {C : Ctx α} {A B E W : Finset α}

theorem Good.swap12 (h : Good C A B E) : Good C B A E := ⟨h.mB, h.mA, h.mE, fun x a b c => h.e x b a c⟩
theorem Good.swap23 (h : Good C A B E) : Good C A E B := ⟨h.mA, h.mE, h.mB, fun x a b c => h.e x a c b⟩
theorem Good.swap13 (h : Good C A B E) : Good C E B A := ⟨h.mE, h.mB, h.mA, fun x a b c => h.e x c b a⟩
theorem Good.rot (h : Good C A B E) : Good C B E A := ⟨h.mB, h.mE, h.mA, fun x a b c => h.e x c a b⟩
theorem Good.rot' (h : Good C A B E) : Good C E A B := ⟨h.mE, h.mA, h.mB, fun x a b c => h.e x b c a⟩

/-- the private part of `A` -/
theorem card_priv (h : ∀ x, x ∈ A → x ∈ B → x ∈ E → False) :
    (A \ (B ∪ E)).card + (A ∩ B).card + (A ∩ E).card = A.card := by
  have h1 := Finset.card_sdiff_add_card_inter A (B ∪ E)
  have h2 : A ∩ (B ∪ E) = (A ∩ B) ∪ (A ∩ E) := Finset.inter_union_distrib_left A B E
  have h3 : Disjoint (A ∩ B) (A ∩ E) := by
    rw [Finset.disjoint_left]
    intro x h4 h5
    rw [Finset.mem_inter] at h4 h5
    exact h x h4.1 h4.2 h5.2
  rw [h2, Finset.card_union_of_disjoint h3] at h1
  omega

theorem Good.cards (h : Good C A B E) :
    (A \ (B ∪ E)).card + (A ∩ B).card + (A ∩ E).card = C.k ∧
    (B \ (A ∪ E)).card + (A ∩ B).card + (B ∩ E).card = C.k ∧
    (E \ (A ∪ B)).card + (A ∩ E).card + (B ∩ E).card = C.k := by
  refine ⟨?_, ?_, ?_⟩
  · rw [card_priv h.e, C.hu A h.mA]
  · rw [Finset.inter_comm A B, card_priv h.swap12.e, C.hu B h.mB]
  · rw [Finset.inter_comm A E, Finset.inter_comm B E, card_priv h.rot'.e, C.hu E h.mE]

/-- every two sets of blocks, one from each list, meet -/
def meets {n : ℕ} (P Q : List (Finset (Fin n) × ℕ)) : Prop := ∀ p ∈ P, ∀ q ∈ Q, ∃ j ∈ p.1, j ∈ q.1

theorem meets.symm {n : ℕ} {P Q : List (Finset (Fin n) × ℕ)} (h : meets P Q) : meets Q P :=
  fun q hq p hp => by
    obtain ⟨j, h1, h2⟩ := h p hp q hq
    exact ⟨j, h2, h1⟩

/-! ## Lemma 2 -/

/-- four blocks on three doubles: the union of a good triple has at least `2M` points -/
theorem two_M_le (h : Good C A B E) :
    2 * C.M + (A ∩ B).card + (A ∩ E).card + (B ∩ E).card ≤ 3 * C.k := by
  by_contra hc
  obtain ⟨cA, cB, cE⟩ := h.cards
  set g1 := (A ∩ B) ∪ (A \ (B ∪ E)) with hg1
  set g2 := (A ∩ E) ∪ (E \ (A ∪ B)) with hg2
  set g3 := (B ∩ E) ∪ (B \ (A ∪ E)) with hg3
  have k1 : g1.card ≤ (A ∩ B).card + (A \ (B ∪ E)).card := Finset.card_union_le _ _
  have k2 : g2.card ≤ (A ∩ E).card + (E \ (A ∪ B)).card := Finset.card_union_le _ _
  have k3 : g3.card ≤ (B ∩ E).card + (B \ (A ∪ E)).card := Finset.card_union_le _ _
  refine C.blocks (s := 3) (n := 4) (by omega) ![A, B, E] (by omega)
    (fun i => by fin_cases i; exacts [h.mA, h.mB, h.mE])
    (fun x => ?_)
    [⟨g1, {0, 1}, [({0, 1}, (g1.card + 1) / 2), ({2, 3}, g1.card / 2)]⟩,
     ⟨g2, {0, 2}, [({0, 2}, (g2.card + 1) / 2), ({1, 3}, g2.card / 2)]⟩,
     ⟨g3, {1, 2}, [({0, 3}, g3.card / 2), ({1, 2}, (g3.card + 1) / 2)]⟩]
    (fun i x hx => ?_) ?_ ?_ ?_ (fun j => ?_)
  · by_cases a : x ∈ A
    · by_cases b : x ∈ B
      · exact ⟨2, fun c => h.e x a b c⟩
      · exact ⟨1, b⟩
    · exact ⟨0, a⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    by_cases a : x ∈ A <;> by_cases b : x ∈ B <;> by_cases c : x ∈ E <;>
      (try exact (h.e x a b c).elim) <;> simp [a, b, c, hg1, hg2, hg3] <;> fin_cases i <;> simp_all
  · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    repeat' apply And.intro
    all_goals
      intro x hx i hi
      simp (config := {failIfUnchanged := false}) only [Finset.mem_union, Finset.mem_inter,
        Finset.mem_sdiff, hg1, hg2, hg3] at hx
      have := h.e x
      fin_cases i <;> first | decide | (exfalso; (try simp at hi); tauto)
  · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true,
      tot_cons, tot_nil]
    omega
  · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    repeat' apply And.intro
    all_goals decide
  · have := C.hM1
    fin_cases j <;> simp [ld] <;> omega

/-- an integer point of the box `[mᵢ, pᵢ]` with prescribed coordinate sum -/
theorem fill (p q r m1 m2 m3 Z : ℕ) (h1 : m1 ≤ p) (h2 : m2 ≤ q) (h3 : m3 ≤ r)
    (k : m1 + m2 + m3 ≤ Z) (l : Z ≤ p + q + r) :
    ∃ z1 z2 z3 : ℕ, m1 ≤ z1 ∧ m2 ≤ z2 ∧ m3 ≤ z3 ∧ z1 ≤ p ∧ z2 ≤ q ∧ z3 ≤ r ∧
      z1 + z2 + z3 = Z := by
  obtain ⟨z1, a1, b1, c1, d1⟩ : ∃ z1, m1 ≤ z1 ∧ z1 ≤ p ∧ z1 + m2 + m3 ≤ Z ∧
      (z1 = p ∨ z1 + m2 + m3 = Z) := by
    rcases le_total (p + m2 + m3) Z with h | h
    · exact ⟨p, h1, le_rfl, h, Or.inl rfl⟩
    · exact ⟨Z - m2 - m3, by omega, by omega, by omega, Or.inr (by omega)⟩
  obtain ⟨z2, a2, b2, c2, d2⟩ : ∃ z2, m2 ≤ z2 ∧ z2 ≤ q ∧ z1 + z2 + m3 ≤ Z ∧
      (z2 = q ∨ z1 + z2 + m3 = Z) := by
    rcases le_total (z1 + q + m3) Z with h | h
    · exact ⟨q, h2, le_rfl, h, Or.inl rfl⟩
    · exact ⟨Z - z1 - m3, by omega, by omega, by omega, Or.inr (by omega)⟩
  exact ⟨z1, z2, Z - z1 - z2, a1, a2, by omega, b1, b2, by omega, by omega⟩

/-- the numbers used by the central block and three arms -/
theorem arms_split (t p q r k M : ℕ) (hlo : 31 * k ≤ 37 * t) (hhi : 7 * t ≤ 6 * k) (hM1 : (187 * t) + 187 ≤ 187 * M) (hM2 : 187 * M < (187 * t) + 374)
    (hp : 187 * p ≤ (187 * (2 * t - k))) (hq : 187 * q ≤ (187 * (2 * t - k))) (hr : 187 * r ≤ (187 * (2 * t - k)))
    (hs : (374 * p - (187 * (2 * t - k))) + (374 * q - (187 * (2 * t - k))) + (374 * r - (187 * (2 * t - k))) + (187 * t) ≤
      187 * (p + q + r)) :
    ∃ z1 z2 z3 y1 y2 y3 Z : ℕ, y1 + z1 = p ∧ y2 + z2 = q ∧ y3 + z3 = r ∧
      (Z = 0 ∨ Z + M = p + q + r) ∧ p + q + r ≤ M + Z ∧ z1 + z2 + z3 = Z ∧
      Z + p + k ≤ M + z1 + q + r ∧ Z + q + k ≤ M + z2 + p + r ∧ Z + r + k ≤ M + z3 + p + q := by
  have side : ∀ x P m : ℕ, 187 * x ≤ (187 * (2 * t - k)) → P = 374 * x - (187 * (2 * t - k)) → m = 2 * x + k - 2 * M →
      m ≤ x ∧ 2 * x + k ≤ 2 * M + m ∧ 187 * m ≤ P ∧ (m = 0 ∨ 187 * m + 374 ≤ P) := by
    intro x P m hx hP hm
    omega
  obtain ⟨m1, e1⟩ : ∃ m, m = 2 * p + k - 2 * M := ⟨_, rfl⟩
  obtain ⟨m2, e2⟩ : ∃ m, m = 2 * q + k - 2 * M := ⟨_, rfl⟩
  obtain ⟨m3, e3⟩ : ∃ m, m = 2 * r + k - 2 * M := ⟨_, rfl⟩
  obtain ⟨P1, f1⟩ : ∃ P, P = 374 * p - (187 * (2 * t - k)) := ⟨_, rfl⟩
  obtain ⟨P2, f2⟩ : ∃ P, P = 374 * q - (187 * (2 * t - k)) := ⟨_, rfl⟩
  obtain ⟨P3, f3⟩ : ∃ P, P = 374 * r - (187 * (2 * t - k)) := ⟨_, rfl⟩
  obtain ⟨le1, c1, d1, g1⟩ := side p P1 m1 hp f1 e1
  obtain ⟨le2, c2, d2, g2⟩ := side q P2 m2 hq f2 e2
  obtain ⟨le3, c3, d3, g3⟩ := side r P3 m3 hr f3 e3
  have big : ∀ x P : ℕ, 187 * x ≤ (187 * (2 * t - k)) → P = 374 * x - (187 * (2 * t - k)) →
      P + (187 * t) ≤ 187 * (p + q + r) → k + 2 * x ≤ M + (p + q + r) := by
    intro x P hx hP h
    omega
  rw [← f1, ← f2, ← f3] at hs
  have big1 := big p P1 hp f1 (by omega)
  have big2 := big q P2 hq f2 (by omega)
  have big3 := big r P3 hr f3 (by omega)
  clear e1 e2 e3 f1 f2 f3 side big hp hq hr
  obtain ⟨Z, hZ0, hZM, hZle, key⟩ : ∃ Z, (Z = 0 ∨ Z + M = p + q + r) ∧ p + q + r ≤ M + Z ∧
      Z ≤ p + q + r ∧ m1 + m2 + m3 ≤ Z := by
    refine ⟨p + q + r - M, by omega, by omega, by omega, ?_⟩
    rcases g1 with a | a <;> rcases g2 with b | b <;> rcases g3 with c | c <;> omega
  clear g1 g2 g3 d1 d2 d3 hs
  have fin : ∀ z x o1 o2 m : ℕ, p + q + r = x + o1 + o2 → m ≤ z → 2 * x + k ≤ 2 * M + m →
      k + 2 * x ≤ M + (p + q + r) → (Z = 0 ∨ Z + M = p + q + r) → Z + x + k ≤ M + z + o1 + o2 := by
    intro z x o1 o2 m h0 h1 h2 h3 h4
    omega
  obtain ⟨z1, z2, z3, l1, l2, l3, u1, u2, u3, hsum⟩ := fill p q r m1 m2 m3 Z le1 le2 le3 key hZle
  obtain ⟨y1, v1⟩ : ∃ y, y + z1 = p := ⟨p - z1, by omega⟩
  obtain ⟨y2, v2⟩ : ∃ y, y + z2 = q := ⟨q - z2, by omega⟩
  obtain ⟨y3, v3⟩ : ∃ y, y + z3 = r := ⟨r - z3, by omega⟩
  exact ⟨z1, z2, z3, y1, y2, y3, Z, v1, v2, v3, hZ0, hZM, hsum,
    fin z1 p q r m1 rfl l1 c1 big1 hZ0, fin z2 q p r m2 (by omega) l2 c2 big2 hZ0,
    fin z3 r p q m3 (by omega) l3 c3 big3 hZ0⟩

/-- the central block and three arms -/
theorem two_arms (h : Good C A B E)
    (hp : 187 * (A ∩ B).card ≤ (187 * (2 * C.t - C.k))) (hq : 187 * (A ∩ E).card ≤ (187 * (2 * C.t - C.k)))
    (hr : 187 * (B ∩ E).card ≤ (187 * (2 * C.t - C.k)))
    (hs : (374 * (A ∩ B).card - (187 * (2 * C.t - C.k))) + (374 * (A ∩ E).card - (187 * (2 * C.t - C.k))) +
      (374 * (B ∩ E).card - (187 * (2 * C.t - C.k))) + (187 * C.t) ≤
        187 * ((A ∩ B).card + (A ∩ E).card + (B ∩ E).card)) : False := by
  obtain ⟨cA, cB, cE⟩ := h.cards
  have hM1 := C.hM1
  have hlo := C.hlo
  have hhi := C.hhi
  have hM2 := C.hM2
  obtain ⟨p, hpp⟩ : ∃ p, p = (A ∩ B).card := ⟨_, rfl⟩
  obtain ⟨q, hqq⟩ : ∃ q, q = (A ∩ E).card := ⟨_, rfl⟩
  obtain ⟨r, hrr⟩ : ∃ r, r = (B ∩ E).card := ⟨_, rfl⟩
  rw [← hpp] at cA cB hp hs
  rw [← hqq] at cA cE hq hs
  rw [← hrr] at cB cE hr hs
  obtain ⟨z1, z2, z3, y1, y2, y3, Z, e1, e2, e3, hZ, hZM, hsum, f1, f2, f3⟩ :=
    arms_split C.t p q r C.k C.M hlo hhi hM1 hM2 hp hq hr hs
  obtain ⟨pa, hpa⟩ : ∃ n, n = (A \ (B ∪ E)).card := ⟨_, rfl⟩
  obtain ⟨pb, hpb⟩ : ∃ n, n = (B \ (A ∪ E)).card := ⟨_, rfl⟩
  obtain ⟨pe, hpe⟩ : ∃ n, n = (E \ (A ∪ B)).card := ⟨_, rfl⟩
  rw [← hpa] at cA
  rw [← hpb] at cB
  rw [← hpe] at cE
  clear hs hp hq hr
  refine C.blocks (s := 3) (n := 4) (by omega) ![A, B, E] (by omega)
    (fun i => by fin_cases i; exacts [h.mA, h.mB, h.mE])
    (fun x => ?_)
    [⟨A ∩ B, {0, 1}, [({1, 2, 3}, z1), ({0, 1}, y1)]⟩,
     ⟨A ∩ E, {0, 2}, [({1, 2, 3}, z2), ({0, 2}, y2)]⟩,
     ⟨B ∩ E, {1, 2}, [({1, 2, 3}, z3), ({0, 3}, y3)]⟩,
     ⟨E \ (A ∪ B), {2}, [({1}, pe)]⟩,
     ⟨B \ (A ∪ E), {1}, [({2}, pb)]⟩,
     ⟨A \ (B ∪ E), {0}, [({3}, pa)]⟩]
    (fun i x hx => ?_) ?_ ?_ ?_ (fun j => ?_)
  · by_cases a : x ∈ A
    · by_cases b : x ∈ B
      · exact ⟨2, fun c => h.e x a b c⟩
      · exact ⟨1, b⟩
    · exact ⟨0, a⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    by_cases a : x ∈ A <;> by_cases b : x ∈ B <;> by_cases c : x ∈ E <;>
      (try exact (h.e x a b c).elim) <;> simp [a, b, c] <;> fin_cases i <;> simp_all
  · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    repeat' apply And.intro
    all_goals
      intro x hx i hi
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] at hx
      have := h.e x
      fin_cases i <;> first | decide | (exfalso; (try simp at hi); tauto)
  · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true,
      tot_cons, tot_nil]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    repeat' apply And.intro
    all_goals decide
  · fin_cases j <;> simp [ld] <;> omega

/-! ## four anchors -/

/-- Good triple `A B E` (in the paper's notation `Y₁ = A∩E`, `X₁ = A∩B`, `Z₁ = B∩E`) and a fourth
edge `W` avoiding `X₁` and `Z₁`. It suffices to distribute eight regions over three blocks so that
the four products `H×B`, `(Y₁∖H)×A'`, `X₁×B'`, `Z₁×C'` are covered. -/
theorem four (h : Good C A B E) (hW : W ∈ C.H)
    (h1 : ∀ x ∈ W, x ∈ A → x ∈ B → False) (h2 : ∀ x ∈ W, x ∈ B → x ∈ E → False)
    (pH pY pX pZ pA pA0 pB pC : List (Finset (Fin 3) × ℕ))
    (cH : (A ∩ E ∩ W).card ≤ tot pH) (cY : ((A ∩ E) \ W).card ≤ tot pY)
    (cX : (A ∩ B).card ≤ tot pX) (cZ : (B ∩ E).card ≤ tot pZ)
    (cA : ((B \ (A ∪ E)) ∩ W).card ≤ tot pA) (cA0 : ((B \ (A ∪ E)) \ W).card ≤ tot pA0)
    (cB : ((E \ (A ∪ B)) ∩ W).card ≤ tot pB) (cC : ((A \ (B ∪ E)) ∩ W).card ≤ tot pC)
    (mHX : meets pH pX) (mHZ : meets pH pZ) (mHA : meets pH pA) (mHA0 : meets pH pA0)
    (mY : meets pY pA) (mX : meets pX pB) (mZ : meets pZ pC)
    (hl : ∀ j, ld pH j + ld pY j + ld pX j + ld pZ j + ld pA j + ld pA0 j + ld pB j + ld pC j
      ≤ C.M) : False := by
  refine C.blocks (s := 4) (n := 3) (by omega) ![A, B, E, W] (by omega)
    (fun i => by fin_cases i; exacts [h.mA, h.mB, h.mE, hW])
    (fun x => ?_)
    [⟨A ∩ E ∩ W, {0, 2, 3}, pH⟩, ⟨(A ∩ E) \ W, {0, 2}, pY⟩, ⟨A ∩ B, {0, 1}, pX⟩,
     ⟨B ∩ E, {1, 2}, pZ⟩, ⟨(B \ (A ∪ E)) ∩ W, {1, 3}, pA⟩, ⟨(B \ (A ∪ E)) \ W, {1}, pA0⟩,
     ⟨(E \ (A ∪ B)) ∩ W, {2, 3}, pB⟩, ⟨(A \ (B ∪ E)) ∩ W, {0, 3}, pC⟩,
     ⟨(E \ (A ∪ B)) \ W, {2}, [(∅, ((E \ (A ∪ B)) \ W).card)]⟩,
     ⟨(A \ (B ∪ E)) \ W, {0}, [(∅, ((A \ (B ∪ E)) \ W).card)]⟩,
     ⟨W \ (A ∪ B ∪ E), {3}, [(∅, (W \ (A ∪ B ∪ E)).card)]⟩]
    (fun i x hx => ?_) ?_ ?_ ?_ (fun j => ?_)
  · by_cases a : x ∈ A
    · by_cases b : x ∈ B
      · exact ⟨2, fun c => h.e x a b c⟩
      · exact ⟨1, b⟩
    · exact ⟨0, a⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    by_cases a : x ∈ A <;> by_cases b : x ∈ B <;> by_cases c : x ∈ E <;> by_cases d : x ∈ W <;>
      (try exact (h.e x a b c).elim) <;> simp [a, b, c, d] <;> fin_cases i <;> simp_all
  · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    repeat' apply And.intro
    all_goals
      intro x hx i hi
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] at hx
      have := h.e x
      have := h1 x
      have := h2 x
      fin_cases i <;> first | decide | (exfalso; (try simp at hi); tauto)
  · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    exact ⟨cH, cY, cX, cZ, cA, cA0, cB, cC, by simp, by simp, by simp⟩
  · intro c hc d hd hsg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc hd
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      dsimp only at hsg ⊢ <;>
      first
        | exact absurd hsg (by decide)
        | exact mHX | exact mHZ | exact mHA | exact mHA0 | exact mY | exact mX | exact mZ
        | exact mHX.symm | exact mHZ.symm | exact mHA.symm | exact mHA0.symm
        | exact mY.symm | exact mX.symm | exact mZ.symm
  · have := hl j
    simp only [load_cons, load_nil, ld_cons, ld_nil, Finset.notMem_empty, ite_false]
    omega

/-! ## the region cardinals -/

theorem card_part (h : Good C A B E) :
    ((A ∩ E) \ W).card + (A ∩ E ∩ W).card = (A ∩ E).card ∧
    ((B \ (A ∪ E)) \ W).card + ((B \ (A ∪ E)) ∩ W).card + (A ∩ B).card + (B ∩ E).card = C.k := by
  refine ⟨Finset.card_sdiff_add_card_inter _ _, ?_⟩
  have := Finset.card_sdiff_add_card_inter (B \ (A ∪ E)) W
  have := h.cards.2.1
  omega

/-! ## rows of the table after (2)

`h = |H|`, `p, q, r = |Y₁|, |X₁|, |Z₁|`, `a, b, d = |A'|, |B'|, |C'|`. -/

section rows

variable (h : Good C A B E) (hW : W ∈ C.H)
  (h1 : ∀ x ∈ W, x ∈ A → x ∈ B → False) (h2 : ∀ x ∈ W, x ∈ B → x ∈ E → False)
  {hh p q r a b d : ℕ}
  (eh : (A ∩ E ∩ W).card = hh) (ep : (A ∩ E).card = p) (eq' : (A ∩ B).card = q)
  (er : (B ∩ E).card = r) (ea : ((B \ (A ∪ E)) ∩ W).card = a)
  (eb : ((E \ (A ∪ B)) ∩ W).card = b) (ed : ((A \ (B ∪ E)) ∩ W).card = d)

include h hW h1 h2 eh ep eq' er ea eb ed

theorem rowI (t1 : hh + q + b ≤ C.M) (t2 : hh + r + d ≤ C.M) (t3 : p + a ≤ C.M)
    (tt : C.k + p + 2 * hh + b + d ≤ 3 * C.M) : False := by
  obtain ⟨cY, cA0⟩ := card_part (W := W) h
  obtain ⟨c0, hc0⟩ : ∃ n, n = ((B \ (A ∪ E)) \ W).card := ⟨_, rfl⟩
  rw [eh, ep] at cY
  rw [← hc0, ea, eq', er] at cA0
  obtain ⟨c1, hc1⟩ : ∃ n, n = min c0 (C.M - (hh + q + b)) := ⟨_, rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ n, n = min (c0 - c1) (C.M - (hh + r + d)) := ⟨_, rfl⟩
  refine four h hW h1 h2 [({0, 1, 2}, hh)] [({2}, p - hh)] [({0}, q)] [({1}, r)] [({2}, a)]
    [({0}, c1), ({1}, c2), ({2}, c0 - c1 - c2)] [({0}, b)] [({1}, d)] ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (by unfold meets; simp) (by unfold meets; simp) (by unfold meets; simp)
    (by unfold meets; simp) (by unfold meets; simp) (by unfold meets; simp)
    (by unfold meets; simp) (fun j => ?_)
  iterate 8 (simp only [tot_cons, tot_nil]; omega)
  fin_cases j <;> simp [ld] <;> omega

theorem rowII (t1 : q + r + hh + d ≤ C.M) (t2 : p + a ≤ C.M) (t3 : q ≤ C.M)
    (t4 : C.k + p + hh + d ≤ 2 * C.M) (t5 : 2 * q + r + hh + d + b ≤ 2 * C.M)
    (tt : C.k + q + p + hh + d + b ≤ 3 * C.M) : False := by
  obtain ⟨cY, cA0⟩ := card_part (W := W) h
  obtain ⟨c0, hc0⟩ : ∃ n, n = ((B \ (A ∪ E)) \ W).card := ⟨_, rfl⟩
  rw [eh, ep] at cY
  rw [← hc0, ea, eq', er] at cA0
  obtain ⟨c2, hc2⟩ : ∃ n, n = min c0 (C.M - (p + a)) := ⟨_, rfl⟩
  obtain ⟨b3, hb3⟩ : ∃ n, n = min b (C.M - q) := ⟨_, rfl⟩
  refine four h hW h1 h2 [({0, 1}, hh)] [({1}, p - hh)] [({0, 2}, q)] [({0}, r)] [({1}, a)]
    [({0}, c0 - c2), ({1}, c2)] [({0}, b - b3), ({2}, b3)] [({0}, d)] ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (by unfold meets; simp) (by unfold meets; simp) (by unfold meets; simp)
    (by unfold meets; simp) (by unfold meets; simp) (by unfold meets; simp)
    (by unfold meets; simp) (fun j => ?_)
  iterate 8 (simp only [tot_cons, tot_nil]; omega)
  fin_cases j <;> simp [ld] <;> omega

theorem rowIII (t1 : r + hh + d ≤ C.M) (t2 : p + a ≤ C.M) (t3 : q + b ≤ C.M)
    (tt : C.k + p + hh + d ≤ 2 * C.M) : False := by
  obtain ⟨cY, cA0⟩ := card_part (W := W) h
  obtain ⟨c0, hc0⟩ : ∃ n, n = ((B \ (A ∪ E)) \ W).card := ⟨_, rfl⟩
  rw [eh, ep] at cY
  rw [← hc0, ea, eq', er] at cA0
  obtain ⟨x1, hx1⟩ : ∃ n, n = min q (C.M - (r + hh + d)) := ⟨_, rfl⟩
  obtain ⟨c1, hc1⟩ : ∃ n, n = min c0 (C.M - (r + hh + d) - x1) := ⟨_, rfl⟩
  refine four h hW h1 h2 [({0, 1}, hh)] [({1}, p - hh)] [({0, 2}, x1), ({1, 2}, q - x1)]
    [({0}, r)] [({1}, a)] [({0}, c1), ({1}, c0 - c1)] [({2}, b)] [({0}, d)] ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (by unfold meets; simp) (by unfold meets; simp) (by unfold meets; simp)
    (by unfold meets; simp) (by unfold meets; simp) (by unfold meets; simp)
    (by unfold meets; simp) (fun j => ?_)
  iterate 8 (simp only [tot_cons, tot_nil]; omega)
  fin_cases j <;> simp [ld] <;> omega

end rows

/-! ## rule (3): three disjoint products -/

/-- one heavy product `m × n` and two light ones of total side sizes `U`, `V` -/
theorem heavy (M m n U V : ℕ) (h1 : m ≤ M) (h2 : U + m + n ≤ 2 * M) (h3 : V + m + n ≤ 2 * M)
    (h4 : M < m + n → U + V + 3 * m + 2 * n ≤ 4 * M) (hU : U ≤ M) (hV : V ≤ M) :
    ∃ pm pn : List (Finset (Fin 3) × ℕ), m ≤ tot pm ∧ n ≤ tot pn ∧ meets pm pn ∧
      ld pm 0 + ld pn 0 ≤ M ∧ ld pm 1 + ld pn 1 + U ≤ M ∧ ld pm 2 + ld pn 2 + V ≤ M := by
  rcases le_or_gt (m + n) M with hmn | hmn
  · refine ⟨[({0}, m)], [({0}, n)], by simp, by simp, by unfold meets; simp, ?_, ?_, ?_⟩ <;>
      simp [ld] <;> omega
  · have := h4 hmn
    obtain ⟨l, hl⟩ : ∃ l, l = m + n - M := ⟨_, rfl⟩
    obtain ⟨y, hy⟩ : ∃ y, y = min m (M - U - l) := ⟨_, rfl⟩
    refine ⟨[({0, 1}, y), ({0, 2}, m - y)], [({1, 2}, l), ({0}, n - l)], ?_, ?_,
      by unfold meets; simp, ?_, ?_, ?_⟩
    · simp only [tot_cons, tot_nil]; omega
    · simp only [tot_cons, tot_nil]; omega
    all_goals simp [ld]; omega

/-- three disjoint products, the fourth edge missing all three doubles -/
theorem three (h : Good C A B E) (hW : W ∈ C.H)
    (h1 : ∀ x ∈ W, x ∈ A → x ∈ B → False) (h2 : ∀ x ∈ W, x ∈ B → x ∈ E → False)
    (h3 : ∀ x ∈ W, x ∈ A → x ∈ E → False)
    (pY pA pX pB pZ pC : List (Finset (Fin 3) × ℕ))
    (cY : (A ∩ E).card ≤ tot pY) (cX : (A ∩ B).card ≤ tot pX) (cZ : (B ∩ E).card ≤ tot pZ)
    (cA : ((B \ (A ∪ E)) ∩ W).card ≤ tot pA)
    (cB : ((E \ (A ∪ B)) ∩ W).card ≤ tot pB) (cC : ((A \ (B ∪ E)) ∩ W).card ≤ tot pC)
    (mY : meets pY pA) (mX : meets pX pB) (mZ : meets pZ pC)
    (hl : ∀ j, ld pY j + ld pA j + ld pX j + ld pB j + ld pZ j + ld pC j ≤ C.M) : False := by
  have e : A ∩ E ∩ W = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
    simp only [Finset.mem_inter] at hx
    exact h3 x hx.2 hx.1.1 hx.1.2
  refine four h hW h1 h2 [] pY pX pZ pA [(∅, ((B \ (A ∪ E)) \ W).card)] pB pC
    (by rw [e]; simp) (le_trans (Finset.card_le_card Finset.sdiff_subset) cY) cX cZ cA (by simp)
    cB cC (by unfold meets; simp) (by unfold meets; simp) (by unfold meets; simp)
    (by unfold meets; simp) mY mX mZ (fun j => ?_)
  have := hl j
  simp only [ld_nil, ld_cons, Finset.notMem_empty, ite_false]
  omega

/-- **Rule (3)** together with the trivial case: the side sizes are `p, a`; `q, b`; `r, d`. -/
theorem rule3 (h : Good C A B E) (hW : W ∈ C.H)
    (h1 : ∀ x ∈ W, x ∈ A → x ∈ B → False) (h2 : ∀ x ∈ W, x ∈ B → x ∈ E → False)
    (h3 : ∀ x ∈ W, x ∈ A → x ∈ E → False) {p q r a b d : ℕ}
    (ep : (A ∩ E).card = p) (eq' : (A ∩ B).card = q) (er : (B ∩ E).card = r)
    (ea : ((B \ (A ∪ E)) ∩ W).card = a) (eb : ((E \ (A ∪ B)) ∩ W).card = b)
    (ed : ((A \ (B ∪ E)) ∩ W).card = d)
    (hp : p ≤ C.M) (hq : q ≤ C.M) (hr : r ≤ C.M)
    (s1 : p + a + (q + b) ≤ 2 * C.M) (s2 : p + a + (r + d) ≤ 2 * C.M)
    (s3 : q + b + (r + d) ≤ 2 * C.M)
    (w1 : C.M < p + a → (q + b) + (r + d) + 3 * p + 2 * a ≤ 4 * C.M)
    (w2 : C.M < q + b → (p + a) + (r + d) + 3 * q + 2 * b ≤ 4 * C.M)
    (w3 : C.M < r + d → (p + a) + (q + b) + 3 * r + 2 * d ≤ 4 * C.M) : False := by
  have key : ∃ pY pA pX pB pZ pC : List (Finset (Fin 3) × ℕ), p ≤ tot pY ∧ a ≤ tot pA ∧
      q ≤ tot pX ∧ b ≤ tot pB ∧ r ≤ tot pZ ∧ d ≤ tot pC ∧ meets pY pA ∧ meets pX pB ∧
      meets pZ pC ∧ ∀ j, ld pY j + ld pA j + ld pX j + ld pB j + ld pZ j + ld pC j ≤ C.M := by
    have one : ∀ (j0 : Fin 3) (n m : ℕ) (j : Fin 3),
        ld [(({j0} : Finset (Fin 3)), n)] j + ld [(({j0} : Finset (Fin 3)), m)] j =
          if j = j0 then n + m else 0 := by
      intro j0 n m j
      by_cases hj : j = j0 <;> simp [ld, hj]
    have mm : ∀ (j0 : Fin 3) (n m : ℕ),
        meets [(({j0} : Finset (Fin 3)), n)] [(({j0} : Finset (Fin 3)), m)] := by
      intro j0 n m
      unfold meets; simp
    by_cases k1 : C.M < p + a
    · obtain ⟨pm, pn, t1, t2, t3, l0, l1, l2⟩ := heavy C.M p a (q + b) (r + d) hp (by omega)
        (by omega) (fun hh => w1 hh) (by omega) (by omega)
      refine ⟨pm, pn, [({1}, q)], [({1}, b)], [({2}, r)], [({2}, d)], t1, t2, by simp, by simp,
        by simp, by simp, t3, mm _ _ _, mm _ _ _, fun j => ?_⟩
      have u := one 1 q b j
      have v := one 2 r d j
      fin_cases j <;> simp at u v ⊢ <;> omega
    by_cases k2 : C.M < q + b
    · obtain ⟨pm, pn, t1, t2, t3, l0, l1, l2⟩ := heavy C.M q b (p + a) (r + d) hq (by omega)
        (by omega) (fun hh => w2 hh) (by omega) (by omega)
      refine ⟨[({1}, p)], [({1}, a)], pm, pn, [({2}, r)], [({2}, d)], by simp, by simp, t1, t2,
        by simp, by simp, mm _ _ _, t3, mm _ _ _, fun j => ?_⟩
      have u := one 1 p a j
      have v := one 2 r d j
      fin_cases j <;> simp at u v ⊢ <;> omega
    by_cases k3 : C.M < r + d
    · obtain ⟨pm, pn, t1, t2, t3, l0, l1, l2⟩ := heavy C.M r d (p + a) (q + b) hr (by omega)
        (by omega) (fun hh => w3 hh) (by omega) (by omega)
      refine ⟨[({1}, p)], [({1}, a)], [({2}, q)], [({2}, b)], pm, pn, by simp, by simp, by simp,
        by simp, t1, t2, mm _ _ _, mm _ _ _, t3, fun j => ?_⟩
      have u := one 1 p a j
      have v := one 2 q b j
      fin_cases j <;> simp at u v ⊢ <;> omega
    · refine ⟨[({0}, p)], [({0}, a)], [({1}, q)], [({1}, b)], [({2}, r)], [({2}, d)], by simp,
        by simp, by simp, by simp, by simp, by simp, mm _ _ _, mm _ _ _, mm _ _ _, fun j => ?_⟩
      have u := one 0 p a j
      have v := one 1 q b j
      have w := one 2 r d j
      fin_cases j <;> simp at u v w ⊢ <;> omega
  obtain ⟨pY, pA, pX, pB, pZ, pC, t1, t2, t3, t4, t5, t6, m1, m2, m3, hl⟩ := key
  exact three h hW h1 h2 h3 pY pA pX pB pZ pC (ep ▸ t1) (eq' ▸ t3) (er ▸ t5) (ea ▸ t2) (eb ▸ t4)
    (ed ▸ t6) m1 m2 m3 hl

end Bound157
