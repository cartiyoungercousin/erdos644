import Paper156977.Lemma4

/-!
# Lemma 12: a three-colour assignment on four anchors
-/

namespace Paper156977

set_option maxHeartbeats 8000000

variable {α : Type*} [DecidableEq α] {C : Ctx α} {A1 A2 A3 H : Finset α}

/-- Hall's condition for three demands and three supplies, a demand never using its own supply.
`α, β, γ` are what supplies `1, 2, 3` send to colours `2, 3, 1`. -/
theorem transport (q1 q2 q3 d1 d2 d3 : ℕ) (h1 : d1 ≤ q2 + q3) (h2 : d2 ≤ q1 + q3)
    (h3 : d3 ≤ q1 + q2) (h : d1 + d2 + d3 ≤ q1 + q2 + q3) :
    ∃ a b c : ℕ, a ≤ q1 ∧ b ≤ q2 ∧ c ≤ q3 ∧ d1 + b ≤ q2 + c ∧ d2 + c ≤ q3 + a ∧
      d3 + a ≤ q1 + b := by
  obtain ⟨a, ha⟩ : ∃ a, a = max (d2 - q3) (d1 + d2 - (q2 + q3)) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = d3 + a - q1 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = d1 + b - q2 := ⟨_, rfl⟩
  refine ⟨a, b, c, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- The parts of a private region of size `q` with `a` points in `H`, when `r` units are sent to the
first of the two other colours: `(H to first, non-H to first, H to second, non-H to second)`. -/
theorem private_split (q a r : ℕ) (ha : a ≤ q) (hr : r ≤ q) :
    ∃ e1 o1 e2 o2 : ℕ, e1 + e2 = a ∧ o1 + o2 + a = q ∧ o1 + a = r + e1 ∧ o2 + r + a = q + e2 := by
  refine ⟨a - min r a, r - min r a, min r a, q - a - (r - min r a), ?_, ?_, ?_, ?_⟩ <;> omega

/-- the colour classes: given demands satisfied, how many non-`H` points to mark in each -/
theorem marks (lam M p1 p2 p3 h1 h2 h3 o1 o2 o3 e1 e2 e3 : ℕ)
    (hK : p1 + p2 + p3 + (e1 + o1) + (e2 + o2) + (e3 + o3) = 2 * M + lam)
    (b1 : lam + 2 * (h1 + e1) ≤ p1 + (e1 + o1)) (b2 : lam + 2 * (h2 + e2) ≤ p2 + (e2 + o2))
    (b3 : lam + 2 * (h3 + e3) ≤ p3 + (e3 + o3)) :
    ∃ m1 m2 m3 : ℕ, h1 + e1 ≤ m1 ∧ h2 + e2 ≤ m2 ∧ h3 + e3 ≤ m3 ∧
      m1 ≤ p1 + (e1 + o1) ∧ m2 ≤ p2 + (e2 + o2) ∧ m3 ≤ p3 + (e3 + o3) ∧
      p1 + (e1 + o1) + m2 + m3 ≤ M + m1 ∧ p2 + (e2 + o2) + m1 + m3 ≤ M + m2 ∧
      p3 + (e3 + o3) + m1 + m2 ≤ M + m3 := by
  refine ⟨(p1 + (e1 + o1) - lam) / 2, (p2 + (e2 + o2) - lam) / 2, (p3 + (e3 + o3) - lam) / 2,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- **Lemma 12.** `p` doubles `A2∩A3, A1∩A3, A1∩A2`, `h, a` the contacts of `H`. -/
theorem lemma12 (g : Good C A1 A2 A3) (hH : H ∈ C.H) {h1 h2 h3 a1 a2 a3 q1 : ℕ}
    (eh1 : (A2 ∩ A3 ∩ H).card = h1) (eh2 : (A1 ∩ A3 ∩ H).card = h2)
    (eh3 : (A1 ∩ A2 ∩ H).card = h3)
    (ea1 : ((A1 \ (A2 ∪ A3)) ∩ H).card = a1) (ea2 : ((A2 \ (A1 ∪ A3)) ∩ H).card = a2)
    (ea3 : ((A3 \ (A1 ∪ A2)) ∩ H).card = a3) (eq1 : (A1 \ (A2 ∪ A3)).card = q1)
    (c24 : h1 + h2 + h3 + a1 + a2 + a3 + 3 * C.k ≤
      3 * C.M + (A2 ∩ A3).card + (A1 ∩ A3).card + (A1 ∩ A2).card)
    (c251 : 2 * h1 + a2 + a3 + C.k ≤ 2 * C.M) (c252 : 2 * h2 + a1 + a3 + C.k ≤ 2 * C.M)
    (c253 : 2 * h3 + a1 + a2 + C.k ≤ 2 * C.M)
    (c261 : 2 * h2 + 2 * h3 + 2 * a1 + a2 + a3 + q1 + 2 * C.k ≤ 4 * C.M)
    (c262 : 2 * h1 + 2 * h3 + a1 + 2 * a2 + a3 + (A2 \ (A1 ∪ A3)).card + 2 * C.k ≤ 4 * C.M)
    (c263 : 2 * h1 + 2 * h2 + a1 + a2 + 2 * a3 + (A3 \ (A1 ∪ A2)).card + 2 * C.k ≤ 4 * C.M) :
    False := by
  obtain ⟨cA, cB, cE⟩ := g.cards
  have hK := two_M_le g
  rw [eq1] at cA
  obtain ⟨q2, eq2⟩ : ∃ n, (A2 \ (A1 ∪ A3)).card = n := ⟨_, rfl⟩
  obtain ⟨q3, eq3⟩ : ∃ n, (A3 \ (A1 ∪ A2)).card = n := ⟨_, rfl⟩
  rw [eq2] at cB c262
  rw [eq3] at cE c263
  have s1 : ((A2 ∩ A3) \ H).card + h1 = (A2 ∩ A3).card := by
    rw [← eh1]; exact Finset.card_sdiff_add_card_inter _ _
  have s2 : ((A1 ∩ A3) \ H).card + h2 = (A1 ∩ A3).card := by
    rw [← eh2]; exact Finset.card_sdiff_add_card_inter _ _
  have s3 : ((A1 ∩ A2) \ H).card + h3 = (A1 ∩ A2).card := by
    rw [← eh3]; exact Finset.card_sdiff_add_card_inter _ _
  have t1 : ((A1 \ (A2 ∪ A3)) \ H).card + a1 = q1 := by
    rw [← ea1, ← eq1]; exact Finset.card_sdiff_add_card_inter _ _
  have t2 : ((A2 \ (A1 ∪ A3)) \ H).card + a2 = q2 := by
    rw [← ea2, ← eq2]; exact Finset.card_sdiff_add_card_inter _ _
  have t3 : ((A3 \ (A1 ∪ A2)) \ H).card + a3 = q3 := by
    rw [← ea3, ← eq3]; exact Finset.card_sdiff_add_card_inter _ _
  obtain ⟨p1, ep1⟩ : ∃ n, (A2 ∩ A3).card = n := ⟨_, rfl⟩
  obtain ⟨p2, ep2⟩ : ∃ n, (A1 ∩ A3).card = n := ⟨_, rfl⟩
  obtain ⟨p3, ep3⟩ : ∃ n, (A1 ∩ A2).card = n := ⟨_, rfl⟩
  rw [ep2, ep3] at cA
  rw [ep3, ep1] at cB
  rw [ep2, ep1] at cE
  rw [ep3, ep2, ep1] at hK
  rw [ep1] at s1 c24
  rw [ep2] at s2 c24
  rw [ep3] at s3 c24
  obtain ⟨f1', ef1⟩ : ∃ n, ((A2 ∩ A3) \ H).card = n := ⟨_, rfl⟩
  obtain ⟨f2', ef2⟩ : ∃ n, ((A1 ∩ A3) \ H).card = n := ⟨_, rfl⟩
  obtain ⟨f3', ef3⟩ : ∃ n, ((A1 ∩ A2) \ H).card = n := ⟨_, rfl⟩
  obtain ⟨g1', eg1⟩ : ∃ n, ((A1 \ (A2 ∪ A3)) \ H).card = n := ⟨_, rfl⟩
  obtain ⟨g2', eg2⟩ : ∃ n, ((A2 \ (A1 ∪ A3)) \ H).card = n := ⟨_, rfl⟩
  obtain ⟨g3', eg3⟩ : ∃ n, ((A3 \ (A1 ∪ A2)) \ H).card = n := ⟨_, rfl⟩
  rw [ef1] at s1
  rw [ef2] at s2
  rw [ef3] at s3
  rw [eg1] at t1
  rw [eg2] at t2
  rw [eg3] at t3
  obtain ⟨lam, hlam⟩ : ∃ n, n + p1 + p2 + p3 + 2 * C.M = 3 * C.k :=
    ⟨3 * C.k - p1 - p2 - p3 - 2 * C.M, by omega⟩
  obtain ⟨d1, hd1⟩ : ∃ n, n = lam + 2 * h1 + a2 + a3 - p1 := ⟨_, rfl⟩
  obtain ⟨d2, hd2⟩ : ∃ n, n = lam + 2 * h2 + a1 + a3 - p2 := ⟨_, rfl⟩
  obtain ⟨d3, hd3⟩ : ∃ n, n = lam + 2 * h3 + a1 + a2 - p3 := ⟨_, rfl⟩
  have H1 : d1 ≤ q2 + q3 := by clear s1 s2 s3 t1 t2 t3; omega
  have H2 : d2 ≤ q1 + q3 := by clear s1 s2 s3 t1 t2 t3; omega
  have H3 : d3 ≤ q1 + q2 := by clear s1 s2 s3 t1 t2 t3; omega
  have H4 : d1 + d2 ≤ q1 + q2 + q3 := by clear s1 s2 s3 t1 t2 t3; omega
  have H5 : d1 + d3 ≤ q1 + q2 + q3 := by clear s1 s2 s3 t1 t2 t3; omega
  have H6 : d2 + d3 ≤ q1 + q2 + q3 := by clear s1 s2 s3 t1 t2 t3; omega
  have H7 : d1 + d2 + d3 ≤ q1 + q2 + q3 := by
    have z : d1 = 0 ∨ d2 = 0 ∨ d3 = 0 ∨ d1 + d2 + d3 + p1 + p2 + p3 =
        3 * lam + 2 * (h1 + h2 + h3 + a1 + a2 + a3) := by
      clear s1 s2 s3 t1 t2 t3 H1 H2 H3 H4 H5 H6
      omega
    rcases z with z | z | z | z
    · omega
    · omega
    · omega
    · clear s1 s2 s3 t1 t2 t3 H1 H2 H3 H4 H5 H6 hd1 hd2 hd3
      omega
  obtain ⟨r1, r2, r3, b1, b2, b3, D1, D2, D3⟩ := transport q1 q2 q3 d1 d2 d3 H1 H2 H3 H7
  have E1 : lam + 2 * h1 + a2 + a3 ≤ p1 + d1 := by clear hd2 hd3; omega
  have E2 : lam + 2 * h2 + a1 + a3 ≤ p2 + d2 := by clear hd1 hd3; omega
  have E3 : lam + 2 * h3 + a1 + a2 ≤ p3 + d3 := by clear hd1 hd2; omega
  clear hd1 hd2 hd3 H1 H2 H3 H4 H5 H6 H7
  have la1 : a1 ≤ q1 := by omega
  have la2 : a2 ≤ q2 := by omega
  have la3 : a3 ≤ q3 := by omega
  -- private region `i`, colours `i+1` then `i+2`
  obtain ⟨h12, o12, h13, o13, x1, y1, z1, w1⟩ := private_split q1 a1 r1 la1 b1
  obtain ⟨h23, o23, h21, o21, x2, y2, z2, w2⟩ := private_split q2 a2 r2 la2 b2
  obtain ⟨h31, o31, h32, o32, x3, y3, z3, w3⟩ := private_split q3 a3 r3 la3 b3
  obtain ⟨m1, m2, m3, M1, M2, M3, N1, N2, N3, L1, L2, L3⟩ :=
    marks lam C.M p1 p2 p3 h1 h2 h3 (o21 + o31) (o12 + o32) (o13 + o23) (h21 + h31) (h12 + h32)
      (h13 + h23)
      (by clear s1 s2 s3 t1 t2 t3 E1 E2 E3 D1 D2 D3 c24 c251 c252 c253 c261 c262 c263; omega)
      (by clear s1 s2 s3 t1 t2 t3 E2 E3 D2 D3 c24 c251 c252 c253 c261 c262 c263 hK; omega)
      (by clear s1 s2 s3 t1 t2 t3 E1 E3 D1 D3 c24 c251 c252 c253 c261 c262 c263 hK; omega)
      (by clear s1 s2 s3 t1 t2 t3 E1 E2 D1 D2 c24 c251 c252 c253 c261 c262 c263 hK; omega)
  clear E1 E2 E3 D1 D2 D3 c24 c251 c252 c253 c261 c262 c263 hK
  -- distribute the extra marks of each colour
  obtain ⟨n1, hn1⟩ : ∃ n, h1 + (h21 + h31) + n = m1 := ⟨m1 - (h1 + (h21 + h31)), by omega⟩
  obtain ⟨n2, hn2⟩ : ∃ n, h2 + (h12 + h32) + n = m2 := ⟨m2 - (h2 + (h12 + h32)), by omega⟩
  obtain ⟨n3, hn3⟩ : ∃ n, h3 + (h13 + h23) + n = m3 := ⟨m3 - (h3 + (h13 + h23)), by omega⟩
  obtain ⟨f1, g21, g31, u1, v1, v2, v3⟩ := split3 n1 f1' o21 o31 (by omega)
  obtain ⟨f2, g12, g32, u2, v4, v5, v6⟩ := split3 n2 f2' o12 o32 (by omega)
  obtain ⟨f3, g13, g23, u3, v7, v8, v9⟩ := split3 n3 f3' o13 o23 (by omega)
  -- the unmarked parts
  obtain ⟨k1, ek1⟩ : ∃ n, f1 + n = f1' := ⟨f1' - f1, by omega⟩
  obtain ⟨k2, ek2⟩ : ∃ n, f2 + n = f2' := ⟨f2' - f2, by omega⟩
  obtain ⟨k3, ek3⟩ : ∃ n, f3 + n = f3' := ⟨f3' - f3, by omega⟩
  obtain ⟨b12, eb12⟩ : ∃ n, g12 + n = o12 := ⟨o12 - g12, by omega⟩
  obtain ⟨b13, eb13⟩ : ∃ n, g13 + n = o13 := ⟨o13 - g13, by omega⟩
  obtain ⟨b23, eb23⟩ : ∃ n, g23 + n = o23 := ⟨o23 - g23, by omega⟩
  obtain ⟨b21, eb21⟩ : ∃ n, g21 + n = o21 := ⟨o21 - g21, by omega⟩
  obtain ⟨b31, eb31⟩ : ∃ n, g31 + n = o31 := ⟨o31 - g31, by omega⟩
  obtain ⟨b32, eb32⟩ : ∃ n, g32 + n = o32 := ⟨o32 - g32, by omega⟩
  refine C.blocks (s := 4) (n := 3) (by omega) ![A1, A2, A3, H] (by omega)
    (fun i => by fin_cases i; exacts [g.mA, g.mB, g.mE, hH])
    (fun v => ?_)
    [⟨A2 ∩ A3 ∩ H, {1, 2, 3}, [({1, 2}, h1)]⟩,
     ⟨(A2 ∩ A3) \ H, {1, 2}, [({1, 2}, f1), ({0}, k1)]⟩,
     ⟨A1 ∩ A3 ∩ H, {0, 2, 3}, [({0, 2}, h2)]⟩,
     ⟨(A1 ∩ A3) \ H, {0, 2}, [({0, 2}, f2), ({1}, k2)]⟩,
     ⟨A1 ∩ A2 ∩ H, {0, 1, 3}, [({0, 1}, h3)]⟩,
     ⟨(A1 ∩ A2) \ H, {0, 1}, [({0, 1}, f3), ({2}, k3)]⟩,
     ⟨(A1 \ (A2 ∪ A3)) ∩ H, {0, 3}, [({0, 2}, h12), ({0, 1}, h13)]⟩,
     ⟨(A1 \ (A2 ∪ A3)) \ H, {0},
       [({0, 2}, g12), ({1}, b12), ({0, 1}, g13), ({2}, b13)]⟩,
     ⟨(A2 \ (A1 ∪ A3)) ∩ H, {1, 3}, [({0, 1}, h23), ({1, 2}, h21)]⟩,
     ⟨(A2 \ (A1 ∪ A3)) \ H, {1},
       [({0, 1}, g23), ({2}, b23), ({1, 2}, g21), ({0}, b21)]⟩,
     ⟨(A3 \ (A1 ∪ A2)) ∩ H, {2, 3}, [({1, 2}, h31), ({0, 2}, h32)]⟩,
     ⟨(A3 \ (A1 ∪ A2)) \ H, {2},
       [({1, 2}, g31), ({0}, b31), ({0, 2}, g32), ({1}, b32)]⟩,
     ⟨H \ (A1 ∪ A2 ∪ A3), {3}, [(∅, (H \ (A1 ∪ A2 ∪ A3)).card)]⟩]
    (fun i v hv => ?_) ?_ ?_ ?_ (fun j' => ?_)
  · by_cases a : v ∈ A1
    · by_cases b : v ∈ A2
      · exact ⟨2, fun c => g.e v a b c⟩
      · exact ⟨1, b⟩
    · exact ⟨0, a⟩
  · by_cases a : v ∈ A1 <;> by_cases b : v ∈ A2 <;> by_cases c : v ∈ A3 <;>
      by_cases d : v ∈ H <;>
      (try exact (g.e v a b c).elim) <;>
      revert hv <;> fin_cases i <;> simp [a, b, c, d]
  · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    repeat' apply And.intro
    all_goals
      intro v hv i hi
      simp (config := {failIfUnchanged := false}) only [Finset.mem_union, Finset.mem_inter,
        Finset.mem_sdiff] at hv
      have := g.e v
      fin_cases i <;> first | decide | (exfalso; (try simp at hi); tauto)
  · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true,
      tot_cons, tot_nil]
    clear M1 M2 M3 N1 N2 N3 L1 L2 L3 hn1 hn2 hn3 u1 u2 u3 v1 v2 v3 v4 v5 v6 v7 v8 v9 z1 z2 z3 w1 w2 w3
    repeat' apply And.intro
    all_goals omega
  · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    repeat' apply And.intro
    all_goals decide
  · have T1 : k1 + h2 + f2 + h3 + f3 + h12 + h13 + g12 + g13 + h23 + g23 + b21 + h32 + b31 + g32
        ≤ C.M := by omega
    have T2 : h1 + f1 + k2 + h3 + f3 + h13 + b12 + g13 + h23 + h21 + g23 + g21 + h31 + g31 + b32
        ≤ C.M := by omega
    have T3 : h1 + f1 + h2 + f2 + k3 + h12 + g12 + b13 + b23 + h21 + g21 + h31 + h32 + g31 + g32
        ≤ C.M := by omega
    fin_cases j' <;> simp [ld] <;> omega

end Paper156977
