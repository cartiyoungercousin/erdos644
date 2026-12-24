import Paper156977.Second

/-!
# Lemma 8, the charge, the pivot and the three tests (Sections 4 and 5)
-/

namespace Paper156977

set_option maxHeartbeats 8000000

variable {α : Type*} [DecidableEq α] {C : Ctx α} {B F E G W A : Finset α}

/-- **Lemma 8**, in one orientation. -/
theorem lemma8 (o : Ori C B F E) (r : Reply C B F E G)
    (l1 : 361 * C.k < 1009 * (B ∩ F).card) (l2 : 1009 * (B ∩ F).card < 398 * C.k)
    (i1 : 361 * C.k < 1009 * (B ∩ E).card) (i2 : 1009 * (B ∩ E).card < 398 * C.k)
    (z1 : 199 * C.k < 1009 * (F ∩ E).card)
    (gpos : 1009 * (B ∩ E).card < 162 * C.k + 1009 * (F ∩ E).card) :
    810 * C.k < 1009 * ((B ∩ F).card + (F ∩ E).card + (B ∩ G).card) := by
  by_contra hc
  rw [not_lt] at hc
  have hM1 := C.hM1
  have hM2 := C.hM2
  have hk := C.hk
  have zw := o.zw
  have g := o.g
  obtain ⟨cB, cF, cE⟩ := g.cards
  have hBF := Finset.card_sdiff_add_card_inter B F
  rw [C.hu B g.mA] at hBF
  have hsub : B ∩ G ⊆ B \ F := by
    intro u hu
    rw [Finset.mem_inter] at hu
    exact Finset.mem_sdiff.2 ⟨hu.1, fun h => r.hF u hu.2 hu.1 h⟩
  have hsubc := Finset.card_le_card hsub
  obtain ⟨n, hn⟩ : ∃ n, n = min (B \ F).card (C.M - (B ∩ F).card - (F ∩ E).card) := ⟨_, rfl⟩
  obtain ⟨S, s1, s2, s3⟩ := Finset.exists_subsuperset_card_eq (s := B ∩ G) (t := B \ F)
    (n := n) hsub (by omega) (by omega)
  obtain ⟨A, hA, hav⟩ := C.hav ((B ∩ F) ∪ (F ∩ E) ∪ S) (by
    have u1 := Finset.card_union_le ((B ∩ F) ∪ (F ∩ E)) S
    have u2 := Finset.card_union_le (B ∩ F) (F ∩ E)
    omega)
  have hBFA : ∀ u ∈ A, u ∈ B → u ∈ F → False := fun u hu a b => hav u hu (by simp [a, b])
  have hFEA : ∀ u ∈ A, u ∈ F → u ∈ E → False := fun u hu a b => hav u hu (by simp [a, b])
  have hBGA : ∀ u ∈ A, u ∈ B → u ∈ G → False := fun u hu a b => by
    have : u ∈ S := s1 (by simp [a, b])
    exact hav u hu (by simp [this])
  have gA : Good C B F A := ⟨g.mA, g.mB, hA, fun u a b c => hBFA u c a b⟩
  have cb := card_avoid (W := A) s2 (fun u hu h => hav u hu (by simp [h]))
  have eBA : (B \ F) ∩ A = B ∩ A := by
    ext u
    have := hBFA u
    simp only [Finset.mem_inter, Finset.mem_sdiff]
    tauto
  rw [eBA, s3] at cb
  have eFA : (F \ (B ∪ E)) ∩ A = F ∩ A := by
    ext u
    have := hBFA u
    have := hFEA u
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union]
    tauto
  have ca : (F ∩ A).card ≤ (F \ (B ∪ E)).card := by
    rw [← eFA]; exact Finset.card_le_card Finset.inter_subset_left
  obtain ⟨l, el⟩ : ∃ n, (B ∩ F).card = n := ⟨_, rfl⟩
  obtain ⟨i, ei⟩ : ∃ n, (B ∩ E).card = n := ⟨_, rfl⟩
  obtain ⟨z, ez⟩ : ∃ n, (F ∩ E).card = n := ⟨_, rfl⟩
  obtain ⟨hh, eh⟩ : ∃ n, (B ∩ G).card = n := ⟨_, rfl⟩
  obtain ⟨b1, eb1⟩ : ∃ n, (B ∩ A).card = n := ⟨_, rfl⟩
  obtain ⟨a1, ea1⟩ : ∃ n, (F ∩ A).card = n := ⟨_, rfl⟩
  have hb1 : 1009 * b1 ≤ 162 * C.k + 1009 * z := by omega
  have ha1 : a1 + l + z ≤ C.k := by omega
  rw [el] at l1 l2 hc cF
  rw [ei] at i1 i2 gpos zw cE
  rw [ez] at z1 gpos zw hc cF cE
  rw [eh] at hc
  rw [el] at zw
  have L3 := lemma3 gA (by rw [el]; omega) (by rw [eb1]; omega) (by rw [ea1]; omega)
  rw [el, eb1, ea1] at L3
  have TA := two_arms_lt gA (by rw [el]; omega) (by rw [eb1]; omega) (by rw [ea1]; omega)
  rw [el, eb1, ea1] at TA
  clear hn cb s3 s2 hsubc hBF
  by_cases ha : 685 * C.k < 2018 * a1
  · have hbs : 2018 * b1 ≤ 685 * C.k := by
      by_contra h
      omega
    have hb2 : 1009 * b1 + 523 * C.k < 1009 * (l + a1) := by omega
    clear TA L3
    have hsplit := Finset.card_sdiff_add_card_inter (B ∩ A) E
    have e1 : (B ∩ A) \ E = (B \ (F ∪ E)) ∩ A := by
      ext u
      have := hBFA u
      simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union]
      tauto
    have e2 : (B ∩ A) ∩ E = B ∩ E ∩ A := by
      ext u
      simp only [Finset.mem_inter]
      tauto
    rw [e1, e2, eb1] at hsplit
    obtain ⟨d, ed⟩ : ∃ n, ((B \ (F ∪ E)) ∩ A).card = n := ⟨_, rfl⟩
    obtain ⟨h0, eh0⟩ : ∃ n, (B ∩ E ∩ A).card = n := ⟨_, rfl⟩
    rw [ed, eh0] at hsplit
    obtain ⟨bb, ebb⟩ : ∃ n, ((E \ (B ∪ F)) ∩ A).card = n := ⟨_, rfl⟩
    have lbb : bb ≤ (E \ (B ∪ F)).card := ebb ▸ Finset.card_le_card Finset.inter_subset_left
    refine rowIII g hA hBFA hFEA (hh := h0) (p := i) (q := l) (r := z) (a := a1) (b := bb) (d := d)
      eh0 ei el ez (by rw [eFA, ea1]) ebb ed ?_ ?_ ?_ ?_
    · omega
    · omega
    · omega
    · omega
  · have hbl : 685 * C.k < 2018 * b1 := by omega
    have ha2 : 1009 * a1 + 523 * C.k < 1009 * (l + b1) := by omega
    clear TA L3
    have gG : Good C B F G := ⟨g.mA, g.mB, r.mR, fun u a b c => r.hF u c a b⟩
    have hsplit := Finset.card_sdiff_add_card_inter (F ∩ A) G
    have e1 : (F ∩ A) \ G = (F \ (B ∪ G)) ∩ A := by
      ext u
      have := hBFA u
      simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union]
      tauto
    have e2 : (F ∩ A) ∩ G = F ∩ G ∩ A := by
      ext u
      simp only [Finset.mem_inter]
      tauto
    rw [e1, e2, ea1] at hsplit
    obtain ⟨d, ed⟩ : ∃ n, ((F \ (B ∪ G)) ∩ A).card = n := ⟨_, rfl⟩
    obtain ⟨h0, eh0⟩ : ∃ n, (F ∩ G ∩ A).card = n := ⟨_, rfl⟩
    rw [ed, eh0] at hsplit
    obtain ⟨bg, ebg⟩ : ∃ n, ((G \ (F ∪ B)) ∩ A).card = n := ⟨_, rfl⟩
    have sum := card_four (P := B) (Q := F) (R := G \ (F ∪ B)) (S := ∅) (W := A) (fun u hu => by
      have := hBFA u hu
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.notMem_empty]
      tauto)
    rw [eb1, ea1, ebg, C.hu A hA, Finset.empty_inter, Finset.card_empty] at sum
    have eBA' : (B \ (F ∪ G)) ∩ A = B ∩ A := by
      ext u
      have := hBFA u
      have := hBGA u
      simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union]
      tauto
    have hc1 := r.hc1
    have hc2 := r.hc2
    obtain ⟨c, ec⟩ : ∃ n, (F ∩ G).card = n := ⟨_, rfl⟩
    rw [ei, ec] at hc1
    rw [ec, ei, el] at hc2
    refine rowII gG.swap12 hA (fun u hu a b => hBFA u hu b a) hBGA (hh := h0) (p := c) (q := l)
      (r := hh) (a := b1) (b := bg) (d := d)
      eh0 ec (by rw [Finset.inter_comm]; exact el) eh (by rw [eBA', eb1]) ebg ed ?_ ?_ ?_ ?_ ?_ ?_
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega

/-- **Charge**: five anchors, two blocks. -/
theorem charge (g : Good C B F E) (r : Reply C B F E G) (hW : W ∈ C.H)
    (hX : ∀ u ∈ W, u ∈ B → u ∈ E → False) (hU : ∀ u ∈ W, u ∈ F → u ∉ B → u ∉ E → False)
    (hZ : ∀ u ∈ W, u ∈ F → u ∈ E → u ∈ G → False) {gp : ℕ} (hzg : (F ∩ E ∩ G).card ≤ gp)
    (t1 : (B ∩ F).card + ((E \ (B ∪ F)) ∩ G).card + gp ≤ C.M)
    (t2 : (B ∩ F ∩ W).card + (F ∩ E ∩ W).card + (B ∩ G).card + gp ≤ C.M) :
    2 * C.M < (B ∩ F).card + ((E \ (B ∪ F)) ∩ G).card + 2 * gp + (B ∩ G).card + (B ∩ W).card +
      (F ∩ E ∩ W).card := by
  by_contra hc
  rw [not_lt] at hc
  have dsum : ((B \ (F ∪ E)) ∩ W).card + (B ∩ F ∩ W).card = (B ∩ W).card := by
    have e : B ∩ W = ((B \ (F ∪ E)) ∩ W) ∪ (B ∩ F ∩ W) := by
      ext v
      have := hX v
      simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
      tauto
    rw [e, Finset.card_union_of_disjoint]
    rw [Finset.disjoint_left]
    intro v a b
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union, not_or] at a b
    exact a.1.2.1 b.1.2
  have eBG : (B ∩ E ∩ G).card = (B ∩ G).card := by
    congr 1
    ext u
    have := r.hF u
    have := r.hD u
    simp only [Finset.mem_inter]
    tauto
  have ysum : ((B ∩ F) \ W).card + (B ∩ F ∩ W).card = (B ∩ F).card :=
    Finset.card_sdiff_add_card_inter _ _
  obtain ⟨y, ey⟩ : ∃ n, (B ∩ F).card = n := ⟨_, rfl⟩
  obtain ⟨y0, ey0⟩ : ∃ n, ((B ∩ F) \ W).card = n := ⟨_, rfl⟩
  obtain ⟨yw, eyw⟩ : ∃ n, (B ∩ F ∩ W).card = n := ⟨_, rfl⟩
  obtain ⟨zw, ezw⟩ : ∃ n, (F ∩ E ∩ W).card = n := ⟨_, rfl⟩
  obtain ⟨hh, eh⟩ : ∃ n, (B ∩ G).card = n := ⟨_, rfl⟩
  obtain ⟨a, ea⟩ : ∃ n, ((E \ (B ∪ F)) ∩ G).card = n := ⟨_, rfl⟩
  obtain ⟨zg, ezg⟩ : ∃ n, (F ∩ E ∩ G).card = n := ⟨_, rfl⟩
  obtain ⟨dw, edw⟩ : ∃ n, ((B \ (F ∪ E)) ∩ W).card = n := ⟨_, rfl⟩
  obtain ⟨bw, ebw⟩ : ∃ n, (B ∩ W).card = n := ⟨_, rfl⟩
  rw [edw, eyw, ebw] at dsum
  rw [eh] at eBG
  rw [ey0, eyw, ey] at ysum
  rw [ezg] at hzg
  rw [ey, ea] at t1
  rw [eyw, ezw, eh] at t2
  rw [ey, ea, eh, ebw, ezw] at hc
  obtain ⟨d1, d2, hd, l1, l2⟩ := split2 dw (C.M - (y + zg + a)) (C.M - (hh + yw + zg + zw))
    (by omega)
  refine C.blocks (s := 5) (n := 2) (by omega) ![B, F, E, G, W] (by omega)
    (fun i => by fin_cases i; exacts [g.mA, g.mB, g.mE, r.mR, hW])
    (fun v => ?_)
    [⟨B ∩ E ∩ G, {0, 2, 3}, [({1}, hh)]⟩,
     ⟨(B ∩ E) \ G, {0, 2}, [(∅, ((B ∩ E) \ G).card)]⟩,
     ⟨B ∩ F ∩ W, {0, 1, 4}, [({0, 1}, yw)]⟩,
     ⟨(B ∩ F) \ W, {0, 1}, [({0}, y0)]⟩,
     ⟨F ∩ E ∩ G, {1, 2, 3}, [({0, 1}, zg)]⟩,
     ⟨F ∩ E ∩ W, {1, 2, 4}, [({1}, zw)]⟩,
     ⟨(F ∩ E) \ (G ∪ W), {1, 2}, [(∅, ((F ∩ E) \ (G ∪ W)).card)]⟩,
     ⟨(B \ (F ∪ E)) ∩ W, {0, 4}, [({0}, d1), ({1}, d2)]⟩,
     ⟨(B \ (F ∪ E)) \ W, {0}, [(∅, ((B \ (F ∪ E)) \ W).card)]⟩,
     ⟨F \ (B ∪ E), {1, 3}, [(∅, (F \ (B ∪ E)).card)]⟩,
     ⟨(E \ (B ∪ F)) ∩ G, {2, 3, 4}, [({0}, a)]⟩,
     ⟨(E \ (B ∪ F)) \ G, {2, 4}, [(∅, ((E \ (B ∪ F)) \ G).card)]⟩,
     ⟨(G ∪ W) \ (B ∪ F ∪ E), {3, 4}, [(∅, ((G ∪ W) \ (B ∪ F ∪ E)).card)]⟩]
    (fun i v hv => ?_) ?_ ?_ ?_ (fun j' => ?_)
  · by_cases a : v ∈ B
    · by_cases b : v ∈ F
      · exact ⟨2, fun c => g.e v a b c⟩
      · exact ⟨1, b⟩
    · exact ⟨0, a⟩
  · by_cases a : v ∈ B <;> by_cases b : v ∈ F <;> by_cases c : v ∈ E <;> by_cases d : v ∈ G <;>
      by_cases e : v ∈ W <;>
      (try exact (g.e v a b c).elim) <;> (try exact (r.hF v d a b).elim) <;>
      (try exact (hX v e a c).elim) <;> (try exact (hU v e b a c).elim) <;>
      (try exact (r.hD v d a b c).elim) <;> (try exact (hZ v e b c d).elim) <;>
      revert hv <;> fin_cases i <;> simp [a, b, c, d, e]
  · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    repeat' apply And.intro
    all_goals
      intro v hv i hi
      simp (config := {failIfUnchanged := false}) only [Finset.mem_union, Finset.mem_inter,
        Finset.mem_sdiff] at hv
      have := g.e v
      have := r.hF v
      have := r.hD v
      have := hX v
      have := hU v
      have := hZ v
      fin_cases i <;> first | decide | (exfalso; (try simp at hi); grind)
  · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true,
      tot_cons, tot_nil]
    repeat' apply And.intro
    all_goals omega
  · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    repeat' apply And.intro
    all_goals decide
  · fin_cases j' <;> simp [ld] <;> omega

/-- **Pivot** (18): four anchors, three blocks. -/
theorem pivot (hB : B ∈ C.H) (hE : E ∈ C.H) (hA : A ∈ C.H) (hW : W ∈ C.H)
    (hAX : ∀ u ∈ A, u ∈ B → u ∈ E → False) (hWX : ∀ u ∈ W, u ∈ B → u ∈ E → False) :
    ¬ ((E ∩ A).card + C.k ≤ C.M + (B ∩ E).card + (B ∩ A).card ∧
      (B ∩ A).card + ((A \ (B ∪ E)) ∩ W).card + (E ∩ A ∩ W).card ≤ C.M ∧
      C.k + (E ∩ A).card + ((A \ (B ∪ E)) ∩ W).card + (E ∩ A ∩ W).card ≤ 2 * C.M ∧
      C.k + 2 * (B ∩ A).card + 2 * ((A \ (B ∪ E)) ∩ W).card ≤ 2 * C.M) := by
  rintro ⟨c1, c2, c3, c4⟩
  have bsum := card_priv (A := B) (B := E) (E := A) (fun u a b c => hAX u c a b)
  have esum := card_priv (A := E) (B := B) (E := A) (fun u a b c => hAX u c b a)
  rw [C.hu B hB] at bsum
  rw [C.hu E hE, Finset.inter_comm E B] at esum
  have nsum : ((E ∩ A) \ W).card + (E ∩ A ∩ W).card = (E ∩ A).card :=
    Finset.card_sdiff_add_card_inter _ _
  obtain ⟨x, ex⟩ : ∃ n, (B ∩ E).card = n := ⟨_, rfl⟩
  obtain ⟨m, em⟩ : ∃ n, (B ∩ A).card = n := ⟨_, rfl⟩
  obtain ⟨n, en⟩ : ∃ n, (E ∩ A).card = n := ⟨_, rfl⟩
  obtain ⟨dl, ed⟩ : ∃ n, ((A \ (B ∪ E)) ∩ W).card = n := ⟨_, rfl⟩
  obtain ⟨nu, enu⟩ : ∃ n, (E ∩ A ∩ W).card = n := ⟨_, rfl⟩
  obtain ⟨n0, en0⟩ : ∃ n, ((E ∩ A) \ W).card = n := ⟨_, rfl⟩
  obtain ⟨b1, eb1⟩ : ∃ n, (B \ (E ∪ A)).card = n := ⟨_, rfl⟩
  obtain ⟨e1, ee1⟩ : ∃ n, (E \ (B ∪ A)).card = n := ⟨_, rfl⟩
  rw [eb1, ex, em] at bsum
  rw [ee1, ex, en] at esum
  rw [en0, enu, en] at nsum
  rw [en, ex, em] at c1
  rw [em, ed, enu] at c2
  rw [en, ed, enu] at c3
  rw [em, ed] at c4
  obtain ⟨x2, x13, hx, l1, l2, l3⟩ : ∃ x2 x13 : ℕ, x2 + x13 = x ∧ m + dl + nu + x2 ≤ C.M ∧
      b1 + n + x13 ≤ C.M ∧ (x13 = 0 ∨ m + dl + nu + x2 = C.M) := by
    refine ⟨min x (C.M - (m + dl + nu)), x - min x (C.M - (m + dl + nu)), ?_, ?_, ?_, ?_⟩ <;> omega
  obtain ⟨f2, f3, hf, m2, m3⟩ := split2 (n0 + e1) (C.M - (m + dl + nu + x2))
    (C.M - (m + dl + x13)) (by omega)
  obtain ⟨n2, n3, w2, w3, hn, hw, k2, k3⟩ : ∃ n2 n3 w2 w3 : ℕ, n2 + n3 = n0 ∧ w2 + w3 = e1 ∧
      n2 + w2 = f2 ∧ n3 + w3 = f3 := by
    refine ⟨min f2 n0, n0 - min f2 n0, f2 - min f2 n0, e1 - (f2 - min f2 n0), ?_, ?_, ?_, ?_⟩ <;>
      omega
  have l13 : m + dl + x13 ≤ C.M := by omega
  refine C.blocks (s := 4) (n := 3) (by omega) ![B, E, A, W] (by omega)
    (fun i => by fin_cases i; exacts [hB, hE, hA, hW])
    (fun v => ?_)
    [⟨B ∩ E, {0, 1}, [({1}, x2), ({0, 2}, x13)]⟩,
     ⟨B ∩ A, {0, 2, 3}, [({1, 2}, m)]⟩,
     ⟨B \ (E ∪ A), {0, 3}, [({0}, b1)]⟩,
     ⟨E ∩ A ∩ W, {1, 2, 3}, [({0, 1}, nu)]⟩,
     ⟨(E ∩ A) \ W, {1, 2}, [({0, 1}, n2), ({0, 2}, n3)]⟩,
     ⟨E \ (B ∪ A), {1, 3}, [({1}, w2), ({2}, w3)]⟩,
     ⟨(A \ (B ∪ E)) ∩ W, {2, 3}, [({1, 2}, dl)]⟩,
     ⟨(A \ (B ∪ E)) \ W, {2}, [(∅, ((A \ (B ∪ E)) \ W).card)]⟩,
     ⟨W \ (B ∪ E ∪ A), {3}, [(∅, (W \ (B ∪ E ∪ A)).card)]⟩]
    (fun i v hv => ?_) ?_ ?_ ?_ (fun j' => ?_)
  · by_cases a : v ∈ B
    · by_cases b : v ∈ E
      · exact ⟨2, fun c => hAX v c a b⟩
      · exact ⟨1, b⟩
    · exact ⟨0, a⟩
  · by_cases a : v ∈ B <;> by_cases b : v ∈ E <;> by_cases c : v ∈ A <;> by_cases d : v ∈ W <;>
      (try exact (hAX v c a b).elim) <;> (try exact (hWX v d a b).elim) <;>
      revert hv <;> fin_cases i <;> simp [a, b, c, d]
  · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    repeat' apply And.intro
    all_goals
      intro v hv i hi
      simp (config := {failIfUnchanged := false}) only [Finset.mem_union, Finset.mem_inter,
        Finset.mem_sdiff] at hv
      have := hAX v
      have := hWX v
      fin_cases i <;> first | decide | (exfalso; (try simp at hi); grind)
  · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true,
      tot_cons, tot_nil]
    repeat' apply And.intro
    all_goals omega
  · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    repeat' apply And.intro
    all_goals decide
  · fin_cases j' <;> simp [ld] <;> omega

/-- **One test** of Section 5: the query `X, U`, a cut in `Z` containing the traces of `G` and `A`,
and `lam` exterior points of `A`; then the charge, Lemma 2 and the pivot for its reply `W`. -/
theorem test (g : Good C B F E) (r : Reply C B F E G) (hA : A ∈ C.H)
    (hAX : ∀ u ∈ A, u ∈ B → u ∈ E → False) {lam gp : ℕ} (hgp : (F ∩ E ∩ G).card ≤ gp)
    (hq : (F ∩ E ∩ G).card + (F ∩ E ∩ A).card + (B ∩ E).card + (F \ (B ∪ E)).card + lam ≤ C.M)
    (h16 : C.k + (B ∩ E).card + lam + (B ∩ G).card + gp ≤ 2 * C.M)
    (h16' : (B ∩ F).card + (B ∩ G).card + gp ≤ C.M)
    (ht1 : (B ∩ F).card + ((E \ (B ∪ F)) ∩ G).card + gp ≤ C.M) :
    ∃ W, Good C B E W ∧ ∃ b ew v dl nu : ℕ, (B ∩ W).card = b ∧ (E ∩ W).card = ew + v ∧
      dl ≤ C.k - (B ∩ A).card - (E ∩ A).card - ((F \ (B ∪ E)) ∩ A).card - lam ∧
      nu ≤ v ∧ v + (B ∩ E).card + (F ∩ E).card ≤ C.k ∧ b + (B ∩ E).card ≤ C.k ∧
      (ew = 0 ∨ ew + (B ∩ F).card + C.M ≤ (B ∩ E).card + C.k + lam) ∧
      2 * C.M < (B ∩ F).card + ((E \ (B ∪ F)) ∩ G).card + 2 * gp + (B ∩ G).card + b + ew ∧
      2 * C.M + (B ∩ E).card + b + ew + v ≤ 3 * C.k ∧
      ¬ ((E ∩ A).card + C.k ≤ C.M + (B ∩ E).card + (B ∩ A).card ∧
        (B ∩ A).card + dl + nu ≤ C.M ∧ C.k + (E ∩ A).card + dl + nu ≤ 2 * C.M ∧
        C.k + 2 * (B ∩ A).card + 2 * dl ≤ 2 * C.M) := by
  obtain ⟨cB, cF, cE⟩ := g.cards
  have hsubZ : (F ∩ E ∩ G) ∪ (F ∩ E ∩ A) ⊆ F ∩ E :=
    Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
  have hZc := Finset.card_le_card hsubZ
  have hZu := Finset.card_union_le (F ∩ E ∩ G) (F ∩ E ∩ A)
  obtain ⟨al, hal⟩ : ∃ n, n = min (F ∩ E).card
      (C.M - (B ∩ E).card - (F \ (B ∪ E)).card - lam) := ⟨_, rfl⟩
  obtain ⟨Zq, z1, z2, z3⟩ := Finset.exists_subsuperset_card_eq
    (s := (F ∩ E ∩ G) ∪ (F ∩ E ∩ A)) (t := F ∩ E) (n := al) hsubZ (by omega) (by omega)
  obtain ⟨Lq, q1, q2⟩ := Finset.exists_subset_card_eq (s := A \ (B ∪ F ∪ E))
    (n := min lam (A \ (B ∪ F ∪ E)).card) (Nat.min_le_right _ _)
  obtain ⟨W, hW, hav⟩ := C.hav ((B ∩ E) ∪ (F \ (B ∪ E)) ∪ Zq ∪ Lq) (by
    have u1 := Finset.card_union_le ((B ∩ E) ∪ (F \ (B ∪ E)) ∪ Zq) Lq
    have u2 := Finset.card_union_le ((B ∩ E) ∪ (F \ (B ∪ E))) Zq
    have u3 := Finset.card_union_le (B ∩ E) (F \ (B ∪ E))
    omega)
  have hX : ∀ u ∈ W, u ∈ B → u ∈ E → False := fun u hu a b => hav u hu (by simp [a, b])
  have hU : ∀ u ∈ W, u ∈ F → u ∉ B → u ∉ E → False := fun u hu a b c =>
    hav u hu (by simp [a, b, c])
  have hZq : ∀ u ∈ W, u ∉ Zq := fun u hu h => hav u hu (by simp [h])
  have hZG : ∀ u ∈ W, u ∈ F → u ∈ E → u ∈ G → False := fun u hu a b c =>
    hZq u hu (z1 (by simp [a, b, c]))
  have hZA : ∀ u ∈ W, u ∈ F → u ∈ E → u ∈ A → False := fun u hu a b c =>
    hZq u hu (z1 (by simp [a, b, c]))
  have gW : Good C B E W := ⟨g.mA, g.mE, hW, fun u a b c => hX u c a b⟩
  -- traces of `W`
  have czw : (F ∩ E ∩ W).card + al ≤ (F ∩ E).card := z3 ▸ card_avoid (W := W) z2 hZq
  have cl := card_avoid (W := W) q1 (fun u hu h => hav u hu (by simp [h]))
  rw [q2] at cl
  have eEW : E ∩ W = (F ∩ E ∩ W) ∪ ((E \ (B ∪ F)) ∩ W) := by
    ext u
    have := hX u
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
    tauto
  have cEW : (E ∩ W).card = (F ∩ E ∩ W).card + ((E \ (B ∪ F)) ∩ W).card := by
    rw [eEW, Finset.card_union_of_disjoint]
    rw [Finset.disjoint_left]
    intro v a b
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union, not_or] at a b
    exact b.1.2.2 a.1.1
  have cv : ((E \ (B ∪ F)) ∩ W).card ≤ (E \ (B ∪ F)).card :=
    Finset.card_le_card Finset.inter_subset_left
  have eOW : (A \ (B ∪ E)) ∩ W = (A \ (B ∪ F ∪ E)) ∩ W := by
    ext u
    have := hU u
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
    tauto
  have hext : (A \ (B ∪ F ∪ E)).card + (A ∩ B).card + (A ∩ E).card +
      ((F \ (B ∪ E)) ∩ A).card = C.k := by
    have h1 := card_priv (A := A) (B := B) (E := E) (fun u a b c => hAX u a b c)
    rw [C.hu A hA] at h1
    have h2 := Finset.card_sdiff_add_card_inter (A \ (B ∪ E)) F
    have e1 : (A \ (B ∪ E)) \ F = A \ (B ∪ F ∪ E) := by
      ext u
      simp only [Finset.mem_sdiff, Finset.mem_union]
      tauto
    have e2 : (A \ (B ∪ E)) ∩ F = (F \ (B ∪ E)) ∩ A := by
      ext u
      simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union]
      tauto
    rw [e1, e2] at h2
    omega
  rw [Finset.inter_comm A B, Finset.inter_comm A E] at hext
  have nuv : (E ∩ A ∩ W).card ≤ ((E \ (B ∪ F)) ∩ W).card := by
    apply Finset.card_le_card
    intro u hu
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union, not_or] at hu ⊢
    obtain ⟨⟨hE, hAu⟩, hWu⟩ := hu
    exact ⟨⟨hE, fun h => hAX u hAu h hE, fun h => hZA u hWu h hE hAu⟩, hWu⟩
  have cbw : (B ∩ W).card + (B ∩ E).card ≤ C.k := by
    have h1 := card_avoid (R := B) (S := B ∩ E) (W := W) Finset.inter_subset_left (fun u hu h => by
      rw [Finset.mem_inter] at h
      exact hX u hu h.1 h.2)
    rwa [C.hu B g.mA] at h1
  have yw : (B ∩ F ∩ W).card ≤ (B ∩ F).card := Finset.card_le_card Finset.inter_subset_left
  have ew : (F ∩ E ∩ W).card = 0 ∨ (F ∩ E ∩ W).card + (B ∩ F).card + C.M ≤
      (B ∩ E).card + C.k + lam := by omega
  have ch := charge (W := W) g r hW hX hU hZG hgp ht1 (by omega)
  have tm := two_M_le gW
  have pv := pivot (B := B) (E := E) (A := A) (W := W) g.mA g.mE hA hW hAX hX
  have dlb : ((A \ (B ∪ E)) ∩ W).card ≤
      C.k - (B ∩ A).card - (E ∩ A).card - ((F \ (B ∪ E)) ∩ A).card - lam := by
    rw [eOW]
    omega
  refine ⟨W, gW, (B ∩ W).card, (F ∩ E ∩ W).card, ((E \ (B ∪ F)) ∩ W).card,
    ((A \ (B ∪ E)) ∩ W).card, (E ∩ A ∩ W).card, rfl, cEW, dlb, nuv, ?_, cbw, ew, ch, ?_, pv⟩
  · omega
  · omega

end Paper156977
