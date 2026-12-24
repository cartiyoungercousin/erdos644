import Paper156977.Replies

/-!
# Section 4: the second reply, the three covers (Lemma 6) and Lemma 8
-/

namespace Paper156977

set_option maxHeartbeats 8000000

variable {α : Type*} [DecidableEq α] {C : Ctx α} {B F E G R : Finset α}

/-- the second reply `R` (the paper's `F`), given the first reply `G` -/
structure Reply2 (C : Ctx α) (B F E G R : Finset α) : Prop where
  mR : R ∈ C.H
  hF : ∀ u ∈ R, u ∈ B → u ∈ F → False
  hXG : ∀ u ∈ R, u ∈ B → u ∈ E → u ∈ G → False
  hZG : ∀ u ∈ R, u ∈ F → u ∈ E → u ∈ G → False
  hq : (B ∩ R).card < (B ∩ E).card
  hj : (F ∩ E ∩ R).card + (C.M + (B ∩ E).card) ≤ C.k + 1 + (F ∩ E).card +
    ((B ∩ G).card - (B \ (F ∪ E)).card)
  hp1 : (B ∩ E).card ≤ (F ∩ R).card
  hp2 : (F ∩ R).card + C.M + (B ∩ E).card + (B ∩ F).card ≤ 2 * C.k + 1 +
    ((B ∩ G).card - (B \ (F ∪ E)).card)
  hq2 : 1009 * (B ∩ R).card + 523 * C.k < 1009 * ((B ∩ F).card + (F ∩ R).card)

theorem exists_reply2 (o : Ori C B F E) (hyx : (B ∩ F).card ≤ (B ∩ E).card)
    (r : Reply C B F E G) : ∃ R, Reply2 C B F E G R := by
  have hM1 := C.hM1
  have hM2 := C.hM2
  have hk := C.hk
  have xy := o.xy
  have ylb := o.ylb
  have zle := o.zle
  have zw := o.zw
  have g := o.g
  obtain ⟨cB, cF, cE⟩ := g.cards
  have hh := r.hh
  have hc1 := r.hc1
  have hc2 := r.hc2
  have hh2 := r.hh2
  have hZ := r.hZ
  have eBG : B ∩ G = B ∩ E ∩ G := by
    ext u
    have := r.hF u
    have := r.hD u
    simp only [Finset.mem_inter]
    tauto
  have eZG : F ∩ E ∩ G = F ∩ E ∩ G := rfl
  obtain ⟨x, ex⟩ : ∃ n, (B ∩ E).card = n := ⟨_, rfl⟩
  obtain ⟨y, ey⟩ : ∃ n, (B ∩ F).card = n := ⟨_, rfl⟩
  obtain ⟨z, ez⟩ : ∃ n, (F ∩ E).card = n := ⟨_, rfl⟩
  obtain ⟨pb, epb⟩ : ∃ n, (B \ (F ∪ E)).card = n := ⟨_, rfl⟩
  obtain ⟨h, eh⟩ : ∃ n, (B ∩ G).card = n := ⟨_, rfl⟩
  obtain ⟨c, ec⟩ : ∃ n, (F ∩ G).card = n := ⟨_, rfl⟩
  obtain ⟨zg, ezg⟩ : ∃ n, (F ∩ E ∩ G).card = n := ⟨_, rfl⟩
  rw [ex, ey] at xy ylb zw
  rw [ex, ey, ez] at zle
  rw [ez] at zw
  rw [epb, ey, ex] at cB
  rw [ex, ey] at hyx
  rw [eh, ex] at hh
  rw [ex, ec] at hc1
  rw [ec, ex, ey] at hc2
  rw [eh, ey, ec] at hh2
  rw [ezg, ez, ex] at hZ
  obtain ⟨gp, hgp⟩ : ∃ n, n = C.k + 1 + z - (C.M + x) := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ n, n = h - pb := ⟨_, rfl⟩
  obtain ⟨n1, hn1⟩ : ∃ n, n = max (pb + 1) h := ⟨_, rfl⟩
  have f1 : C.k + 1 ≤ C.M + x := by omega
  have hD : 1009 * h + 1009 * z + 1 ≤ 648 * C.k := by omega
  have l5 := lemma5 o (by rw [ex, ey]; exact hyx)
  rw [ex, ez] at l5
  have g0 : C.M + x ≤ C.k + 1 + z := by omega
  have f2 : 2 * gp + l ≤ z := by
    have : 2 * gp ≤ z := by omega
    have : 2 * gp + (h - pb) ≤ z := by
      rcases le_total h pb with q | q
      · omega
      · have : C.k + 2 + z + h + y ≤ 2 * C.M + x := by omega
        omega
    omega
  have f3 : n1 ≤ x := by omega
  obtain ⟨Xq, a1, a2, a3⟩ := Finset.exists_subsuperset_card_eq (s := B ∩ E ∩ G) (t := B ∩ E)
    (n := n1) Finset.inter_subset_left (by rw [← eBG, eh]; omega) (by omega)
  obtain ⟨Zq, b1, b2, b3⟩ := Finset.exists_subsuperset_card_eq (s := F ∩ E ∩ G) (t := F ∩ E)
    (n := z - gp - l) Finset.inter_subset_left (by rw [ezg]; omega) (by omega)
  obtain ⟨R, hR, hav⟩ := C.hav ((B ∩ F) ∪ Xq ∪ Zq) (by
    have u1 := Finset.card_union_le ((B ∩ F) ∪ Xq) Zq
    have u2 := Finset.card_union_le (B ∩ F) Xq
    omega)
  have hF : ∀ u ∈ R, u ∈ B → u ∈ F → False := fun u hu a b => hav u hu (by simp [a, b])
  have hXG : ∀ u ∈ R, u ∈ B → u ∈ E → u ∈ G → False := fun u hu a b c => by
    have : u ∈ Xq := a1 (by simp [a, b, c])
    exact hav u hu (by simp [this])
  have hZG : ∀ u ∈ R, u ∈ F → u ∈ E → u ∈ G → False := fun u hu a b c => by
    have : u ∈ Zq := b1 (by simp [a, b, c])
    exact hav u hu (by simp [this])
  have cx := card_avoid (W := R) a2 (fun u hu h => hav u hu (by simp [h]))
  have cz := card_avoid (W := R) b2 (fun u hu h => hav u hu (by simp [h]))
  rw [a3, ex] at cx
  rw [b3, ez] at cz
  have eBR : B ∩ R = ((B \ (F ∪ E)) ∩ R) ∪ (B ∩ E ∩ R) := by
    ext u
    have := hF u
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
    tauto
  have eFR : F ∩ R = (F ∩ E ∩ R) ∪ ((F \ (B ∪ E)) ∩ R) := by
    ext u
    have := hF u
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
    tauto
  have cBR : (B ∩ R).card ≤ ((B \ (F ∪ E)) ∩ R).card + (B ∩ E ∩ R).card := by
    rw [eBR]; exact Finset.card_union_le _ _
  have cFR : (F ∩ R).card ≤ (F ∩ E ∩ R).card + ((F \ (B ∪ E)) ∩ R).card := by
    rw [eFR]; exact Finset.card_union_le _ _
  have dr : ((B \ (F ∪ E)) ∩ R).card ≤ pb := epb ▸ Finset.card_le_card Finset.inter_subset_left
  have ur : ((F \ (B ∪ E)) ∩ R).card ≤ (F \ (B ∪ E)).card :=
    Finset.card_le_card Finset.inter_subset_left
  rw [ey, ez] at cF
  have q1 : (B ∩ R).card < x := by omega
  have j1 : (F ∩ E ∩ R).card ≤ gp + l := by omega
  have p2 : (F ∩ R).card + C.M + x + y ≤ 2 * C.k + 1 + l := by omega
  have mm := min_arg o hR hF (by rw [ex]; exact q1) (by rw [ey, ex]; omega) (by omega)
  refine ⟨R, hR, hF, hXG, hZG, by rw [ex]; exact q1, ?_, mm.1, ?_, mm.2⟩
  · rw [ex, ez, eh, epb, ← hl]; omega
  · rw [ex, ey, eh, epb, ← hl]; exact p2

/-! ## the three covers -/

/-- two blocks on the five edges `B, F, E, G, R` -/
theorem cover1 (g : Good C B F E) (r : Reply C B F E G) (s : Reply2 C B F E G R)
    {x y u q iF j zg vg gp a o : ℕ}
    (ex : (B ∩ E).card = x) (ey : (B ∩ F).card = y) (eu : (F \ (B ∪ E)).card = u)
    (eq' : (B ∩ R).card = q) (ei : (B ∩ E ∩ R).card = iF) (ej : (F ∩ E ∩ R).card = j)
    (ezg : (F ∩ E ∩ G).card = zg) (evg : ((E \ (B ∪ F)) ∩ G ∩ R).card = vg)
    (hzg : zg ≤ gp) (hva : vg ≤ a) (hvo : vg ≤ o)
    (t0 : x + u + gp + j ≤ C.M) (t1 : y + vg + gp ≤ C.M) :
    2 * C.M + iF < x + y + u + 2 * gp + j + q + min a o := by
  by_contra hc
  rw [not_lt] at hc
  have dsum : ((B \ (F ∪ E)) ∩ R).card + iF = q := by
    have e : B ∩ R = ((B \ (F ∪ E)) ∩ R) ∪ (B ∩ E ∩ R) := by
      ext v
      have := s.hF v
      simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
      tauto
    rw [← eq', e, Finset.card_union_of_disjoint, ei]
    rw [Finset.disjoint_left]
    intro v a b
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union, not_or] at a b
    exact a.1.2.2 b.1.2
  obtain ⟨dr, edr⟩ : ∃ n, ((B \ (F ∪ E)) ∩ R).card = n := ⟨_, rfl⟩
  have xsum : (B ∩ E ∩ G).card + ((B ∩ E) \ G).card = x := by
    rw [← ex, add_comm]; exact Finset.card_sdiff_add_card_inter _ _
  obtain ⟨x1, ex1⟩ : ∃ n, (B ∩ E ∩ G).card = n := ⟨_, rfl⟩
  obtain ⟨x2, ex2⟩ : ∃ n, ((B ∩ E) \ G).card = n := ⟨_, rfl⟩
  rw [edr] at dsum
  rw [ex1, ex2] at xsum
  obtain ⟨d1, d2, hd, l1, l2⟩ := split2 dr (C.M - (x + u + zg + j)) (C.M - (y + vg + zg)) (by omega)
  refine C.blocks (s := 5) (n := 2) (by omega) ![B, F, E, G, R] (by omega)
    (fun i => by fin_cases i; exacts [g.mA, g.mB, g.mE, r.mR, s.mR])
    (fun v => ?_)
    [⟨B ∩ E ∩ G, {0, 2, 3}, [({0}, x1)]⟩, ⟨(B ∩ E) \ G, {0, 2, 4}, [({0}, x2)]⟩,
     ⟨B ∩ F, {0, 1}, [({1}, y)]⟩, ⟨F ∩ E ∩ G, {1, 2, 3}, [({0, 1}, zg)]⟩,
     ⟨F ∩ E ∩ R, {1, 2, 4}, [({0}, j)]⟩,
     ⟨(F ∩ E) \ (G ∪ R), {1, 2}, [(∅, ((F ∩ E) \ (G ∪ R)).card)]⟩,
     ⟨F \ (B ∪ E), {1, 3, 4}, [({0}, u)]⟩,
     ⟨(B \ (F ∪ E)) ∩ R, {0, 4}, [({0}, d1), ({1}, d2)]⟩,
     ⟨(B \ (F ∪ E)) \ R, {0}, [(∅, ((B \ (F ∪ E)) \ R).card)]⟩,
     ⟨(E \ (B ∪ F)) ∩ G ∩ R, {2, 3, 4}, [({1}, vg)]⟩,
     ⟨((E \ (B ∪ F)) ∩ G) \ R, {2, 3}, [(∅, (((E \ (B ∪ F)) ∩ G) \ R).card)]⟩,
     ⟨(E \ (B ∪ F)) \ G, {2, 4}, [(∅, ((E \ (B ∪ F)) \ G).card)]⟩,
     ⟨(G ∪ R) \ (B ∪ F ∪ E), {3, 4}, [(∅, ((G ∪ R) \ (B ∪ F ∪ E)).card)]⟩]
    (fun i v hv => ?_) ?_ ?_ ?_ (fun j' => ?_)
  · by_cases a : v ∈ B
    · by_cases b : v ∈ F
      · exact ⟨2, fun c => g.e v a b c⟩
      · exact ⟨1, b⟩
    · exact ⟨0, a⟩
  · by_cases a : v ∈ B <;> by_cases b : v ∈ F <;> by_cases c : v ∈ E <;> by_cases d : v ∈ G <;>
      by_cases e : v ∈ R <;>
      (try exact (g.e v a b c).elim) <;> (try exact (r.hF v d a b).elim) <;>
      (try exact (s.hF v e a b).elim) <;> (try exact (r.hD v d a b c).elim) <;>
      (try exact (s.hXG v e a c d).elim) <;> (try exact (s.hZG v e b c d).elim) <;>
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
      have := s.hF v
      have := s.hXG v
      have := s.hZG v
      fin_cases i <;> first | decide | (exfalso; (try simp at hi); grind)
  · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true,
      tot_cons, tot_nil]
    repeat' apply And.intro
    all_goals omega
  · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    repeat' apply And.intro
    all_goals decide
  · fin_cases j' <;> simp [ld] <;> omega

/-- three blocks on `B, F, E, R`: `M < y + i + j + o` -/
theorem cover2 (g : Good C B F E) (s : Reply2 C B F E G R) {x y z u d0 iF j o : ℕ}
    (ex : (B ∩ E).card = x) (ey : (B ∩ F).card = y) (ez : (F ∩ E).card = z)
    (eu : (F \ (B ∪ E)).card = u) (ed : (B \ (F ∪ E)).card = d0)
    (ei : (B ∩ E ∩ R).card = iF) (ej : (F ∩ E ∩ R).card = j)
    (eo : ((E \ (B ∪ F)) ∩ R).card = o)
    (t1 : z + d0 + iF ≤ C.M) (t2 : x + u + j ≤ C.M) : C.M < y + iF + j + o := by
  by_contra hc
  rw [not_lt] at hc
  have xsum : ((B ∩ E) \ R).card + iF = x := by
    rw [← ex, ← ei]; exact Finset.card_sdiff_add_card_inter _ _
  have zsum : ((F ∩ E) \ R).card + j = z := by
    rw [← ez, ← ej]; exact Finset.card_sdiff_add_card_inter _ _
  obtain ⟨x2, ex2⟩ : ∃ n, ((B ∩ E) \ R).card = n := ⟨_, rfl⟩
  obtain ⟨z2, ez2⟩ : ∃ n, ((F ∩ E) \ R).card = n := ⟨_, rfl⟩
  rw [ex2] at xsum
  rw [ez2] at zsum
  refine C.blocks (s := 4) (n := 3) (by omega) ![B, F, E, R] (by omega)
    (fun i => by fin_cases i; exacts [g.mA, g.mB, g.mE, s.mR])
    (fun v => ?_)
    [⟨B ∩ E ∩ R, {0, 2, 3}, [({0, 1, 2}, iF)]⟩, ⟨(B ∩ E) \ R, {0, 2}, [({2}, x2)]⟩,
     ⟨B ∩ F, {0, 1}, [({0}, y)]⟩, ⟨F ∩ E ∩ R, {1, 2, 3}, [({0, 1, 2}, j)]⟩,
     ⟨(F ∩ E) \ R, {1, 2}, [({1}, z2)]⟩, ⟨B \ (F ∪ E), {0, 3}, [({1}, d0)]⟩,
     ⟨F \ (B ∪ E), {1, 3}, [({2}, u)]⟩, ⟨(E \ (B ∪ F)) ∩ R, {2, 3}, [({0}, o)]⟩,
     ⟨(E \ (B ∪ F)) \ R, {2}, [(∅, ((E \ (B ∪ F)) \ R).card)]⟩,
     ⟨R \ (B ∪ F ∪ E), {3}, [(∅, (R \ (B ∪ F ∪ E)).card)]⟩]
    (fun i v hv => ?_) ?_ ?_ ?_ (fun j' => ?_)
  · by_cases a : v ∈ B
    · by_cases b : v ∈ F
      · exact ⟨2, fun c => g.e v a b c⟩
      · exact ⟨1, b⟩
    · exact ⟨0, a⟩
  · by_cases a : v ∈ B <;> by_cases b : v ∈ F <;> by_cases c : v ∈ E <;>
      by_cases e : v ∈ R <;>
      (try exact (g.e v a b c).elim) <;> (try exact (s.hF v e a b).elim) <;>
      revert hv <;> fin_cases i <;> simp [a, b, c, e]
  · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    repeat' apply And.intro
    all_goals
      intro v hv i hi
      simp (config := {failIfUnchanged := false}) only [Finset.mem_union, Finset.mem_inter,
        Finset.mem_sdiff] at hv
      have := g.e v
      have := s.hF v
      fin_cases i <;> first | decide | (exfalso; (try simp at hi); grind)
  · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true,
      tot_cons, tot_nil]
    repeat' apply And.intro
    all_goals omega
  · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    repeat' apply And.intro
    all_goals decide
  · fin_cases j' <;> simp [ld] <;> omega

/-- the third cover: three blocks on `B, F, E, R` -/
theorem cover3 (g : Good C B F E) (s : Reply2 C B F E G R) {x y z u q iF j o : ℕ}
    (ex : (B ∩ E).card = x) (ey : (B ∩ F).card = y) (ez : (F ∩ E).card = z)
    (eu : (F \ (B ∪ E)).card = u) (eq' : (B ∩ R).card = q)
    (ei : (B ∩ E ∩ R).card = iF) (ej : (F ∩ E ∩ R).card = j)
    (eo : ((E \ (B ∪ F)) ∩ R).card = o)
    (t1 : y + o + j ≤ C.M) (t2 : z + q ≤ C.M) (t3 : x + u + j ≤ C.M)
    (s1 : C.k + x + q + j ≤ 2 * C.M) (s2 : 2 * C.k + iF + 2 * j + o ≤ 3 * C.M) : False := by
  have dsum : ((B \ (F ∪ E)) ∩ R).card + iF = q := by
    have e : B ∩ R = ((B \ (F ∪ E)) ∩ R) ∪ (B ∩ E ∩ R) := by
      ext v
      have := s.hF v
      simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
      tauto
    rw [← eq', e, Finset.card_union_of_disjoint, ei]
    rw [Finset.disjoint_left]
    intro v a b
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union, not_or] at a b
    exact a.1.2.2 b.1.2
  have xsum : ((B ∩ E) \ R).card + iF = x := by
    rw [← ex, ← ei]; exact Finset.card_sdiff_add_card_inter _ _
  have zsum : ((F ∩ E) \ R).card + j = z := by
    rw [← ez, ← ej]; exact Finset.card_sdiff_add_card_inter _ _
  have esum : ((B \ (F ∪ E)) \ R).card + ((B \ (F ∪ E)) ∩ R).card + x + y = C.k := by
    have h1 := Finset.card_sdiff_add_card_inter (B \ (F ∪ E)) R
    have h2 := g.cards.1
    omega
  obtain ⟨dr, edr⟩ : ∃ n, ((B \ (F ∪ E)) ∩ R).card = n := ⟨_, rfl⟩
  obtain ⟨e, ee⟩ : ∃ n, ((B \ (F ∪ E)) \ R).card = n := ⟨_, rfl⟩
  obtain ⟨x2, ex2⟩ : ∃ n, ((B ∩ E) \ R).card = n := ⟨_, rfl⟩
  obtain ⟨z2, ez2⟩ : ∃ n, ((F ∩ E) \ R).card = n := ⟨_, rfl⟩
  rw [edr] at dsum
  rw [ex2] at xsum
  rw [ez2] at zsum
  rw [ee, edr] at esum
  have usum : u + y + z = C.k := by
    have := g.cards.2.1
    rw [eu, ey, ez] at this
    exact this
  obtain ⟨y1, y2, hy, l1, l2⟩ := split2 y (C.M - (z + q)) (C.M - (x + u + j)) (by omega)
  obtain ⟨e0, e1, e2, he, m0, m1, m2⟩ := split3 e (C.M - (y + o + j)) (C.M - (z + q + y1))
    (C.M - (x + u + j + y2)) (by omega)
  refine C.blocks (s := 4) (n := 3) (by omega) ![B, F, E, R] (by omega)
    (fun i => by fin_cases i; exacts [g.mA, g.mB, g.mE, s.mR])
    (fun v => ?_)
    [⟨B ∩ E ∩ R, {0, 2, 3}, [({1, 2}, iF)]⟩, ⟨(B ∩ E) \ R, {0, 2}, [({2}, x2)]⟩,
     ⟨B ∩ F, {0, 1}, [({0, 1}, y1), ({0, 2}, y2)]⟩, ⟨F ∩ E ∩ R, {1, 2, 3}, [({0, 1, 2}, j)]⟩,
     ⟨(F ∩ E) \ R, {1, 2}, [({1}, z2)]⟩, ⟨(B \ (F ∪ E)) ∩ R, {0, 3}, [({1}, dr)]⟩,
     ⟨(B \ (F ∪ E)) \ R, {0}, [({0}, e0), ({1}, e1), ({2}, e2)]⟩,
     ⟨F \ (B ∪ E), {1, 3}, [({2}, u)]⟩, ⟨(E \ (B ∪ F)) ∩ R, {2, 3}, [({0}, o)]⟩,
     ⟨(E \ (B ∪ F)) \ R, {2}, [(∅, ((E \ (B ∪ F)) \ R).card)]⟩,
     ⟨R \ (B ∪ F ∪ E), {3}, [(∅, (R \ (B ∪ F ∪ E)).card)]⟩]
    (fun i v hv => ?_) ?_ ?_ ?_ (fun j' => ?_)
  · by_cases a : v ∈ B
    · by_cases b : v ∈ F
      · exact ⟨2, fun c => g.e v a b c⟩
      · exact ⟨1, b⟩
    · exact ⟨0, a⟩
  · by_cases a : v ∈ B <;> by_cases b : v ∈ F <;> by_cases c : v ∈ E <;>
      by_cases e : v ∈ R <;>
      (try exact (g.e v a b c).elim) <;> (try exact (s.hF v e a b).elim) <;>
      revert hv <;> fin_cases i <;> simp [a, b, c, e]
  · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    repeat' apply And.intro
    all_goals
      intro v hv i hi
      simp (config := {failIfUnchanged := false}) only [Finset.mem_union, Finset.mem_inter,
        Finset.mem_sdiff] at hv
      have := g.e v
      have := s.hF v
      fin_cases i <;> first | decide | (exfalso; (try simp at hi); grind)
  · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true,
      tot_cons, tot_nil]
    repeat' apply And.intro
    all_goals omega
  · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    repeat' apply And.intro
    all_goals decide
  · fin_cases j' <;> simp [ld] <;> omega

end Paper156977
