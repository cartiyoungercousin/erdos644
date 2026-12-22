import Cert087.Closure

/-!
# Cells of a pencil and a fourth member, and the three closures

`E, F, G` have empty common intersection; `K` is a fourth set.  All have `k` points.
Cells: `0 = E∩F`, `1 = E∩G`, `2 = F∩G`, `3, 4, 5` = the private parts.
-/

namespace Cert087
open Erdos644

variable {α : Type*} [DecidableEq α]

def cell (E F G : Finset α) : ℕ → Finset α
  | 0 => E ∩ F
  | 1 => E ∩ G
  | 2 => F ∩ G
  | 3 => E \ (F ∪ G)
  | 4 => F \ (E ∪ G)
  | 5 => G \ (E ∪ F)
  | _ => ∅

/-- the ten counts `(x, y, z, |K∩cell 0|, ..., |K∩cell 5|, |K outside|)` -/
def cnt (E F G K : Finset α) (i : ℕ) : ℤ :=
  ([((E ∩ F).card : ℤ), (E ∩ G).card, (F ∩ G).card, (K ∩ cell E F G 0).card, (K ∩ cell E F G 1).card,
    (K ∩ cell E F G 2).card, (K ∩ cell E F G 3).card, (K ∩ cell E F G 4).card, (K ∩ cell E F G 5).card,
    (K \ (E ∪ F ∪ G)).card] : List ℤ).getD i 0

/-- membership mask -/
def mB (a b c d : Bool) : ℕ :=
  (if a then 1 else 0) ||| (if b then 2 else 0) ||| (if c then 4 else 0) ||| (if d then 8 else 0)

def mask (E F G K : Finset α) (x : α) : ℕ :=
  mB (decide (x ∈ E)) (decide (x ∈ F)) (decide (x ∈ G)) (decide (x ∈ K))

lemma part3 (P A B : Finset α) (h : ∀ x, x ∈ P → x ∈ A → x ∈ B → False) :
    P.card = (P ∩ A).card + (P ∩ B).card + (P \ (A ∪ B)).card := by
  have h1 := Finset.card_sdiff_add_card_inter P A
  have h2 := Finset.card_sdiff_add_card_inter (P \ A) B
  have e1 : (P \ A) ∩ B = P ∩ B := by
    ext x; simp only [Finset.mem_inter, Finset.mem_sdiff]
    exact ⟨fun ⟨⟨a, _⟩, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨⟨a, fun c => h x a c b⟩, b⟩⟩
  have e2 : (P \ A) \ B = P \ (A ∪ B) := by
    ext x; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
  rw [e1, e2] at h2; omega

structure Quad (E F G K : Finset α) (k : ℕ) : Prop where
  good : ∀ x, x ∈ E → x ∈ F → x ∈ G → False
  cE : E.card = k
  cF : F.card = k
  cG : G.card = k
  cK : K.card = k

variable {E F G K : Finset α} {k : ℕ}

lemma ev_size (q : Quad E F G K k) (c : ℕ) :
    ev (cnt E F G K) k (size c) = ((cell E F G c).card : ℤ) := by
  have h3 := part3 E F G (fun x a b c => q.good x a b c)
  have h4 := part3 F E G (fun x a b c => q.good x b a c)
  have h5 := part3 G E F (fun x a b c => q.good x b c a)
  rw [Finset.inter_comm F E] at h4
  rw [Finset.inter_comm G E, Finset.inter_comm G F] at h5
  rw [q.cE] at h3; rw [q.cF] at h4; rw [q.cG] at h5
  match c with
  | 0 => simp [size, var, ev, evl, List.range, List.range.loop, cnt, cell]
  | 1 => simp [size, var, ev, evl, List.range, List.range.loop, cnt, cell]
  | 2 => simp [size, var, ev, evl, List.range, List.range.loop, cnt, cell]
  | 3 => simp [size, ev, evl, cnt, cell]; omega
  | 4 => simp [size, ev, evl, cnt, cell]; omega
  | 5 => simp [size, ev, evl, cnt, cell]; omega
  | n + 6 => simp [size, ev_zero, cell]

lemma ev_kv {c : ℕ} (hc : c < 6) : ev (cnt E F G K) k (kv c) = ((K ∩ cell E F G c).card : ℤ) := by
  have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [kv, var, ev, evl, List.range, List.range.loop, cnt]

lemma ev_kv6 : ev (cnt E F G K) k (kv 6) = ((K \ (E ∪ F ∪ G)).card : ℤ) := by
  simp [kv, var, ev, evl, List.range, List.range.loop, cnt]

/-- the traces of `K` on the three members, and its total -/
lemma traces (q : Quad E F G K k) :
    (K ∩ E).card = (K ∩ cell E F G 0).card + (K ∩ cell E F G 1).card + (K ∩ cell E F G 3).card ∧
    (K ∩ F).card = (K ∩ cell E F G 0).card + (K ∩ cell E F G 2).card + (K ∩ cell E F G 4).card ∧
    (K ∩ G).card = (K ∩ cell E F G 1).card + (K ∩ cell E F G 2).card + (K ∩ cell E F G 5).card ∧
    k = (K ∩ cell E F G 0).card + (K ∩ cell E F G 1).card + (K ∩ cell E F G 2).card +
      (K ∩ cell E F G 3).card + (K ∩ cell E F G 4).card + (K ∩ cell E F G 5).card +
      (K \ (E ∪ F ∪ G)).card := by
  have g := q.good
  have h1 := part3 (K ∩ E) F G (fun x a b c => g x (Finset.mem_inter.1 a).2 b c)
  have h2 := part3 (K ∩ F) E G (fun x a b c => g x b (Finset.mem_inter.1 a).2 c)
  have h3 := part3 (K ∩ G) E F (fun x a b c => g x b c (Finset.mem_inter.1 a).2)
  have a1 := Finset.card_sdiff_add_card_inter K E
  have a2 := Finset.card_sdiff_add_card_inter (K \ E) F
  have a3 := Finset.card_sdiff_add_card_inter ((K \ E) \ F) G
  rw [q.cK] at a1
  have e1 : K ∩ E ∩ F = K ∩ cell E F G 0 := by ext x; simp [cell]
  have e2 : K ∩ E ∩ G = K ∩ cell E F G 1 := by ext x; simp [cell]
  have e3 : (K ∩ E) \ (F ∪ G) = K ∩ cell E F G 3 := by ext x; simp [cell, and_assoc]
  have f1 : K ∩ F ∩ E = K ∩ cell E F G 0 := by ext x; simp [cell]; tauto
  have f2 : K ∩ F ∩ G = K ∩ cell E F G 2 := by ext x; simp [cell]
  have f3 : (K ∩ F) \ (E ∪ G) = K ∩ cell E F G 4 := by ext x; simp [cell, and_assoc]
  have g1 : K ∩ G ∩ E = K ∩ cell E F G 1 := by ext x; simp [cell]; tauto
  have g2 : K ∩ G ∩ F = K ∩ cell E F G 2 := by ext x; simp [cell]; tauto
  have g3 : (K ∩ G) \ (E ∪ F) = K ∩ cell E F G 5 := by ext x; simp [cell, and_assoc]
  have c1 : (K \ E) ∩ F = (K ∩ cell E F G 2) ∪ (K ∩ cell E F G 4) := by
    ext x; have := g x; simp [cell]; tauto
  have c2 : ((K \ E) \ F) ∩ G = K ∩ cell E F G 5 := by ext x; simp [cell]; tauto
  have c3 : ((K \ E) \ F) \ G = K \ (E ∪ F ∪ G) := by ext x; simp; tauto
  have c4 : ((K ∩ cell E F G 2) ∪ (K ∩ cell E F G 4)).card =
      (K ∩ cell E F G 2).card + (K ∩ cell E F G 4).card := by
    apply Finset.card_union_of_disjoint
    rw [Finset.disjoint_left]; intro x; simp [cell]; tauto
  rw [e1, e2, e3] at h1; rw [f1, f2, f3] at h2; rw [g1, g2, g3] at h3
  rw [c1, c4] at a2; rw [c2, c3] at a3
  refine ⟨h1, h2, h3, ?_⟩
  omega

/-! ## regions -/

omit [DecidableEq α] in
lemma sub_card {W A : Finset α} {mk : α → ℕ} {m : ℕ} (h : ∀ x, mk x = m → x ∈ A) :
    ((W.filter (fun x => mk x = m)).card : ℤ) ≤ (A.card : ℤ) := by
  exact_mod_cast Finset.card_le_card (fun x hx => h x (Finset.mem_filter.1 hx).2)

lemma mB_K : ∀ c ∈ List.range 6, ∀ a b g d : Bool, mB a b g d = mem c ||| 8 → d = true ∧ mB a b g false = mem c := by
  decide +kernel
lemma mB_nK : ∀ c ∈ List.range 6, ∀ a b g d : Bool, mB a b g d = mem c → d = false := by decide +kernel
lemma mB_8 : ∀ a b g d : Bool, mB a b g d = 8 → d = true ∧ a = false ∧ b = false ∧ g = false := by decide +kernel
lemma mB_cell : ∀ a b g : Bool, (mB a b g false = 3 → a && b) ∧ (mB a b g false = 5 → a && g) ∧
    (mB a b g false = 6 → b && g) ∧ (mB a b g false = 1 → a && !b && !g) ∧ (mB a b g false = 2 → b && !a && !g) ∧
    (mB a b g false = 4 → g && !a && !b) := by decide +kernel
lemma mB_split : ∀ a b g d : Bool, ¬(a && b && g) → mB a b g d ≠ 0 →
    mB a b g d = 8 ∨ ∃ c ∈ List.range 6, mB a b g d = mem c ||| 8 ∨ mB a b g d = mem c := by decide +kernel

lemma mem_cell {c : ℕ} (hc : c < 6) {x : α}
    (h : mB (decide (x ∈ E)) (decide (x ∈ F)) (decide (x ∈ G)) false = mem c) : x ∈ cell E F G c := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := mB_cell (decide (x ∈ E)) (decide (x ∈ F)) (decide (x ∈ G))
  have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl
  · have := h0 h; simp at this; simp [cell, this]
  · have := h1 h; simp at this; simp [cell, this]
  · have := h2 h; simp at this; simp [cell, this]
  · have := h3 h; simp at this; simp [cell, this]
  · have := h4 h; simp at this; simp [cell, this]
  · have := h5 h; simp at this; simp [cell, this]

lemma region_card (q : Quad E F G K k) (W : Finset α) (sl : ℕ) : ∀ r ∈ regions sl,
    ((W.filter (fun x => mask E F G K x = r.m)).card : ℤ) ≤ ev (cnt E F G K) k r.mass := by
  intro r hr
  rcases List.mem_append.1 hr with hr | hr
  · obtain ⟨c, hc, hr⟩ := List.mem_flatMap.1 hr
    have hc6 : c < 6 := List.mem_range.1 hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · show _ ≤ ev _ _ (kv c)
      rw [ev_kv hc6]
      refine sub_card (fun x hx => ?_)
      obtain ⟨h1, h2⟩ := mB_K c hc _ _ _ _ hx
      exact Finset.mem_inter.2 ⟨of_decide_eq_true h1, mem_cell hc6 h2⟩
    · show _ ≤ ev _ _ ((size c).sub (kv c))
      rw [ev_sub, ev_kv hc6, ev_size q]
      have e := Finset.card_sdiff_add_card_inter (cell E F G c) K
      rw [Finset.inter_comm] at e
      have e' : ((cell E F G c).card : ℤ) - (K ∩ cell E F G c).card = ((cell E F G c \ K).card : ℤ) := by omega
      rw [e']
      refine sub_card (fun x hx => ?_)
      have h1 := mB_nK c hc _ _ _ _ hx
      have hx' : mB (decide (x ∈ E)) (decide (x ∈ F)) (decide (x ∈ G)) (decide (x ∈ K)) = mem c := hx
      rw [h1] at hx'
      exact Finset.mem_sdiff.2 ⟨mem_cell hc6 hx', of_decide_eq_false h1⟩
  · rw [List.mem_singleton.1 hr]
    show _ ≤ ev _ _ (kv 6)
    rw [ev_kv6]
    refine sub_card (fun x hx => ?_)
    obtain ⟨h1, h2, h3, h4⟩ := mB_8 _ _ _ _ hx
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at h1 h2 h3 h4
    simp [h1, h2, h3, h4]

/-- every point of the four sets lies in a region, which is `present` when the sealed cells miss `K` -/
lemma region_all (q : Quad E F G K k) {sl : ℕ} (hs : ∀ c, sealedB sl c = true → K ∩ cell E F G c = ∅)
    (x : α) (hx : mask E F G K x ≠ 0) : ∃ r ∈ regions sl, r.present = true ∧ r.m = mask E F G K x := by
  have h3 : ¬((decide (x ∈ E)) && (decide (x ∈ F)) && (decide (x ∈ G))) := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact fun h => q.good x h.1.1 h.1.2 h.2
  rcases mB_split _ _ _ (decide (x ∈ K)) h3 hx with h | ⟨c, hc, h | h⟩
  · exact ⟨⟨8, kv 6, true⟩, List.mem_append_right _ (by simp), rfl, h.symm⟩
  · refine ⟨⟨mem c ||| 8, kv c, !sealedB sl c⟩, List.mem_append_left _ (List.mem_flatMap.2 ⟨c, hc, by simp⟩),
      ?_, h.symm⟩
    have hc6 : c < 6 := List.mem_range.1 hc
    obtain ⟨h1, h2⟩ := mB_K c hc _ _ _ _ h
    have hm : x ∈ K ∩ cell E F G c := Finset.mem_inter.2 ⟨of_decide_eq_true h1, mem_cell hc6 h2⟩
    cases hb : sealedB sl c with
    | false => rfl
    | true => rw [hs c hb] at hm; simp at hm
  · exact ⟨⟨mem c, (size c).sub (kv c), true⟩, List.mem_append_left _ (List.mem_flatMap.2 ⟨c, hc, by simp⟩),
      rfl, h.symm⟩

lemma mask_mem {x : α} (h : mask E F G K x ≠ 0) : x ∈ E ∪ F ∪ G ∪ K := by
  by_contra hc
  simp only [Finset.mem_union, not_or] at hc
  apply h
  simp [mask, mB, hc]

lemma regions_len (sl : ℕ) : (regions sl).length = 13 := rfl

lemma mB_full : ∀ a b c d a' b' c' d' : Bool, (a || a') → (b || b') → (c || c') → (d || d') →
    mB a b c d ||| mB a' b' c' d' = 15 := by decide +kernel

/-! ## closure Q: keep `E, F, G, K` and make three requests -/

theorem closeQ {H : Finset (Finset α)} (hprop : HasPropertyAtMost H 7 2) {T : ℕ} (hτ : ¬ CoverableBy H T)
    (hT : 87 * (k:ℤ) + 5200 ≤ 100 * (T:ℤ)) (hE : E ∈ H) (hF : F ∈ H) (hG : G ∈ H) (hK : K ∈ H)
    (q : Quad E F G K k) {sl : ℕ} (hs : ∀ c, sealedB sl c = true → K ∩ cell E F G c = ∅)
    (l : List (Class × List ℕ)) (hl : PatOK (cnt E F G K) k (strat sl 0) l) : False := by
  refine closure (cnt E F G K) k hprop hτ hT (strat sl 0) (Or.inl rfl)
    (by show 15 ≠ 0; decide) (by show 13 * 2 ^ 2 ≤ 52; decide)
    {E, F, G, K} ?_ ⟨E, by simp⟩ ?_ (mask E F G K) (E ∪ F ∪ G ∪ K) (fun x => mask_mem) ?_
    (fun r hr _ => region_card q _ sl r hr) (region_all q hs) l hl
  · intro A hA; simp only [Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl | rfl <;> assumption
  · exact Nat.add_le_add_right Finset.card_le_four 3
  · intro x y h
    have h1 := h E (by simp); have h2 := h F (by simp); have h3 := h G (by simp); have h4 := h K (by simp)
    exact mB_full _ _ _ _ _ _ _ _ (by simpa using h1) (by simpa using h2) (by simpa using h3) (by simpa using h4)

/-! ## closure S: keep `E, F, G` and make four requests -/

lemma mB_S : ∀ a b g : Bool, ¬(a && b && g) → mB a b g false ≠ 0 →
    ∃ c ∈ List.range 6, mB a b g false = mem c := by decide +kernel
lemma mB_fullS : ∀ a b c a' b' c' : Bool, (a || a') → (b || b') → (c || c') →
    mB a b c false ||| mB a' b' c' false = 7 := by decide +kernel

theorem closeS {H : Finset (Finset α)} (hprop : HasPropertyAtMost H 7 2) {T : ℕ} (hτ : ¬ CoverableBy H T)
    (hT : 87 * (k:ℤ) + 5200 ≤ 100 * (T:ℤ)) (hE : E ∈ H) (hF : F ∈ H) (hG : G ∈ H)
    (q : Quad E F G K k) (l : List (Class × List ℕ)) (hl : PatOK (cnt E F G K) k stratS l) : False := by
  have big : ∀ x, mask E F G ∅ x = mB (decide (x ∈ E)) (decide (x ∈ F)) (decide (x ∈ G)) false := by
    intro x; simp [mask]
  refine closure (cnt E F G K) k hprop hτ hT stratS (Or.inr rfl) (by decide) (by decide)
    {E, F, G} ?_ ⟨E, by simp⟩ ?_ (mask E F G ∅) (E ∪ F ∪ G ∪ ∅) (fun x => mask_mem) ?_ ?_ ?_ l hl
  · intro A hA; simp only [Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl <;> assumption
  · exact Nat.add_le_add_right Finset.card_le_three 4
  · intro x y h
    have h1 := h E (by simp); have h2 := h F (by simp); have h3 := h G (by simp)
    rw [big, big]
    exact mB_fullS _ _ _ _ _ _ (by simpa using h1) (by simpa using h2) (by simpa using h3)
  · intro r hr _
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hr
    show _ ≤ ev _ _ (size c)
    rw [ev_size q]
    exact sub_card (fun x hx => mem_cell (List.mem_range.1 hc) (by rw [← big]; exact hx))
  · intro x hx
    rw [big] at hx ⊢
    obtain ⟨c, hc, h⟩ := mB_S _ _ _ (by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact fun h => q.good x h.1.1 h.1.2 h.2) hx
    exact ⟨_, List.mem_map.2 ⟨c, hc, rfl⟩, rfl, h.symm⟩

/-! ## closure T_c: keep the two anchor members through a sealed cell, and `K` -/

omit [DecidableEq α] in
lemma list_cover (mk : α → ℕ) (W : Finset α) : ∀ (L : List Class) (C : Finset α), C ⊆ W →
    (∀ x ∈ C, ∃ r ∈ L, r.m = mk x) →
    (C.card : ℤ) ≤ (L.map (fun r => ((W.filter (fun x => mk x = r.m)).card : ℤ))).sum
  | [], C, _, h => by
    have : C = ∅ := Finset.eq_empty_of_forall_notMem (fun x hx => by obtain ⟨r, hr, _⟩ := h x hx; simp at hr)
    simp [this]
  | a :: L, C, hC, h => by
    have ih := list_cover mk W L (C.filter (fun x => ¬ mk x = a.m)) ((Finset.filter_subset _ _).trans hC) (by
      intro x hx
      obtain ⟨hx, hne⟩ := Finset.mem_filter.1 hx
      obtain ⟨r, hr, e⟩ := h x hx
      rcases List.mem_cons.1 hr with rfl | hr
      · exact absurd e.symm hne
      · exact ⟨r, hr, e⟩)
    have h1 := Finset.card_filter_add_card_filter_not (s := C) (fun x => mk x = a.m)
    have h2 : (C.filter (fun x => mk x = a.m)).card ≤ (W.filter (fun x => mk x = a.m)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ hC)
    simp only [List.map_cons, List.sum_cons]
    omega

lemma sum_le_list (f g : Class → ℤ) : ∀ L : List Class, (∀ r ∈ L, f r ≤ g r) → (L.map f).sum ≤ (L.map g).sum
  | [], _ => le_rfl
  | a :: L, h => by
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a List.mem_cons_self) (sum_le_list f g L (fun r hr => h r (List.mem_cons_of_mem _ hr)))

lemma group_card (q : Quad E F G K k) {sl : ℕ} (hs : ∀ c, sealedB sl c = true → K ∩ cell E F G c = ∅)
    (keep mm : ℕ) (hmm : mm ≠ 0) :
    (((E ∪ F ∪ G ∪ K).filter (fun x => mask E F G K x &&& keep = mm)).card : ℤ) ≤
      ev (cnt E F G K) k (groupMass sl keep mm) := by
  have h1 := list_cover (mask E F G K) (E ∪ F ∪ G ∪ K) ((regions sl).filter (fun r => r.m &&& keep == mm))
    ((E ∪ F ∪ G ∪ K).filter (fun x => mask E F G K x &&& keep = mm)) (Finset.filter_subset _ _) (by
      intro x hx
      have hx := (Finset.mem_filter.1 hx).2
      have : mask E F G K x ≠ 0 := by
        intro h0; rw [h0, Nat.zero_and] at hx; exact hmm hx.symm
      obtain ⟨r, hr, _, e⟩ := region_all q hs x this
      exact ⟨r, List.mem_filter.2 ⟨hr, by rw [e]; simpa using hx⟩, e⟩)
  refine h1.trans ?_
  unfold groupMass
  rw [ev_sum, List.map_map]
  exact sum_le_list _ _ _ (fun r hr => region_card q _ sl r (List.mem_filter.1 hr).1)

def edgeOf (E F G : Finset α) : ℕ → Finset α
  | 1 => E
  | 2 => F
  | _ => G

lemma mB_T : ∀ c ∈ List.range 3, ∀ a b g d : Bool,
    let keep := edge1 c ||| edge2 c ||| 8
    mB a b g d &&& keep ≠ 0 → mB a b g d &&& keep ≠ keep →
    mB a b g d &&& keep ∈ [edge1 c ||| edge2 c, edge1 c ||| 8, edge2 c ||| 8, edge1 c, edge2 c, 8] := by
  decide +kernel

/-- membership bit of an edge -/
lemma mB_fullT : ∀ a b c d a' b' c' d' : Bool,
    ((a || a') → (b || b') → (d || d') → (mB a b c d &&& 11) ||| (mB a' b' c' d' &&& 11) = 11) ∧
    ((a || a') → (c || c') → (d || d') → (mB a b c d &&& 13) ||| (mB a' b' c' d' &&& 13) = 13) ∧
    ((b || b') → (c || c') → (d || d') → (mB a b c d &&& 14) ||| (mB a' b' c' d' &&& 14) = 14) := by
  decide +kernel

lemma mB_coreT : ∀ a b c d : Bool, (mB a b c d &&& 11 = 11 → a && b && d) ∧ (mB a b c d &&& 13 = 13 → a && c && d) ∧
    (mB a b c d &&& 14 = 14 → b && c && d) := by decide +kernel

theorem closeT {H : Finset (Finset α)} (hprop : HasPropertyAtMost H 7 2) {T : ℕ} (hτ : ¬ CoverableBy H T)
    (hT : 87 * (k:ℤ) + 5200 ≤ 100 * (T:ℤ)) (hE : E ∈ H) (hF : F ∈ H) (hG : G ∈ H) (hK : K ∈ H)
    (q : Quad E F G K k) {sl : ℕ} (hs : ∀ c, sealedB sl c = true → K ∩ cell E F G c = ∅)
    {c : ℕ} (hc : c < 3) (hsc : sealedB sl c = true)
    (l : List (Class × List ℕ)) (hl : PatOK (cnt E F G K) k (stratT sl c) l) : False := by
  have hcore := hs c hsc
  have hc' : c = 0 ∨ c = 1 ∨ c = 2 := by omega
  have key : ∀ x, mask E F G K x &&& (edge1 c ||| edge2 c ||| 8) ≠ edge1 c ||| edge2 c ||| 8 := by
    intro x h
    obtain ⟨t0, t1, t2⟩ := mB_coreT (decide (x ∈ E)) (decide (x ∈ F)) (decide (x ∈ G)) (decide (x ∈ K))
    have : x ∈ K ∩ cell E F G c := by
      rcases hc' with rfl | rfl | rfl
      · have := t0 h; simp at this; simp [cell, this]
      · have := t1 h; simp at this; simp [cell, this]
      · have := t2 h; simp at this; simp [cell, this]
    rw [hcore] at this; simp at this
  refine closure (cnt E F G K) k hprop hτ hT (stratT sl c) (Or.inr rfl)
    (by rcases hc' with rfl | rfl | rfl <;> simp [stratT, edge1, edge2]) (by simp [stratT])
    {edgeOf E F G (edge1 c), edgeOf E F G (edge2 c), K} ?_ ⟨K, by simp⟩ ?_
    (fun x => mask E F G K x &&& (edge1 c ||| edge2 c ||| 8)) (E ∪ F ∪ G ∪ K)
    (fun x h => mask_mem (fun h0 => h (by show _ &&& _ = _; rw [h0, Nat.zero_and]))) ?_ ?_ ?_ l hl
  · intro A hA; simp only [Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hc' with rfl | rfl | rfl <;> rcases hA with rfl | rfl | rfl <;>
      first | exact hE | exact hF | exact hG | exact hK
  · exact Nat.add_le_add_right Finset.card_le_three 4
  · intro x y h
    have h1 := h _ (Finset.mem_insert_self _ _)
    have h2 := h _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have h3 := h K (by simp)
    obtain ⟨t0, t1, t2⟩ := mB_fullT (decide (x ∈ E)) (decide (x ∈ F)) (decide (x ∈ G)) (decide (x ∈ K))
      (decide (y ∈ E)) (decide (y ∈ F)) (decide (y ∈ G)) (decide (y ∈ K))
    rcases hc' with rfl | rfl | rfl
    · exact t0 (by simpa [edgeOf, edge1] using h1) (by simpa [edgeOf, edge2] using h2) (by simpa using h3)
    · exact t1 (by simpa [edgeOf, edge1] using h1) (by simpa [edgeOf, edge2] using h2) (by simpa using h3)
    · exact t2 (by simpa [edgeOf, edge1] using h1) (by simpa [edgeOf, edge2] using h2) (by simpa using h3)
  · intro r hr _
    obtain ⟨mm, hmm, rfl⟩ := List.mem_map.1 hr
    refine group_card q hs _ mm ?_
    intro h0
    rw [h0] at hmm
    rcases hc' with rfl | rfl | rfl <;> exact absurd hmm (by decide)
  · intro x hx
    exact ⟨_, List.mem_map.2 ⟨_, mB_T c (List.mem_range.2 hc) _ _ _ _ hx (key x), rfl⟩, rfl, rfl⟩

end Cert087
