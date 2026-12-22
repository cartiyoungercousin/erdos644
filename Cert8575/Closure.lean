import Cert087.Closure
import Cert8575.Check
import Cert865.Round

/-!
# From an accepted pattern to seven members without a two-point transversal

As in `Cert087.Closure`, with `t = 3001/3500` and a smaller loss.  `walk_sound`: if every pattern an
accepted node allows is impossible, an accepted tree refutes its rows.  `closure`: such a pattern
contradicts property (7,2) and `τ > T`, as soon as `T ≥ (3001/3500) κ + 3`.
-/

namespace Cert8575
open Erdos644 Cert087 Cert865

variable (u : ℕ → ℤ) (κ : ℤ)

structure PatOK (S : Strat) (l : List (Class × List ℕ)) : Prop where
  cl : l.map Prod.fst = S.cl
  lab : ∀ p ∈ l, ∀ L ∈ p.2, L < 2 ^ S.r ∧ L ≠ 0
  val : validAux S.full l = true
  load : ∀ lam ∈ lamList S.r, 3500 * ev u κ (loadAff l lam) ≤ 3001 * lamD S.r * κ

variable {u κ}

lemma negT_cons (d t : ℕ) (c : Class × List ℕ) (l : List (Class × List ℕ)) : negT d t (c :: l) =
    (cond c.1.present (wtF t c.2 * (Aff.smul (-3500) c.1.mass).enc) 0) + negT d t l := rfl

lemma negT_rep {r : ℕ} (hr : r = 3 ∨ r = 4) {p : List ℤ} (hp : p ∈ lamList r) {d : ℕ} (hd : d ≤ 2 ^ 40) :
    ∀ l : List (Class × List ℕ), (∀ q ∈ l, ∀ L ∈ q.2, L < 2 ^ r) →
      (∀ q ∈ l, (Aff.smul (-3500) q.1.mass).small = true) →
      Rep u κ (negT d (tabOf r p) l) (2 ^ 40 + l.length * 2 ^ 50) (d * κ - 3500 * ev u κ (loadAff l p)) 0
  | [], _, _ => by
    have := (Rep.const (u := u) (κ := κ) hd).mono (b' := 2 ^ 40 + 0 * 2 ^ 50) (by norm_num)
    have e : loadAff [] p = Aff.zero := rfl
    rw [e, ev_zero]; simpa [negT] using this
  | c :: l, h1, h2 => by
    have ih := negT_rep hr hp hd l (fun q hq => h1 q (List.mem_cons_of_mem _ hq))
      (fun q hq => h2 q (List.mem_cons_of_mem _ hq))
    obtain ⟨w1, w2⟩ := wtF_eq hr hp (h1 c List.mem_cons_self)
    have hm := (enc_rep (u := u) (κ := κ) (h2 c List.mem_cons_self)).mul (wtF (tabOf r p) c.2)
    rw [ev_smul, w1] at hm
    have e : loadAff (c :: l) p = (if c.1.present then Aff.smul (weight p c.2) c.1.mass else Aff.zero).add
        (loadAff l p) := rfl
    rw [e, ev_add]
    rw [List.length_cons]
    have b1 : (l.length + 1) * 2 ^ 50 = l.length * 2 ^ 50 + 2 ^ 50 := by ring
    have b2 : 1023 * 2 ^ 40 ≤ 2 ^ 50 := by norm_num
    have b3 : wtF (tabOf r p) c.2 * 2 ^ 40 + (2 ^ 40 + l.length * 2 ^ 50) ≤ 2 ^ 40 + (l.length + 1) * 2 ^ 50 := by
      have := Nat.mul_le_mul_right (2 ^ 40) w2
      linarith
    have b4 : 2 ^ 40 + l.length * 2 ^ 50 ≤ 2 ^ 40 + (l.length + 1) * 2 ^ 50 := by linarith
    cases hpr : c.1.present with
    | true =>
      have e1 : negT d (tabOf r p) (c :: l) =
          wtF (tabOf r p) c.2 * (Aff.smul (-3500) c.1.mass).enc + negT d (tabOf r p) l := by
        rw [negT_cons, hpr]; rfl
      have e2 : (d * κ - 3500 * (ev u κ (if true = true then Aff.smul (weight p c.2) c.1.mass else Aff.zero) +
          ev u κ (loadAff l p)) : ℤ) =
          weight p c.2 * (-3500 * ev u κ c.1.mass) + (d * κ - 3500 * ev u κ (loadAff l p)) := by
        simp only [ite_true, ev_smul]; ring
      rw [e1, e2]
      exact (hm.add ih).mono b3
    | false =>
      have e1 : negT d (tabOf r p) (c :: l) = negT d (tabOf r p) l := by
        rw [negT_cons, hpr]; exact Nat.zero_add _
      have e2 : (d * κ - 3500 * (ev u κ (if false = true then Aff.smul (weight p c.2) c.1.mass else Aff.zero) +
          ev u κ (loadAff l p)) : ℤ) = d * κ - 3500 * ev u κ (loadAff l p) := by
        simp [ev_zero]
      rw [e1, e2]
      exact ih.mono b4

lemma dOf_eq {r : ℕ} (hr : r = 3 ∨ r = 4) : ((dOf r : ℕ) : ℤ) = 3001 * lamD r ∧ dOf r ≤ 2 ^ 40 := by
  rcases hr with rfl | rfl <;> decide

theorem walk_sound (hκ : 0 < κ) (sl : ℕ) (ok : ℕ → Bool)
    (hclose : ∀ s l, ok s = true → PatOK u κ (strat sl s) l → False) :
    ∀ (n R cnt : ℕ) (t : Tree), walk sl ok n R cnt t = true → RowsOK u κ R cnt → False := by
  intro n
  induction n with
  | zero => intro R cnt t h; simp [walk] at h
  | succ n ih =>
    intro R cnt t h hr
    cases t with
    | empty y => simp only [walk] at h; exact emptyF_sound hκ hr.2 h
    | dual y => simp [walk] at h
    | dup => simp [walk] at h
    | node s pat es =>
      simp only [walk, patOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
      obtain ⟨⟨hs, ⟨⟨hlen, hlab⟩, hsm⟩, hval⟩, he⟩ := h
      set S := strat sl s with hS
      set l := S.cl.zip pat with hl
      have hr34 := strat_r sl s
      rw [← hS] at hr34
      have lab : ∀ p ∈ l, ∀ L ∈ p.2, L < 2 ^ S.r ∧ L ≠ 0 := by
        intro p hp L hL
        obtain ⟨h1, h2⟩ := hlab p.2 (List.of_mem_zip (a := p.1) (b := p.2) hp).2 L hL
        exact ⟨of_decide_eq_true h2, Nat.pos_iff_ne_zero.1 (of_decide_eq_true h1)⟩
      have sm : ∀ q ∈ l, (Aff.smul (-3500) q.1.mass).small = true := fun q hq =>
        hsm q.1 (List.of_mem_zip (a := q.1) (b := q.2) hq).1
      have llen : l.length ≤ 13 := by
        have h1 := strat_len sl s
        rw [← hS] at h1
        simp only [hl, List.length_zip]; omega
      obtain ⟨d1, d2⟩ := dOf_eq hr34
      have rep : ∀ p ∈ lamList S.r, Rep u κ (negT (dOf S.r) (tabOf S.r p) l) (2 ^ 54)
          (3001 * lamD S.r * κ - 3500 * ev u κ (loadAff l p)) 0 := by
        intro p hp
        have := (negT_rep (u := u) (κ := κ) hr34 hp d2 l (fun q hq L hL => (lab q hq L hL).1) sm).mono
          (b' := 2 ^ 54) (by omega)
        rwa [d1] at this
      refine hclose s l hs ⟨map_fst_zip' _ _ hlen, lab, hval, ?_⟩
      -- a number is `fine` if it is the row of some weight vector whose load is at most the budget
      have key : ∀ (ps : List (List ℤ)) (es : List Tree) (seen : List ℕ), (∀ p ∈ ps, p ∈ lamList S.r) →
          (∀ V ∈ seen, ∃ x, 0 ≤ x ∧ Rep u κ V (2 ^ 54) x 0) →
          entries (walk sl ok n) R cnt (dOf S.r) l (ps.map (tabOf S.r)) es seen = true →
          ∀ p ∈ ps, 0 ≤ 3001 * lamD S.r * κ - 3500 * ev u κ (loadAff l p) := by
        intro ps
        induction ps with
        | nil => intro _ _ _ _ _ p hp; simp at hp
        | cons p ps ihp =>
          intro es seen hps hseen hes
          have hp := rep p (hps p List.mem_cons_self)
          have hps' := fun q hq => hps q (List.mem_cons_of_mem _ hq)
          set V := negT (dOf S.r) (tabOf S.r p) l with hV
          have child : ∀ t, walk sl ok n (addRow R cnt V) (cnt + 1) t = true →
              0 ≤ 3001 * lamD S.r * κ - 3500 * ev u κ (loadAff l p) := by
            intro t ht
            by_contra hcon
            have hstr := (negT_rep (u := u) (κ := κ) hr34 (hps p List.mem_cons_self) d2 l
              (fun q hq L hL => (lab q hq L hL).1) sm).add (Rep.strict (u := u) (κ := κ) (b := 1) le_rfl)
            rw [d1] at hstr
            exact ih _ _ _ ht (rows_append hr (rows_single
              ⟨_, 0 + 1, hstr.mono (by omega), by push_cast; linarith⟩))
          cases es with
          | nil => simp [entries] at hes
          | cons t es =>
            have hd : 0 ≤ 3001 * lamD S.r * κ - 3500 * ev u κ (loadAff l p) ∧
                ∃ seen', (∀ V ∈ seen', ∃ x, 0 ≤ x ∧ Rep u κ V (2 ^ 54) x 0) ∧
                  entries (walk sl ok n) R cnt (dOf S.r) l (ps.map (tabOf S.r)) es seen' = true := by
              cases t with
              | dual y =>
                simp only [List.map_cons, entries, Bool.and_eq_true] at hes
                exact ⟨dualF_sound hκ hr.2 hp hes.1, seen, hseen, hes.2⟩
              | dup =>
                simp only [List.map_cons, entries, Bool.and_eq_true, List.any_eq_true] at hes
                obtain ⟨⟨V', hV', hb⟩, h2⟩ := hes
                have e : V = V' := Nat.eq_of_beq_eq_true hb
                obtain ⟨x, hx, hx'⟩ := hseen V' hV'
                rw [← e] at hx'
                rw [hp.inj hx' b54 b54]
                exact ⟨hx, seen, hseen, h2⟩
              | empty y =>
                simp only [List.map_cons, entries, Bool.and_eq_true] at hes
                have h0 := child _ hes.1
                exact ⟨h0, _, fun W hW => (List.mem_cons.1 hW).elim (fun e => ⟨_, h0, e ▸ hp⟩) (hseen W), hes.2⟩
              | node a b c =>
                simp only [List.map_cons, entries, Bool.and_eq_true] at hes
                have h0 := child _ hes.1
                exact ⟨h0, _, fun W hW => (List.mem_cons.1 hW).elim (fun e => ⟨_, h0, e ▸ hp⟩) (hseen W), hes.2⟩
            obtain ⟨h0, seen', hs', h2⟩ := hd
            intro q hq
            rcases List.mem_cons.1 hq with rfl | hq
            · exact h0
            · exact ihp es seen' hps' hs' h2 q hq
      intro p hp
      have := key (lamList S.r) es [] (fun _ h => h) (by simp) he p hp
      linarith

variable (u κ)

/-- A valid pattern with all loads at most `(3001/3500) κ` contradicts the hypotheses on `H`, as soon as
`T ≥ (3001/3500) κ + 3`. -/
theorem closure {α : Type*} [DecidableEq α] {H : Finset (Finset α)} (hprop : HasPropertyAtMost H 7 2)
    {T : ℕ} (hτ : ¬ CoverableBy H T) (hT : 3001 * κ + 10500 ≤ 3500 * (T:ℤ))
    (S : Strat) (hr : S.r = 3 ∨ S.r = 4) (hfull0 : S.full ≠ 0)
    (kept : Finset (Finset α)) (hkH : kept ⊆ H) (hkne : kept.Nonempty) (hcard : kept.card + S.r ≤ 7)
    (mk : α → ℕ) (W : Finset α)
    (hW : ∀ x, mk x ≠ 0 → x ∈ W)
    (hcov : ∀ x y, (∀ A ∈ kept, x ∈ A ∨ y ∈ A) → mk x ||| mk y = S.full)
    (hcl : ∀ q ∈ S.cl, q.present = true → ((W.filter (fun x => mk x = q.m)).card : ℤ) ≤ ev u κ q.mass)
    (hall : ∀ x, mk x ≠ 0 → ∃ q ∈ S.cl, q.present = true ∧ q.m = mk x)
    (l : List (Class × List ℕ)) (hp : PatOK u κ S l) : False := by
  classical
  obtain ⟨hl, hlab, hval, hload⟩ := hp
  obtain ⟨V1, V2⟩ := validAux_spec hval
  have llen : l.length = S.cl.length := by rw [← hl]; simp
  have lcl : ∀ i : Fin l.length, (l[i]).1 ∈ S.cl := by
    intro i
    rw [← hl]; exact List.mem_map_of_mem (List.getElem_mem _)
  have lall : ∀ q ∈ S.cl, ∃ i : Fin l.length, (l[i]).1 = q := by
    intro q hq
    rw [← hl] at hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
    obtain ⟨n, hn, e⟩ := List.getElem_of_mem hp
    exact ⟨⟨n, hn⟩, by simp [e]⟩
  have p16 : 2 ^ S.r ≤ 16 := by rcases hr with h | h <;> rw [h] <;> norm_num
  have labB : ∀ (i : Fin l.length), ∀ L ∈ (l[i]).2, L < 2 ^ S.r ∧ L ≠ 0 :=
    fun i => hlab _ (List.getElem_mem _)
  -- cells, masses, families
  set C : Fin l.length → Finset α := fun i =>
    if (l[i]).1.present = true then W.filter (fun x => mk x = (l[i]).1.m) else ∅ with hC
  set m : Fin l.length → ℚ := fun i =>
    if (l[i]).1.present = true then (ev u κ (l[i]).1.mass : ℚ) else 0 with hm
  set F : Fin l.length → Finset (Fin 16) := fun i =>
    if (l[i]).2 = [] then {0} else Finset.univ.filter (fun L => (L:ℕ) ∈ (l[i]).2) with hF
  have Cm : ∀ i, ((C i).card : ℚ) ≤ m i := by
    intro i
    simp only [hC, hm]
    split_ifs with h
    · exact_mod_cast hcl _ (lcl i) h
    · simp
  have m0 : ∀ i, 0 ≤ m i := fun i => le_trans (Nat.cast_nonneg _) (Cm i)
  have Fne : ∀ i, (F i).Nonempty := by
    intro i
    simp only [hF]
    split_ifs with h
    · exact ⟨0, by simp⟩
    · obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ h
      exact ⟨⟨a, lt_of_lt_of_le (labB i a ha).1 p16⟩, by simpa using ha⟩
  have Flt : ∀ i, ∀ L ∈ F i, (L:ℕ) < 2 ^ S.r := by
    intro i L hL
    simp only [hF] at hL
    split_ifs at hL with h
    · rw [Finset.mem_singleton.1 hL]; simp
    · exact (labB i _ (Finset.mem_filter.1 hL).2).1
  have hr0 : 0 < S.r := by rcases hr with h | h <;> rw [h] <;> norm_num
  have D0 : (0:ℚ) < lamD S.r := by exact_mod_cast lamD_pos hr
  -- the splitting lemma applies
  obtain ⟨w, w0, wF, wm, wl⟩ := fractional hr0 m m0 F (3001 * κ / 3500) (by
    intro lw lpos lsumone
    choose ch hch hmin using fun i => exists_min_on (F i) (fun L => lsum lw (L:ℕ)) (Fne i)
    refine ⟨ch, hch, ?_⟩
    set g : Fin S.r → ℚ := fun j => ∑ i, m i * (if ((ch i : Fin 16):ℕ).testBit j then 1 else 0) with hg
    have dg : ∀ ν : Fin S.r → ℚ, dot g ν = ∑ i, m i * lsum ν (ch i) := by
      intro ν
      unfold dot
      simp only [hg, sumF_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [lsum, mul_sumF]
      exact Finset.sum_congr rfl (fun j _ => by split_ifs <;> simp)
    rw [← dg]
    refine lam_bound hr lw lpos lsumone g _ (fun p hp hord => ?_)
    rw [dg]
    have ht := hload p hp
    have e : (ev u κ (loadAff l p) : ℚ) = ∑ i : Fin l.length,
        (if (l[i]).1.present = true then (weight p (l[i]).2 : ℚ) * (ev u κ (l[i]).1.mass : ℚ) else 0) := by
      rw [← list_sum_fin (fun q => if q.1.present = true then (weight p q.2 : ℚ) * (ev u κ q.1.mass : ℚ) else 0)]
      unfold loadAff
      rw [ev_sum, List.map_map]
      have : ∀ l : List (Class × List ℕ), (((l.map (ev u κ ∘ fun q => if q.1.present = true then
          Aff.smul (weight p q.2) q.1.mass else Aff.zero)).sum : ℤ) : ℚ) =
          (l.map (fun q => if q.1.present = true then (weight p q.2 : ℚ) * (ev u κ q.1.mass : ℚ) else 0)).sum := by
        intro l
        induction l with
        | nil => simp
        | cons a l ih =>
          simp only [List.map_cons, List.sum_cons, Int.cast_add, ih, Function.comp]
          congr 1
          split_ifs
          · rw [ev_smul]; push_cast; rfl
          · rw [ev_zero]; simp
      exact this l
    have ht' : 3500 * (ev u κ (loadAff l p) : ℚ) ≤ 3001 * lamD S.r * κ := by exact_mod_cast ht
    have cmp : (lamD S.r : ℚ) * ∑ i, m i * lsum (vecL S.r (lamD S.r) p) (ch i) ≤ ev u κ (loadAff l p) := by
      rw [e, mul_sumF]
      refine Finset.sum_le_sum (fun i _ => ?_)
      by_cases hp1 : (l[i]).1.present = true
      · have mi : m i = (ev u κ (l[i]).1.mass : ℚ) := by simp only [hm, hp1, ite_true]
        simp only [hp1, ite_true]
        rw [← mi]
        have : (lamD S.r : ℚ) * lsum (vecL S.r (lamD S.r) p) (ch i) ≤ weight p (l[i]).2 := by
          by_cases hn : (l[i]).2 = []
          · have : ch i = 0 := by
              have := hch i
              simp only [hF, hn, ite_true, Finset.mem_singleton] at this
              exact this
            rw [this, hn]
            simp [weight, lsum]
          · obtain ⟨M, hM, hMe⟩ := weight_mem p hn
            have hMlt := (labB i M hM).1
            rw [hMe, lamSum_eq hr hp hMlt]
            refine mul_le_mul_of_nonneg_left (hord _ _ ?_) D0.le
            exact hmin i ⟨M, lt_of_lt_of_le hMlt p16⟩ (by
              simp only [hF, hn, ite_false]; simpa using hM)
        have := mul_le_mul_of_nonneg_left this (m0 i)
        linarith
      · have mi : m i = 0 := by simp only [hm]; exact ite_eq_right hp1
        rw [mi, ite_eq_right hp1]; simp
    have h3 : (lamD S.r : ℚ) * (∑ i, m i * lsum (vecL S.r (lamD S.r) p) (ch i)) ≤ lamD S.r * (3001 * κ / 3500) := by
      linarith
    exact le_of_mul_le_mul_left h3 D0)
  -- integral parts, then an integral splitting of every cell
  set M : Fin l.length → ℕ := fun i => if (l[i]).1.present = true then (ev u κ (l[i]).1.mass).toNat else 0 with hMdef
  have Mm : ∀ i, m i = (M i : ℚ) := by
    intro i
    have h0 := m0 i
    simp only [hm, hMdef] at h0 ⊢
    split_ifs with h
    · simp only [h, ite_true] at h0
      have h1 : 0 ≤ ev u κ (l[i]).1.mass := by exact_mod_cast h0
      exact_mod_cast (Int.toNat_of_nonneg h1).symm
    · simp
  obtain ⟨n, n0, nm, nl⟩ := round_all hr0 w w0 M (fun i => by rw [wm, Mm]) (3001 * κ / 3500) wl
  have split : ∀ i, ∃ g : α → Fin 16, (∀ p ∈ C i, g p ∈ F i) ∧
      ∀ b, ((C i).filter (fun p => g p = b)).card ≤ n i b := by
    intro i
    apply exists_quota (fun b => n i b) (F i) (C i)
    have h1 : (∑ L ∈ F i, n i L) = M i := by
      rw [← nm i]
      exact Finset.sum_subset (Finset.subset_univ _) (fun L _ hL => n0 i L (wF i L hL))
    have h3 := Cm i
    rw [Mm] at h3
    rw [h1]
    exact_mod_cast h3
  choose g gF gq using split
  set R : Fin S.r → Finset α := fun j =>
    Finset.univ.biUnion (fun i => (C i).filter (fun p => ((g i p : Fin 16):ℕ).testBit j = true)) with hR
  have cell : ∀ i (j : Fin S.r), (((C i).filter (fun p => ((g i p : Fin 16):ℕ).testBit j = true)).card : ℚ) ≤
      ∑ L : Fin 16, if (L:ℕ).testBit j then (n i L : ℚ) else 0 := by
    intro i j
    set Q := Finset.univ.filter (fun L : Fin 16 => (L:ℕ).testBit j = true) with hQ
    have s1 : (C i).filter (fun p => ((g i p : Fin 16):ℕ).testBit j = true) ⊆
        Q.biUnion (fun L => (C i).filter (fun p => g i p = L)) := by
      intro p hp
      obtain ⟨hpC, hb⟩ := Finset.mem_filter.1 hp
      exact Finset.mem_biUnion.2 ⟨g i p, Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩,
        Finset.mem_filter.2 ⟨hpC, rfl⟩⟩
    have s2 : ((C i).filter (fun p => ((g i p : Fin 16):ℕ).testBit j = true)).card ≤ ∑ L ∈ Q, n i L :=
      (Finset.card_le_card s1).trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun L _ => gq i L)))
    rw [← Finset.sum_filter, ← hQ, ← Cert865.cast_sumF]
    exact_mod_cast s2
  have Rcard : ∀ j, (R j).card ≤ T := by
    intro j
    have h1 : ((R j).card : ℚ) ≤ ∑ i, (((C i).filter (fun p => ((g i p : Fin 16):ℕ).testBit j = true)).card : ℚ) := by
      rw [← Cert865.cast_sumF]; exact_mod_cast Finset.card_biUnion_le
    have h2 := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin l.length))) => cell i j)
    have h3 := nl j
    unfold loadOf at h3
    have h4 : (S.r : ℚ) ≤ 4 := by rcases hr with h | h <;> rw [h] <;> norm_num
    have h5 : (3001 * κ + 10500 : ℚ) ≤ 3500 * (T:ℚ) := by exact_mod_cast hT
    have : ((R j).card : ℚ) < (T:ℚ) + 1 := by linarith
    have : (R j).card < T + 1 := by exact_mod_cast this
    omega
  refine request_cover (E := kept) (D := Finset.univ.image R) hprop hkH hkne ?_ ?_ ?_
  · have : (Finset.univ.image R).card ≤ S.r := by
      simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin S.r))) (f := R)
    omega
  · intro d hd
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hd
    exact exists_response hτ (Rcard j)
  · intro x y hxy
    have hfull := hcov x y hxy
    have nf : ∀ z, mk z ≠ 0 → mk z ≠ S.full := by
      intro z hz
      obtain ⟨q, hq, hp, e⟩ := hall z hz
      obtain ⟨i, hi⟩ := lall q hq
      rw [← e, ← hi]
      exact V1 _ (List.getElem_mem _) (by rw [hi]; exact hp)
    by_cases hx : mk x = 0
    · rw [hx, Nat.zero_or] at hfull
      exact absurd hfull (nf y (fun hy => hfull0 (by rw [← hfull, hy])))
    by_cases hy : mk y = 0
    · rw [hy, Nat.or_zero] at hfull; exact absurd hfull (nf x hx)
    obtain ⟨q, hq, qp, qe⟩ := hall x hx
    obtain ⟨q', hq', qp', qe'⟩ := hall y hy
    obtain ⟨i, rfl⟩ := lall q hq
    obtain ⟨i', rfl⟩ := lall q' hq'
    obtain ⟨n1, n2, hmeet⟩ := V2 _ (List.getElem_mem i.2) _ (List.getElem_mem i'.2) qp qp' (by
      rw [← hfull]; exact congrArg₂ _ qe qe')
    have xC : x ∈ C i := by
      simp only [hC, qp, ite_true]; exact Finset.mem_filter.2 ⟨hW x hx, qe.symm⟩
    have yC : y ∈ C i' := by
      simp only [hC, qp', ite_true]; exact Finset.mem_filter.2 ⟨hW y hy, qe'.symm⟩
    have xL : ((g i x : Fin 16):ℕ) ∈ (l[i]).2 := by
      have := gF i x xC
      simp only [hF] at this
      split_ifs at this with h
      · exact absurd h n1
      · exact (Finset.mem_filter.1 this).2
    have yL : ((g i' y : Fin 16):ℕ) ∈ (l[i']).2 := by
      have := gF i' y yC
      simp only [hF] at this
      split_ifs at this with h
      · exact absurd h n2
      · exact (Finset.mem_filter.1 this).2
    have meet := hmeet _ xL _ yL
    have b1 := (labB i _ xL).1
    have b2 := (labB i' _ yL).1
    have : ∃ j : Fin S.r, ((g i x : Fin 16):ℕ).testBit j = true ∧ ((g i' y : Fin 16):ℕ).testBit j = true := by
      clear_value R
      rcases hr with h | h
      · rw [h] at b1 b2
        obtain ⟨j, hj⟩ := common_bit3 _ (List.mem_range.2 b1) _ (List.mem_range.2 b2) meet
        exact ⟨⟨j, by rw [h]; exact j.2⟩, hj⟩
      · rw [h] at b1 b2
        obtain ⟨j, hj⟩ := common_bit4 _ (List.mem_range.2 b1) _ (List.mem_range.2 b2) meet
        exact ⟨⟨j, by rw [h]; exact j.2⟩, hj⟩
    obtain ⟨j, j1, j2⟩ := this
    exact ⟨R j, Finset.mem_image_of_mem _ (Finset.mem_univ _),
      Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_filter.2 ⟨xC, j1⟩⟩,
      Finset.mem_biUnion.2 ⟨i', Finset.mem_univ _, Finset.mem_filter.2 ⟨yC, j2⟩⟩⟩

end Cert8575
