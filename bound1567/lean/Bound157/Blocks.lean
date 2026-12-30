import Nine.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card

/-!
Built on F. Moreno Ruiz's proof of 157k/187 ("A bound of 157/187 for property (7,2)",
https://github.com/f3rnandomoreno/erdos-644-transversal-bounds): its Lemmas 1-4 (formalised here with the
budget variable), and, as moves of the computer search, its first request (G) and 12 of its covering patterns.
No later lemma of that proof is assumed.

# Section 1: how to rule out a configuration

`Ctx` packages a hypothetical counterexample. `Ctx.blocks` is the basic tool: fix `s` anchor edges
with empty common intersection and `n ≤ 7 - s` blocks of at most `M = t + 1` points (`t` the budget) such
that every two-point transversal of the anchors lies in some block; this is impossible.
-/

namespace Bound157

variable {α : Type*} [DecidableEq α]

/-- A hypothetical counterexample: `τ(H) > M` where `M = t + 1` (`t` the budget). -/
structure Ctx (α : Type*) [DecidableEq α] where
  H : Set (Finset α)
  k : ℕ
  M : ℕ
  t : ℕ
  hlo : 31 * k ≤ 37 * t
  hhi : 7 * t ≤ 6 * k
  hk : 0 < k
  hu : Nine.IsUniform H k
  hp : Nine.HasProp H 7 2
  hav : ∀ S : Finset α, S.card ≤ M → ∃ E ∈ H, ∀ x ∈ E, x ∉ S
  hM1 : (187 * t) + 187 ≤ 187 * M
  hM2 : 187 * M < (187 * t) + 374

/-! ## splitting sets into pieces -/

/-- load of block `j` coming from a list of pieces `(set of blocks, number of points)` -/
def ld {n : ℕ} (ps : List (Finset (Fin n) × ℕ)) (j : Fin n) : ℕ :=
  (ps.map fun p => if j ∈ p.1 then p.2 else 0).sum

/-- total number of points provided for by a list of pieces -/
def tot {n : ℕ} (ps : List (Finset (Fin n) × ℕ)) : ℕ := (ps.map Prod.snd).sum

@[simp] theorem ld_nil {n : ℕ} (j : Fin n) : ld [] j = 0 := rfl
@[simp] theorem ld_cons {n : ℕ} (p : Finset (Fin n) × ℕ) (ps) (j : Fin n) :
    ld (p :: ps) j = (if j ∈ p.1 then p.2 else 0) + ld ps j := by simp [ld]
@[simp] theorem tot_nil {n : ℕ} : tot ([] : List (Finset (Fin n) × ℕ)) = 0 := rfl
@[simp] theorem tot_cons {n : ℕ} (p : Finset (Fin n) × ℕ) (ps) : tot (p :: ps) = p.2 + tot ps := by
  simp [tot]

theorem split_set {n : ℕ} : ∀ (ps : List (Finset (Fin n) × ℕ)) (S : Finset α), S.card ≤ tot ps →
    ∃ B : Fin n → Finset α, (∀ j, (B j).card ≤ ld ps j) ∧ ∀ x ∈ S, ∃ p ∈ ps, ∀ j ∈ p.1, x ∈ B j
  | [], S, h => by
      refine ⟨fun _ => ∅, fun j => by simp, fun x hx => ?_⟩
      have : S = ∅ := Finset.card_eq_zero.1 (by simpa using h)
      simp [this] at hx
  | p :: ps, S, h => by
      obtain ⟨Y, hY, hYc⟩ := Finset.exists_subset_card_eq (s := S) (n := min p.2 S.card)
        (Nat.min_le_right _ _)
      have h1 : (S \ Y).card ≤ tot ps := by
        have h2 := Finset.card_sdiff_add_card_eq_card hY
        rw [tot_cons] at h
        omega
      obtain ⟨B, hB, hx⟩ := split_set ps (S \ Y) h1
      refine ⟨fun j => (if j ∈ p.1 then Y else ∅) ∪ B j, fun j => ?_, fun x hxS => ?_⟩
      · refine le_trans (Finset.card_union_le _ _) ?_
        rw [ld_cons]
        refine Nat.add_le_add ?_ (hB j)
        split
        · omega
        · simp
      · by_cases hxY : x ∈ Y
        · exact ⟨p, List.mem_cons_self, fun j hj => by simp [hj, hxY]⟩
        · obtain ⟨q, hq, h3⟩ := hx x (Finset.mem_sdiff.2 ⟨hxS, hxY⟩)
          exact ⟨q, List.mem_cons_of_mem _ hq, fun j hj => Finset.mem_union_right _ (h3 j hj)⟩

/-! ## cells -/

/-- A set of points together with an upper bound for the anchors containing its points, and the way
it is distributed among the blocks. -/
structure Cell (α : Type*) (s n : ℕ) where
  set : Finset α
  sig : Finset (Fin s)
  ps : List (Finset (Fin n) × ℕ)

def load {s n : ℕ} (cs : List (Cell α s n)) (j : Fin n) : ℕ := (cs.map fun c => ld c.ps j).sum

@[simp] theorem load_nil {s n : ℕ} (j : Fin n) : load ([] : List (Cell α s n)) j = 0 := rfl
@[simp] theorem load_cons {s n : ℕ} (c : Cell α s n) (cs) (j : Fin n) :
    load (c :: cs) j = ld c.ps j + load cs j := by simp [load]

theorem split_cells {s n : ℕ} : ∀ (cs : List (Cell α s n)), (∀ c ∈ cs, c.set.card ≤ tot c.ps) →
    ∃ B : Fin n → Finset α, (∀ j, (B j).card ≤ load cs j) ∧
      ∀ c ∈ cs, ∀ x ∈ c.set, ∃ p ∈ c.ps, ∀ j ∈ p.1, x ∈ B j
  | [], _ => ⟨fun _ => ∅, fun j => by simp, fun c hc => by simp at hc⟩
  | c :: cs, h => by
      obtain ⟨B1, h1, x1⟩ := split_set c.ps c.set (h c List.mem_cons_self)
      obtain ⟨B2, h2, x2⟩ := split_cells cs (fun d hd => h d (List.mem_cons_of_mem _ hd))
      refine ⟨fun j => B1 j ∪ B2 j, fun j => ?_, fun d hd x hx => ?_⟩
      · refine le_trans (Finset.card_union_le _ _) ?_
        rw [load_cons]
        exact Nat.add_le_add (h1 j) (h2 j)
      · rcases List.mem_cons.1 hd with rfl | hd
        · obtain ⟨p, hp, h3⟩ := x1 x hx
          exact ⟨p, hp, fun j hj => Finset.mem_union_left _ (h3 j hj)⟩
        · obtain ⟨p, hp, h3⟩ := x2 d hd x hx
          exact ⟨p, hp, fun j hj => Finset.mem_union_right _ (h3 j hj)⟩

/-- **Section 1.** `s` anchors with empty common intersection and `n ≤ 7 - s` blocks of at most `M`
points covering all two-point transversals of the anchors do not exist. -/
theorem Ctx.blocks (C : Ctx α) {s n : ℕ} (hsn : s + n ≤ 7) (A : Fin s → Finset α) (hs : 0 < s)
    (hA : ∀ i, A i ∈ C.H) (h0 : ∀ x, ∃ i, x ∉ A i) (cs : List (Cell α s n))
    (hcov : ∀ i, ∀ x ∈ A i, ∃ c ∈ cs, x ∈ c.set)
    (hsig : ∀ c ∈ cs, ∀ x ∈ c.set, ∀ i, x ∈ A i → i ∈ c.sig)
    (hcard : ∀ c ∈ cs, c.set.card ≤ tot c.ps)
    (hmask : ∀ c ∈ cs, ∀ d ∈ cs, (∀ i, i ∈ c.sig ∨ i ∈ d.sig) →
      ∀ p ∈ c.ps, ∀ q ∈ d.ps, ∃ j ∈ p.1, j ∈ q.1)
    (hload : ∀ j, load cs j ≤ C.M) : False := by
  obtain ⟨B, hB, hx⟩ := split_cells cs hcard
  have hD : ∀ j : Fin n, ∃ D ∈ C.H, ∀ x ∈ D, x ∉ B j := fun j =>
    C.hav (B j) (le_trans (hB j) (hload j))
  choose D hDH hDa using hD
  obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
  obtain ⟨x, y, h00, hL⟩ := C.hp.pair (A 0) (List.ofFn (fun i : Fin m => A i.succ) ++ List.ofFn D)
    (by simp only [List.length_append, List.length_ofFn]; omega) (hA _) (by
      intro E hE
      rcases List.mem_append.1 hE with h | h
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 h
        exact hA _
      · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 h
        exact hDH j)
  have hAxy : ∀ i, x ∈ A i ∨ y ∈ A i := fun i => by
    refine Fin.cases h00 (fun i => ?_) i
    exact hL _ (List.mem_append_left _ (List.mem_ofFn.2 ⟨i, rfl⟩))
  have hDxy : ∀ j, x ∈ D j ∨ y ∈ D j := fun j =>
    hL _ (List.mem_append_right _ (List.mem_ofFn.2 ⟨j, rfl⟩))
  have mem : ∀ u v : α, (∀ i, u ∈ A i ∨ v ∈ A i) → ∃ c ∈ cs, u ∈ c.set := by
    intro u v huv
    obtain ⟨i, hi⟩ := h0 v
    exact hcov i u ((huv i).resolve_right hi)
  obtain ⟨c, hc, hxc⟩ := mem x y hAxy
  obtain ⟨d, hd, hyd⟩ := mem y x (fun i => (hAxy i).symm)
  have hsigs : ∀ i, i ∈ c.sig ∨ i ∈ d.sig := fun i => by
    rcases hAxy i with h | h
    · exact Or.inl (hsig c hc x hxc i h)
    · exact Or.inr (hsig d hd y hyd i h)
  obtain ⟨p, hp, hxp⟩ := hx c hc x hxc
  obtain ⟨q, hq, hyq⟩ := hx d hd y hyd
  obtain ⟨j, hjp, hjq⟩ := hmask c hc d hd hsigs p hp q hq
  rcases hDxy j with h | h
  · exact hDa j x h (hxp j hjp)
  · exact hDa j y h (hyq j hjq)

end Bound157
