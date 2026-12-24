import Cand.Main
import Cand.Run.C0
import Cand.Run.C1
import Cand.Run.C2
import Cand.Run.C3
import Cand.Run.C4
import Cand.Run.C5
import Cand.Run.C6
import Cand.Run.C7
import Cand.Run.C8
import Cand.Run.C9
import Cand.Run.C10
import Cand.Run.C11

namespace Cand

theorem from11 : (pieces.drop 550).all chk = true := by
  have h : (pieces.drop 550).take 50 = pieces.drop 550 :=
    List.take_of_length_le (by rw [List.length_drop, pieces_len]; omega)
  have := chunk11
  rwa [h] at this

theorem from10 : (pieces.drop 500).all chk = true :=
  all_of_take_drop chk (pieces.drop 500) 50 chunk10 (by
    simp only [List.drop_drop, Nat.reduceAdd]
    exact from11)

theorem from9 : (pieces.drop 450).all chk = true :=
  all_of_take_drop chk (pieces.drop 450) 50 chunk9 (by
    simp only [List.drop_drop, Nat.reduceAdd]
    exact from10)

theorem from8 : (pieces.drop 400).all chk = true :=
  all_of_take_drop chk (pieces.drop 400) 50 chunk8 (by
    simp only [List.drop_drop, Nat.reduceAdd]
    exact from9)

theorem from7 : (pieces.drop 350).all chk = true :=
  all_of_take_drop chk (pieces.drop 350) 50 chunk7 (by
    simp only [List.drop_drop, Nat.reduceAdd]
    exact from8)

theorem from6 : (pieces.drop 300).all chk = true :=
  all_of_take_drop chk (pieces.drop 300) 50 chunk6 (by
    simp only [List.drop_drop, Nat.reduceAdd]
    exact from7)

theorem from5 : (pieces.drop 250).all chk = true :=
  all_of_take_drop chk (pieces.drop 250) 50 chunk5 (by
    simp only [List.drop_drop, Nat.reduceAdd]
    exact from6)

theorem from4 : (pieces.drop 200).all chk = true :=
  all_of_take_drop chk (pieces.drop 200) 50 chunk4 (by
    simp only [List.drop_drop, Nat.reduceAdd]
    exact from5)

theorem from3 : (pieces.drop 150).all chk = true :=
  all_of_take_drop chk (pieces.drop 150) 50 chunk3 (by
    simp only [List.drop_drop, Nat.reduceAdd]
    exact from4)

theorem from2 : (pieces.drop 100).all chk = true :=
  all_of_take_drop chk (pieces.drop 100) 50 chunk2 (by
    simp only [List.drop_drop, Nat.reduceAdd]
    exact from3)

theorem from1 : (pieces.drop 50).all chk = true :=
  all_of_take_drop chk (pieces.drop 50) 50 chunk1 (by
    simp only [List.drop_drop, Nat.reduceAdd]
    exact from2)

theorem from0 : (pieces.drop 0).all chk = true :=
  all_of_take_drop chk (pieces.drop 0) 50 chunk0 (by
    simp only [List.drop_drop, Nat.reduceAdd]
    exact from1)

theorem pieces_ok : pieces.all chk = true := by
  have := from0
  rwa [List.drop_zero] at this

/-- **The certificate**: no family with these properties has the root configuration. -/
theorem root_sound {α : Type*} [DecidableEq α] (S : Sys α) : Sound S root :=
  expand_sound pats pats_ok thr 100 tree root top_ok fun p hp => List.all_eq_true.1 pieces_ok p hp

end Cand
