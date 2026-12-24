import Cand.Data
set_option maxRecDepth 100000

namespace Cand

def thr : Nat := 120

def pieces : List (Cert × St) := (expand pats thr 100 tree root).2

def chk (p : Cert × St) : Bool := check pats p.1 p.2

theorem pats_ok : pats.all patOK = true := by decide +kernel

theorem top_ok : (expand pats thr 100 tree root).1 = true := by decide +kernel

theorem pieces_len : pieces.length = 583 := by decide +kernel

end Cand
