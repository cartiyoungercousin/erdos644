import Cand.Run.Pieces
set_option maxRecDepth 100000

namespace Cand

theorem chunk0 : ((pieces.drop 0).take 50).all chk = true := by
  decide +kernel

end Cand
