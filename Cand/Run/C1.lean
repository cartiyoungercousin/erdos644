import Cand.Run.C0
set_option maxRecDepth 100000

namespace Cand

theorem chunk1 : ((pieces.drop 50).take 50).all chk = true := by
  decide +kernel

end Cand
