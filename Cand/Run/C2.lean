import Cand.Run.C1
set_option maxRecDepth 100000

namespace Cand

theorem chunk2 : ((pieces.drop 100).take 50).all chk = true := by
  decide +kernel

end Cand
