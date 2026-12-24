import Cand.Run.C5
set_option maxRecDepth 100000

namespace Cand

theorem chunk6 : ((pieces.drop 300).take 50).all chk = true := by
  decide +kernel

end Cand
