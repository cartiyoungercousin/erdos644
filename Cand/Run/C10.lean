import Cand.Run.C9
set_option maxRecDepth 100000

namespace Cand

theorem chunk10 : ((pieces.drop 500).take 50).all chk = true := by
  decide +kernel

end Cand
