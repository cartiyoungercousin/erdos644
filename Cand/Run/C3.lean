import Cand.Run.C2
set_option maxRecDepth 100000

namespace Cand

theorem chunk3 : ((pieces.drop 150).take 50).all chk = true := by
  decide +kernel

end Cand
