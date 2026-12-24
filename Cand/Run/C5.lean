import Cand.Run.C4
set_option maxRecDepth 100000

namespace Cand

theorem chunk5 : ((pieces.drop 250).take 50).all chk = true := by
  decide +kernel

end Cand
