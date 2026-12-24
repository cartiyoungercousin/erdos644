import Cand.Run.C6
set_option maxRecDepth 100000

namespace Cand

theorem chunk7 : ((pieces.drop 350).take 50).all chk = true := by
  decide +kernel

end Cand
