import Cand.Run.C3
set_option maxRecDepth 100000

namespace Cand

theorem chunk4 : ((pieces.drop 200).take 50).all chk = true := by
  decide +kernel

end Cand
