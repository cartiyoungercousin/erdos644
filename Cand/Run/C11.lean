import Cand.Run.C10
set_option maxRecDepth 100000

namespace Cand

theorem chunk11 : ((pieces.drop 550).take 50).all chk = true := by
  decide +kernel

end Cand
