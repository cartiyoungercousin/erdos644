import Cand.Run.C8
set_option maxRecDepth 100000

namespace Cand

theorem chunk9 : ((pieces.drop 450).take 50).all chk = true := by
  decide +kernel

end Cand
