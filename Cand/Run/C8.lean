import Cand.Run.C7
set_option maxRecDepth 100000

namespace Cand

theorem chunk8 : ((pieces.drop 400).take 50).all chk = true := by
  decide +kernel

end Cand
