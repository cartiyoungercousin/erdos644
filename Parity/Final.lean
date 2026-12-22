import Parity.Packing
import Parity.Main

/-!
# F₂-quotient families: the unconditional bound

`parity_bound_of` needs one outside input, three-base packing, which `three_bases` supplies.
-/

namespace Parity

theorem parity_bound {α : Type*} [Fintype α] [DecidableEq α] : Parity.ParityBound α :=
  parity_bound_of fun _ v => three_bases (ZMod 2) v

end Parity
