import IPRADerivations.Foundations.BoundedInduction
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeMarkCodes

/-! # Bounded test for the two source keys and the position of a lift -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.Analysis.RationalLatticeBox

open_ipra

ipra_bounded hasMark (g j G J X Z M q t h m) as hasMarkB formula_hasMarkB
  using [RationalSplitColumn.OrbitMap.formula_integerB, formula_integerRectB]

#print axioms formula_hasMarkB

end LeanProofs.IPRA.Analysis.RationalLatticeBox
