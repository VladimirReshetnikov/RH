import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalRegularTransition
import IPRADerivations.Foundations.BoundedInduction

/-! # A bounded test for isometries in the regular representation -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra

ipra_bounded isometry (E a H U h γ) as isometryB formula_isometryB
  using [RationalOrthogonalBasis.formula_matEqB]

#print axioms formula_isometryB

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
