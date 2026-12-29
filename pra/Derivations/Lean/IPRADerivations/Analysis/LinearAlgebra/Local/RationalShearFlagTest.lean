import IPRADerivations.Analysis.LinearAlgebra.Local.RationalShearFlag
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalArrowBits

/-! # Bounded recognition of reinforced projector planes

Both frame equations and valuation bounds are bounded tests. In
particular the precision needed on the one distinguished corner
does not require a search for a change of basis. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 35500

namespace LeanProofs.IPRA.Analysis.RationalSlicedFrame

open_ipra


variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_bounded plane (p e k A m b r B C D U) as planeB formula_planeB
  using [formula_integralRectB,formula_modAtB]
ipra_bounded strongPlane (p e k A m b r B C D U) as strongPlaneB formula_strongPlaneB
  using [formula_planeB]

#print axioms formula_planeB
#print axioms formula_strongPlaneB



end LeanProofs.IPRA.Analysis.RationalSlicedFrame
