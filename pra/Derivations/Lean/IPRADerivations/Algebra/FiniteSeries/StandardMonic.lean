import IPRADerivations.Algebra.FiniteSeries.PresentedCoefficients
import IPRADerivations.Algebra.FiniteSeries.MonicUnitAction
import IPRADerivations.Algebra.FiniteSeries.UnitReduction

/-! # Monic coefficients with no auxiliary matrix

Open the scope `LeanProofs.IPRA.Algebra.FiniteSeries.StandardMonic`
where a concrete implementation is wanted. The coefficients have
the same layout at every value of the unused matrix parameter. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.FiniteSeries.StandardMonic

open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicPresentation (standard)

scoped instance coefficients : Coefficients := standard.coefficients
scoped instance coordinates : CoordinateCoefficients := standard.coordinates
scoped instance modular : ModularCoefficients := standard.modular
scoped instance monic : MonicCoefficients := standard.monic
scoped instance packed : PackedMonicCoefficients := standard.packed
scoped instance reduction : UnitReduction := ⟨MonicCoefficients.monic_unit_action⟩

#print axioms coefficients
#print axioms coordinates
#print axioms modular
#print axioms monic
#print axioms packed
#print axioms reduction

end LeanProofs.IPRA.Algebra.FiniteSeries.StandardMonic
