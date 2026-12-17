import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalQuadraticTables
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTwoByTwoIntegral

/-! # Integrality of the quadratic power basis and conjugation -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalQuadratic

open_ipra

open GaussianRationalSyntheticBounds (natCode)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalIntegralBlocks (integerBasis)
open RationalIntegerNormalization (normalize_unit_denominator)
open RationalSupMetric (denominatorOf)
open RationalTwoByTwo

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem integral (t : PTm n) : Γ ⊢[PRAAx] denominatorOf (natCode t) ≐ one :=
  normalize_unit_denominator (ZT.ofNat t)

theorem integer_basis (c : PTm n) : Γ ⊢[PRAAx] integerBasis (basis c) two :=
  integer_generators (integer_square (integral zero) (integer_negative (integral c))
    (integral one) (integral one))

theorem integer_conjugation : Γ ⊢[PRAAx] integerMatrix (conjugation : PTm n) two :=
  integer_square (integral one) (integral one) (integral zero) (integer_negative (integral one))

#print axioms integer_basis
#print axioms integer_conjugation

end LeanProofs.IPRA.Analysis.RationalQuadratic
