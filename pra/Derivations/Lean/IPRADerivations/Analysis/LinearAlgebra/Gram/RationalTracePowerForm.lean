import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPowerTrace
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderComplement

/-! # Scalar factor of a trace form in a power basis

The top coefficient pairing is unimodular. Its twist therefore
leaves exactly the trace discriminant in the regular scalar. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open GaussianRationalL1 (scalarAbs)
open GaussianRationalSyntheticBounds (natCode)
open PairedDiscriminants (magnitude)
open RationalAbsoluteProduct (abs_congr)
open RationalArgmin (rationalEq)
open RationalBlockAlgebraDeterminant (isBlockAlgMat)
open RationalBlockRank (absolute_power)
open RationalBorderMetric (nonzero_of_abs)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalDivision (rationalEq_trans)
open RationalIntegralBlocks (integerBasis integer_basis_trace)
open RationalMatrixAlgebra
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (basisTraceGram traceForm isStarAlg blockMetric inRegAlg
  determinant_blockMetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a C h G u W Δ : PTm n}

theorem power_factor (star : Γ ⊢[PRAAx] isStarAlg E a C h)
    (ic : Γ ⊢[PRAAx] integerMatrix C h) (basis : Γ ⊢[PRAAx] integerBasis E h)
    (pow : Γ ⊢[PRAAx] powerBasis E h) (hh : Γ ⊢[PRAAx] le one h)
    (hg : Γ ⊢[PRAAx] isBlockAlgMat E a u u h G) :
    let T := basisTraceGram E C h
    let R := topForm E C h
    let W := formScalar R T h
    let Δ := magnitude (determinant T h)
    Γ ⊢[PRAAx] integerMatrix R h ⋏ inRegAlg E a h W ⋏
      rationalEq (scalarAbs (determinant W h)) (natCode Δ) ⋏
      matEq (traceForm T G u h)
        (matMul (traceForm R G u h) (blockMetric W u h) (u*h) (u*h) (u*h)) (u*h) (u*h) := by
  have size := Common.pos_of_one_le hh
  have top := Common.pred_lt size
  exact trace_order star (coefficient_pair star.andE₁ top) ic
    (integer_coefficientPair basis top) (power_unit pow size) (integer_basis_trace star ic basis) hg

theorem blockMetric_nonzero (hΔ : Γ ⊢[PRAAx] le one Δ)
    (size : Γ ⊢[PRAAx] rationalEq (scalarAbs (determinant W h)) (natCode Δ)) :
    Γ ⊢[PRAAx] nonzero (determinant (blockMetric W u h) (u*h)) :=
  nonzero_of_abs (pw_one_le hΔ u)
    (rationalEq_trans (abs_congr (determinant_blockMetric W u h)) (absolute_power u size))

#print axioms power_factor
#print axioms blockMetric_nonzero

end LeanProofs.IPRA.Analysis.RationalMetricGraph
