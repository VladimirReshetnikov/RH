import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalUnimodularGram
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderComplement
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDualRetraction

/-! # An integral involution preserves the absolute determinant of a unimodular form -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open GaussianRationalL1 (scalarAbs)
open GaussianRationalRowIndependence (transpose)
open GaussianRationalSyntheticBounds (natCode)
open RationalArgmin (rationalEq)
open RationalAbsoluteProduct (abs_congr abs_mul)
open RationalBlockTriangular (determinant_transpose)
open RationalDivision (rationalEq_trans rationalEq_multiply_congr rationalEq_of_eq
  rationalEq_recode multiply_one_left)
open RationalBorderMetric (nonzero_of_abs)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalDualRetraction (integer_transpose)
open RationalIntegralBlocks (integer_mul)
open RationalMatrixAlgebra
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalUnimodularGram (abs_det)

variable {n : ℕ} {Γ : List (Fm PTm n)} {C H h : PTm n}

theorem trace_unit (ic : Γ ⊢[PRAAx] integerMatrix C h) (ih : Γ ⊢[PRAAx] integerMatrix H h)
    (cc : Γ ⊢[PRAAx] matEq (matMul C C h h h) (identityMat h) h h)
    (hk : Γ ⊢[PRAAx] rationalEq (scalarAbs (determinant H h)) (natCode one)) :
    let R := matMul (transpose C h h) H h h h
    Γ ⊢[PRAAx] integerMatrix R h ⋏ nonzero (determinant R h) ⋏
      rationalEq (scalarAbs (determinant R h)) (natCode one) := by
  intro R
  let T := transpose C h h
  have tc := rationalEq_trans (abs_congr (determinant_transpose C h)) (abs_det C C h ic ic cc)
  have ir := integer_mul (integer_transpose ic) ih
  have unit := rationalEq_trans (abs_congr (determinant_matMul (Γ := Γ) T H h))
    (rationalEq_trans (abs_mul _ _) (rationalEq_trans (rationalEq_multiply_congr tc hk)
      (rationalEq_trans (rationalEq_of_eq (multiply_one_left _)) (rationalEq_recode _))))
  exact .andI ir (.andI (nonzero_of_abs (le_refl one) unit) unit)

#print axioms trace_unit

end LeanProofs.IPRA.Analysis.RationalMetricGraph
