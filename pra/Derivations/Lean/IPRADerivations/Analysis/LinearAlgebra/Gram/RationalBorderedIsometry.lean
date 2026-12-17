import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalBorderedColumns
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalUnimodularGram
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalIsometryVolume
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralProduct

/-! # An integral matrix with a scaled isometry on the final columns

The change of columns can have rational entries. Only the original
matrix has to be integral to obtain the exact numerator formula. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Analysis.RationalBorderedColumns

open_ipra
open GaussianRationalSyntheticBounds (natCode_multiply)
open PairedDiscriminants (magnitude)
open RationalAbsoluteProduct (abs_congr abs_mul)
open RationalBlockMatrices (vcatMat)
open RationalBlockTriangular (zeroMat)
open RationalBorderScale (border border_abs)
open RationalDeterminantPrimeIntegral (integerMatrix determinant_denominator_one)
open RationalDivision (rationalEq_trans rationalEq_symm rationalEq_of_eq rationalEq_multiply_congr)
open RationalIntegralBlocks (integer_mul integer_identity integer_zero integer_vcat integer_hcat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalMetricGraph (chart_isometry_volume)
open RationalOrthogonalBasis (natCode_inj)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open private abs_integer from IPRADerivations.Analysis.LinearAlgebra.Gram.RationalUnimodularGram

variable {n : ℕ} {Γ : List (Fm PTm n)} {W Y G U N j h : PTm n}

theorem integer_leading (iw : Γ ⊢[PRAAx] integerMatrix W (j+h)) :
    Γ ⊢[PRAAx] integerMatrix (leading W j h) j :=
  integer_mul (integer_hcat (integer_identity j) (integer_zero j h))
    (integer_mul iw (integer_vcat (integer_identity j) (integer_zero h j)))

theorem magnitude_of_isometry (iw : Γ ⊢[PRAAx] integerMatrix W (j+h))
    (nz : Γ ⊢[PRAAx] nonzero (determinant G h))
    (iso : Γ ⊢[PRAAx] matEq (metricGram G U h h) G h h)
    (last : Γ ⊢[PRAAx] matEq (matMul W (vcatMat Y (identityMat h) j h h) (j+h) (j+h) h)
      (vcatMat (zeroMat j h) (matMul (border N h) U h h h) j h h) (j+h) h) :
    Γ ⊢[PRAAx] magnitude (determinant W (j+h)) ≐
      magnitude (determinant (leading W j h) j)*pw N h := by
  have a := abs_integer _ (determinant_denominator_one _ _ (integer_leading iw))
  have b := rationalEq_trans (chart_isometry_volume (border N h) nz iso) (border_abs N h)
  have w := abs_integer _ (determinant_denominator_one _ _ iw)
  exact natCode_inj (rationalEq_trans (rationalEq_symm w)
    (rationalEq_trans (abs_congr (determinant_of_last last))
      (rationalEq_trans (abs_mul _ _) (rationalEq_trans (rationalEq_multiply_congr a b)
        (rationalEq_of_eq (natCode_multiply _ _))))))

theorem nonzero_of_magnitude {x y : PTm n} (hn : Γ ⊢[PRAAx] le one N)
    (hy : Γ ⊢[PRAAx] nonzero y)
    (mag : Γ ⊢[PRAAx] magnitude x ≐ magnitude y*pw N h) : Γ ⊢[PRAAx] nonzero x :=
  le_congr (.eqRefl _) mag.eqSymm (Common.one_le_mul _ _ hy (pw_one_le hn h))

#print axioms integer_leading
#print axioms magnitude_of_isometry
#print axioms nonzero_of_magnitude

end LeanProofs.IPRA.Analysis.RationalBorderedColumns
