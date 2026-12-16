import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLiftMeasure
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderComplement

/-! # Nonsingular diagonal blocks after a unimodular change of columns -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open GaussianRationalL1 (scalarAbs)
open GaussianRationalSyntheticBounds (natCode)
open RationalAbsoluteProduct (abs_mul abs_congr)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalBlockMatrices (vcatMat hcatMat)
open RationalBlockTriangular (zeroMat)
open RationalBorderMetric (nonzero_of_abs)
open RationalDivision (rationalEq_trans rationalEq_symm rationalEq_multiply_congr rationalEq_refl
  rationalEq_of_eq multiply_one_right rationalEq_recode)
open RationalLocalSmith (nonzero_multiply_iff)
open RationalMatrixAlgebra
open RationalPrimeValuation (nonzero)
open RationalPrimeValuationOrder (nonzero_of_rationalEq)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {R B W V a b d : PTm n}

theorem lift_rank (dim : Γ ⊢[PRAAx] d ≐ a+b)
    (nz : Γ ⊢[PRAAx] nonzero (determinant (vcatMat R B a b d) d))
    (ker : Γ ⊢[PRAAx] matEq (matMul R V a d b) (zeroMat a b) a b)
    (unit : Γ ⊢[PRAAx] rationalEq (scalarAbs (determinant (hcatMat W V d a b) d)) (natCode one)) :
    Γ ⊢[PRAAx] nonzero (determinant (matMul R W a d a) a) ⋏
      nonzero (determinant (matMul B V b d b) b) ⋏
      rationalEq (scalarAbs (determinant (vcatMat R B a b d) d))
        (multiply (scalarAbs (determinant (matMul R W a d a) a))
          (scalarAbs (determinant (matMul B V b d b) b))) := by
  let D := determinant (vcatMat R B a b d) d
  let P := determinant (hcatMat W V d a b) d
  have split := lift_measure (B := B) (W := W) dim ker
  have prod := (nonzero_multiply_iff D P).iffMpr (.andI nz (nonzero_of_abs (le_refl one) unit))
  have blocks := (nonzero_multiply_iff _ _).iffMp (nonzero_of_rationalEq prod (rationalEq_symm split))
  refine .andI blocks.andE₁ (.andI blocks.andE₂ ?_)
  have keep := rationalEq_trans (abs_mul (Γ := Γ) D P)
    (rationalEq_trans (rationalEq_multiply_congr (rationalEq_refl _) unit)
      (rationalEq_trans (rationalEq_of_eq (multiply_one_right _)) (rationalEq_recode _)))
  exact rationalEq_trans (rationalEq_symm keep) (rationalEq_trans (abs_congr split) (abs_mul _ _))

#print axioms lift_rank

end LeanProofs.IPRA.Analysis.RationalMetricGraph
