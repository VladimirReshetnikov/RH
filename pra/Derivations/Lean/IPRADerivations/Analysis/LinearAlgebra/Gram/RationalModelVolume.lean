import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameMeasure
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGraphModel
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalHyperVolume

/-! # Absolute determinant of a graph model

The hyperbolic block has unit volume and negating the border
leaves its Gram matrix unchanged. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open GaussianRationalL1 (scalarAbs)
open RationalAbsoluteProduct (abs_congr abs_mul)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalBlockMatrices (blockDiagMat determinant_blockDiag)
open RationalBlockTriangular (matNeg)
open RationalDivision (rationalEq_trans rationalEq_symm rationalEq_multiply_congr rationalEq_refl
  rationalEq_of_eq multiply_one_right rationalEq_recode)
open RationalMatrixAlgebra (identityMat)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem block_volume (J C p h : PTm n) :
    Γ ⊢[PRAAx] rationalEq (scalarAbs (determinant (blockDiagMat J C p h) (p+h)))
      (multiply (scalarAbs (determinant J p)) (scalarAbs (determinant C h))) :=
  rationalEq_trans (abs_congr (determinant_blockDiag J C p h)) (abs_mul _ _)

namespace Coordinates

theorem model_volume (J C p h r : PTm n) :
    Γ ⊢[PRAAx] rationalEq (scalarAbs (determinant (model J C p h r) (p+h+(r+r))))
      (scalarAbs (determinant (blockDiagMat J C p h) (p+h))) := by
  have sign := volume_of_gram (gram_neg (Γ := Γ) (identityMat h) C h h)
  have pair := rationalEq_trans (block_volume J (matNeg C h h) p h)
    (rationalEq_trans (rationalEq_multiply_congr (rationalEq_refl _) sign)
      (rationalEq_symm (block_volume J C p h)))
  refine rationalEq_trans (block_volume _ _ (p+h) (r+r))
    (rationalEq_trans (rationalEq_multiply_congr pair (hyper_volume r)) ?_)
  exact rationalEq_trans (rationalEq_of_eq (multiply_one_right _)) (rationalEq_recode _)

#print axioms model_volume

end Coordinates

end LeanProofs.IPRA.Analysis.RationalMetricGraph
