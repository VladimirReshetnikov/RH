import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderResidual
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalStarAlgebraTraceForm

/-! # Scaling a product with its conjugate

The regular representation and the map on coordinates are both linear.
The quadratic scaling formula therefore holds for arbitrary E and C. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSelectedTests

open_ipra
open GaussianRationalSyntheticBounds (natCode natCode_multiply natCode_congr)
open RationalBlockTriangular (matNeg matNeg_congr_matEq)
open RationalDivision (rationalEq_refl rationalEq_of_eq)
open RationalLocalExceptional (matMul_neg_right)
open RationalLocalInversion (scaleMat scaleMat_mul_left scaleMat_mul_right
  scaleMat_scaleMat scaleMat_congr_matEq)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (algMul algStar regRep_congr_matEq regRep_neg regRep_scale)
open private neg_product from IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderResidual

variable {n : ℕ} {Γ : List (Fm PTm n)} {x y h N : PTm n}

theorem star_scale (E C : PTm n)
    (eq : Γ ⊢[PRAAx] matEq x (matNeg (scaleMat (natCode N) y h one) h one) h one) :
    Γ ⊢[PRAAx] matEq (algMul E h x (algStar C h x))
      (scaleMat (natCode (pw N two)) (algMul E h y (algStar C h y)) h one) h one := by
  have left := matEq_trans (regRep_congr_matEq (E := E) eq)
    (matEq_trans (regRep_neg E h _) (matNeg_congr_matEq (regRep_scale _ E h y)))
  have right := matEq_trans (matMul_congr_right C h h one eq)
    (matEq_trans (matMul_neg_right C _ h h one) (matNeg_congr_matEq (scaleMat_mul_left _ C y h h one)))
  refine matEq_trans (matMul_congr_left (algStar C h x) h h one left) ?_
  refine matEq_trans (matMul_congr_right _ h h one right) ?_
  refine matEq_trans (neg_product _ _ h h one) ?_
  refine matEq_trans (scaleMat_mul_right _ _ _ h h one) ?_
  refine matEq_trans (scaleMat_congr_matEq (rationalEq_refl _) (scaleMat_mul_left _ _ _ h h one)) ?_
  exact matEq_trans (scaleMat_scaleMat _ _ _ h one) (scaleMat_congr_matEq
    (rationalEq_of_eq ((natCode_multiply N N).eqTrans (natCode_congr (Common.pw_two N).eqSymm)))
    (matEq_refl _ h one))

#print axioms star_scale

end LeanProofs.IPRA.Analysis.RationalSelectedTests
