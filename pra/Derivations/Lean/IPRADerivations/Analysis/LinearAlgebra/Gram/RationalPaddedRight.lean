import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBasisEvaluatorAdditive
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBasisEvaluatorUnit

/-! # Restrict a scaled product to the unit columns -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalDivision (rationalEq_refl)
open RationalLocalInversion (scaleMat scaleMat_congr_matEq scaleMat_mul_right)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub)
open RationalStarAlgebraTraceForm (isRatAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a h A B J Z v N M : PTm n}

theorem restrict_product (alg : Γ ⊢[PRAAx] isRatAlg E a h)
    (eq : Γ ⊢[PRAAx] matEq (matSub (linear E A v N h) (linear E B v N h) (v*h) (N*h))
      (matMul Z (scaleMat (natCode M) (linear E J N N h) (N*h) (N*h)) (v*h) (N*h) (N*h))
      (v*h) (N*h)) :
    Γ ⊢[PRAAx] matEq (matSub A B (v*h) N)
      (matMul Z (scaleMat (natCode M) J (N*h) N) (v*h) (N*h) N) (v*h) N := by
  have diff := matEq_trans (linear_sub E A B v N h) eq
  refine matEq_trans (matEq_symm (linear_unit _ v N alg))
    (matEq_trans (matMul_congr_left (inject N h a) (v*h) (N*h) N diff) ?_)
  refine matEq_trans (matMul_assoc Z _ _ (v*h) (N*h) (N*h) N)
    (matMul_congr_right Z (v*h) (N*h) N ?_)
  exact matEq_trans (scaleMat_mul_right _ _ _ (N*h) (N*h) N)
    (scaleMat_congr_matEq (rationalEq_refl _) (linear_unit J N N alg))

#print axioms restrict_product

end LeanProofs.IPRA.Analysis.RationalSplitColumn
