import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalStarDifference
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalStarScale

/-! # The difference of two scaled conjugate products -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalCoupled

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockTriangular (matNeg matNeg_congr_matEq)
open RationalDivision (rationalEq_refl)
open RationalLocalExceptional (matMul_neg_left)
open RationalLocalInversion (scaleMat scaleMat_mul_right scaleMat_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub matSub_congr_matEq)
open RationalSelectedTests (star_difference star_scale)
open RationalStarAlgebraTraceForm (isStarAlg algMul algStar regRep_neg regRep_scale)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a C h x δ ε : PTm n}

theorem scaled_coordinate (N : PTm n) (coord : Γ ⊢[PRAAx] matEq ε (algMul E h x δ) h one) :
    Γ ⊢[PRAAx] matEq (algMul E h (matNeg (scaleMat (natCode N) x h one) h one) δ)
      (matNeg (scaleMat (natCode N) ε h one) h one) h one := by
  refine matEq_trans (matMul_congr_left δ h h one (regRep_neg E h _)) ?_
  refine matEq_trans (matMul_neg_left _ δ h h one) (matNeg_congr_matEq ?_)
  exact matEq_trans (matMul_congr_left δ h h one (regRep_scale _ E h x))
    (matEq_trans (scaleMat_mul_right _ _ δ h h one)
      (scaleMat_congr_matEq (rationalEq_refl _) (matEq_symm coord)))

theorem coupled_star (N : PTm n) (star : Γ ⊢[PRAAx] isStarAlg E a C h)
    (coord : Γ ⊢[PRAAx] matEq ε (algMul E h x δ) h one) :
    let u := matNeg (scaleMat (natCode N) x h one) h one
    Γ ⊢[PRAAx] matEq (algMul E h (matSub a (algMul E h (algStar C h u) u) h one)
      (algMul E h δ (algStar C h δ)))
      (matSub (algMul E h δ (algStar C h δ))
        (scaleMat (natCode (pw N two)) (algMul E h ε (algStar C h ε)) h one) h one) h one := by
  intro u
  exact matEq_trans (star_difference star u δ) (matSub_congr_matEq (matEq_refl _ h one)
    (star_scale E C (scaled_coordinate N coord)))

#print axioms coupled_star

end LeanProofs.IPRA.Analysis.RationalCoupled
