import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderScale
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalStarAlgebraTraceForm

/-! # Right multiplication by a negative scalar border

The regular representation and conjugation both commute with scaling,
without any assumption on the trace form. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalCoupled

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockTriangular (matNeg matNeg_congr_matEq)
open RationalBorderScale (border)
open RationalDivision (rationalEq_refl)
open RationalLocalExceptional (matMul_neg_right)
open RationalLocalInversion (scaleMat scaleMat_mul_left scaleMat_congr_matEq)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (regRep algStar regRep_scale regRep_neg regRep_congr_matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E h B x : PTm n}

theorem regRep_neg_border (E h x N : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (regRep E h x) (matNeg (border N h) h h) h h h)
      (regRep E h (matNeg (scaleMat (natCode N) x h one) h one)) h h := by
  have scale := matEq_trans (scaleMat_mul_left (Γ := Γ) (natCode N) (regRep E h x) (identityMat h) h h h)
    (scaleMat_congr_matEq (rationalEq_refl _) (matMul_id_right _ h h))
  exact matEq_trans (matMul_neg_right _ _ h h h)
    (matEq_trans (matNeg_congr_matEq (matEq_trans scale (matEq_symm (regRep_scale _ E h x))))
      (matEq_symm (regRep_neg E h _)))

theorem coupled_scale (N C : PTm n) (coord : Γ ⊢[PRAAx] matEq B (regRep E h x) h h) :
    let u := matNeg (scaleMat (natCode N) x h one) h one
    let D := matNeg (border N h) h h
    Γ ⊢[PRAAx] matEq (matMul B D h h h) (regRep E h u) h h ⋏
      matEq (matMul (regRep E h (algStar C h x)) D h h h) (regRep E h (algStar C h u)) h h := by
  intro u D
  have conj := matEq_trans (matMul_neg_right (Γ := Γ) C (scaleMat (natCode N) x h one) h h one)
    (matNeg_congr_matEq (scaleMat_mul_left _ C x h h one))
  exact .andI (matEq_trans (matMul_congr_left D h h h coord) (regRep_neg_border E h x N))
    (matEq_trans (regRep_neg_border E h (algStar C h x) N) (regRep_congr_matEq (matEq_symm conj)))

#print axioms regRep_neg_border
#print axioms coupled_scale

end LeanProofs.IPRA.Analysis.RationalCoupled
