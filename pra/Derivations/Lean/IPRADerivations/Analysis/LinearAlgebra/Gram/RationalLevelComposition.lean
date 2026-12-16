import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEichlerMap

/-! # Multiplying transformations at a common level

In (I + M A)(I + M B) the correction after removing M is A + B + M A B.
This formula also applies when the level is zero. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalBlockTriangular (matAdd subst_matAdd matAdd_congr_matEq matAdd_assoc)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalDivision (rationalEq_refl)
open RationalImageTransport (integer_scale)
open RationalIntegralBlocks (integer_add integer_mul)
open RationalLocalExceptional (matMul_add_right matMul_add_left scaleMat_add)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_mul_left scaleMat_mul_right scaleMat_congr_matEq)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {W U V A B M q : PTm n}

def levelProduct (A B M q : PTm n) :=
  matAdd A (matAdd B (scaleMat (natCode M) (matMul A B q q q) q q) q q) q q

ipra_subst levelProduct [subst_matAdd,subst_scaleMat,subst_natCode,subst_matMul]

theorem level_product (l : Γ ⊢[PRAAx] special W U A M q) (r : Γ ⊢[PRAAx] special W V B M q) :
    Γ ⊢[PRAAx] integerMatrix (levelProduct A B M q) q ⋏
      matEq (matMul U V q q q) (matAdd (identityMat q) (scaleMat (natCode M) (levelProduct A B M q) q q) q q) q q := by
  refine .andI (integer_add l.andE₁ (integer_add r.andE₁ (integer_scale M (integer_mul l.andE₁ r.andE₁)))) ?_
  let s := natCode M
  have ub := matEq_trans (matMul_congr_left B q q q l.andE₂.andE₁)
    (matEq_trans (matMul_add_left _ _ B q q q)
      (matAdd_congr_matEq (matMul_id_left B q q) (scaleMat_mul_right s A B q q q)))
  have term := matEq_trans (scaleMat_mul_left s U B q q q)
    (scaleMat_congr_matEq (rationalEq_refl _) ub)
  refine matEq_trans (matMul_congr_right U q q q r.andE₂.andE₁)
    (matEq_trans (matMul_add_right U _ _ q q q) ?_)
  refine matEq_trans (matAdd_congr_matEq (matEq_trans (matMul_id_right U q q) l.andE₂.andE₁) term)
    (matEq_trans (matAdd_assoc _ _ _ q q) ?_)
  exact matAdd_congr_matEq (matEq_refl _ q q) (matEq_symm (scaleMat_add s A _ q q))

#print axioms level_product

end LeanProofs.IPRA.Analysis.RationalSplitColumn
