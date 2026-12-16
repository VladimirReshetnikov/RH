import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalColumnShear
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPairBlocks

/-! # Determinant of two blocks with a common scale

Subtracting the first block column times U from the second leaves
a block lower triangular matrix with diagonal blocks I and I − VU. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSelectedTests

open_ipra
open GaussianRationalSyntheticBounds (natCode natCode_congr)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalBlockMatrices (hcatMat)
open RationalBlockTriangular (blockUpperTri blockLowerTri matNeg matAdd_congr_matEq
  matAdd_comm matAdd_neg_cancel matEq_vcatMat matEq_hcatMat matMul_vcat_left
  determinant_blockLowerTri_id_left)
open RationalColumnShear (column_shear)
open RationalDeterminantPrimeIntegral (power_natCode)
open RationalDivision (multiply_one_right rationalEq_of_eq rationalEq_recode rationalEq_refl
  rationalEq_trans rationalEq_symm rationalEq_multiply_congr)
open RationalGramShear (determinant_shear)
open RationalLocalExceptional (matMul_neg_right)
open RationalLocalInversion (scaleMat determinant_scaleMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem pair_blocks_det (U V h : PTm n) :
    Γ ⊢[PRAAx] rationalEq (determinant (pairBlocks U V h) (h+h))
      (determinant (matSub (identityMat h) (matMul V U h h h) h h) h) := by
  let I := identityMat h
  let S := blockUpperTri I (matNeg U h h) I h h
  let D := matSub I (matMul V U h h h) h h
  let F := pairBlocks U V h
  have shear : Γ ⊢[PRAAx] matEq (matMul F S (h+h) (h+h) (h+h))
      (blockLowerTri I V D h h) (h+h) (h+h) := by
    refine matEq_trans (matMul_vcat_left (hcatMat I U h h h) (hcatMat V I h h h)
      S h h (h+h) (h+h)) (matEq_vcatMat ?_ ?_)
    · refine matEq_trans (column_shear I U _ h h h) (matEq_hcatMat (matEq_refl I h h) ?_)
      exact matEq_trans (matAdd_congr_matEq (matMul_id_left _ h h) (matEq_refl U h h))
        (matEq_trans (matAdd_comm _ U h h) (matAdd_neg_cancel U h h))
    · refine matEq_trans (column_shear V I _ h h h) (matEq_hcatMat (matEq_refl V h h) ?_)
      exact matEq_trans (matAdd_congr_matEq (matMul_neg_right V U h h h) (matEq_refl I h h))
        (matAdd_comm _ I h h)
  have eq := rationalEq_trans (determinant_matMul (Γ := Γ) F S (h+h))
    (rationalEq_trans (rationalEq_multiply_congr (rationalEq_refl _) (determinant_shear _ h h))
      (rationalEq_trans (rationalEq_of_eq (multiply_one_right _)) (rationalEq_recode _)))
  exact rationalEq_trans (rationalEq_symm eq) (rationalEq_trans
    (determinant_congr_matEq _ _ _ shear) (determinant_blockLowerTri_id_left V D h h))

theorem pair_det {B N U V h : PTm n}
    (eq : Γ ⊢[PRAAx] matEq B (scaleMat (natCode N) (pairBlocks U V h) (two*h) (two*h))
      (two*h) (two*h)) :
    Γ ⊢[PRAAx] rationalEq (determinant B (two*h))
      (multiply (natCode (pw (pw N h) two))
        (determinant (matSub (identityMat h) (matMul V U h h h) h h) h)) := by
  have dim : Γ ⊢[PRAAx] two*h ≐ h+h := by ipra_ring
  refine rationalEq_trans (determinant_congr_matEq _ _ _ eq)
    (rationalEq_trans (determinant_scaleMat _ _ _) (rationalEq_multiply_congr ?_ ?_))
  · exact rationalEq_of_eq ((power_natCode _ _).eqTrans (natCode_congr
      ((Common.pw_double N h).eqTrans (Common.pw_two _).eqSymm)))
  · exact rationalEq_trans (rationalEq_of_eq (determinant_congr (.eqRefl _) dim))
      (pair_blocks_det U V h)

#print axioms pair_blocks_det
#print axioms pair_det

end LeanProofs.IPRA.Analysis.RationalSelectedTests
