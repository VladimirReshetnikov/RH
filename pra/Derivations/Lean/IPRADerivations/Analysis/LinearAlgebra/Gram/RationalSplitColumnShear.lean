import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGramShear

/-! # A shear of three row blocks

The two diagonal blocks in the lower right form another shear, so both
successive triangular determinant formulas contribute a factor of one. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open RationalArgmin (rationalEq)
open RationalBlockMatrices (hcatMat subst_hcatMat)
open RationalBlockTriangular (blockUpperTri subst_blockUpperTri matNeg subst_matNeg
  determinant_blockUpperTri)
open RationalDivision (multiply_one_left rationalEq_of_eq rationalEq_recode rationalEq_trans
  rationalEq_multiply_congr)
open RationalGaussianEmbedding (scalarOne)
open RationalGramShear (determinant_shear)
open RationalMatrixAlgebra (identityMat subst_identityMat determinant_identityMat)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def shear (D C B p b : PTm n) :=
  blockUpperTri (identityMat p) (hcatMat D (matNeg C p p) p b p)
    (blockUpperTri (identityMat b) (matNeg B b p) (identityMat p) b p) p (b+p)

ipra_subst shear [subst_blockUpperTri,subst_identityMat,subst_hcatMat,subst_matNeg]

theorem det_shear (D C B p b : PTm n) :
    Γ ⊢[PRAAx] rationalEq (determinant (shear D C B p b) (p+(b+p))) scalarOne :=
  rationalEq_trans (determinant_blockUpperTri _ _ _ _ _)
    (rationalEq_trans (rationalEq_multiply_congr (determinant_identityMat p)
      (determinant_shear _ b p))
      (rationalEq_trans (rationalEq_of_eq (multiply_one_left scalarOne)) (rationalEq_recode _)))

#print axioms det_shear

end LeanProofs.IPRA.Analysis.RationalSplitColumn
