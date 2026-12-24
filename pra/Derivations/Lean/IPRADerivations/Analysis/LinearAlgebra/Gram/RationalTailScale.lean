import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCosetVolume
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDeterminantTransfer
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralInverse

/-! # Scaling the last rows of an integral square matrix -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.Analysis.RationalTailScale

open_ipra
open RationalAbsoluteProduct (abs_congr)
open RationalBlockMatrices (blockDiagMat subst_blockDiagMat determinant_blockDiag_id_left)
open RationalBorderScale (border subst_border border_abs)
open RationalCosetCode (weight_mul)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalDeterminantTransfer (absolute_weight)
open RationalDivision (rationalEq_symm rationalEq_trans)
open RationalIntegralAdjugate (weight)
open RationalIntegralBlocks (integer_block integer_identity integer_border integer_mul)
open RationalMatrixAlgebra (identityMat subst_identityMat matMul subst_matMul)
open RationalOrderLaws (natCode_inj)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G a b : PTm n}

def scale (a b s : PTm n) := blockDiagMat (identityMat a) (border s b) a b

def matrix (G a b s : PTm n) := matMul (scale a b s) G (a+b) (a+b) (a+b)

ipra_subst scale [subst_blockDiagMat,subst_identityMat,subst_border]
ipra_subst matrix [subst_matMul,subst_scale]

theorem integer_scale (a b s : PTm n) :
    Γ ⊢[PRAAx] integerMatrix (scale a b s) (a+b) :=
  integer_block (integer_identity a) (integer_border s b)

theorem weight_scale (a b s : PTm n) :
    Γ ⊢[PRAAx] weight (scale a b s) (a+b) ≐ pw s b :=
  natCode_inj (rationalEq_trans (rationalEq_symm (absolute_weight (integer_scale a b s)))
    (rationalEq_trans (abs_congr (determinant_blockDiag_id_left (border s b) a b))
      (border_abs s b)))

theorem integer_matrix (s : PTm n) (ig : Γ ⊢[PRAAx] integerMatrix G (a+b)) :
    Γ ⊢[PRAAx] integerMatrix (matrix G a b s) (a+b) :=
  integer_mul (integer_scale a b s) ig

theorem weight_matrix (s : PTm n) (ig : Γ ⊢[PRAAx] integerMatrix G (a+b)) :
    Γ ⊢[PRAAx] weight (matrix G a b s) (a+b) ≐ pw s b * weight G (a+b) :=
  (weight_mul (integer_scale a b s) ig).eqSymm.eqTrans
    (congrMul (weight_scale a b s) (.eqRefl _))

#print axioms subst_scale
#print axioms subst_matrix
#print axioms integer_scale
#print axioms weight_scale
#print axioms integer_matrix
#print axioms weight_matrix

end LeanProofs.IPRA.Analysis.RationalTailScale
