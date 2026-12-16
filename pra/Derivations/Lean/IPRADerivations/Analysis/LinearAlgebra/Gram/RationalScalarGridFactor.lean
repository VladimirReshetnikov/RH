import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGridWitnessRead
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockAlgebraDeterminant

/-! # Separating the block metric from the regular representation of a grid quotient -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalGrid

open_ipra
open RationalBlockAlgebraDeterminant (isBlockAlgMat)
open RationalBlockSchur (blk subst_blk matEq_of_blk)
open RationalCosetCode (Family)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (regRep isRatAlg subst_isRatAlg subst_inRegAlg
  inRegAlg_regRep inRegAlg_congr_matEq blockMetric subst_blockMetric blk_mul_blockMetric_left)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a x N i j : PTm n}

def regularPart (F : Family) (E N x y : PTm n) :=
  quotient F E (identityMat (inst1 F.width x)) N x y

ipra_subst regularPart [subst_quotient,subst_identityMat,subst_inst1]

theorem regularPart_at (F : Family) (E x y : PTm n)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    let h := inst1 F.width x
    Γ ⊢[PRAAx] matEq (blk (regularPart F E N x y) i j h)
      (regRep E h (point F (N*i+j) x y)) h h :=
  matEq_trans (quotient_at F E (identityMat (inst1 F.width x)) x y hi hj) (matMul_id_left _ _ _)

theorem quotient_factor (F : Family) (E L N x y : PTm n) :
    let h := inst1 F.width x
    let p := N*h
    Γ ⊢[PRAAx] matEq (quotient F E L N x y)
      (matMul (blockMetric L N h) (regularPart F E N x y) p p p) p p := by
  intro h p
  apply matEq_of_blk _ _ N N h
  unfold p h
  ipra_enter [hi,hj] using [subst_matEq,subst_blk,subst_quotient,subst_regularPart,
    subst_matMul,subst_blockMetric,subst_inst1]
  refine matEq_trans (quotient_at F _ _ _ _ hi hj) (matEq_symm ?_)
  exact matEq_trans (blk_mul_blockMetric_left _ _ _ _ _ _ _ hi hj)
    (matMul_congr_right _ _ _ _ (regularPart_at F _ _ _ hi hj))

theorem regularPart_block (F : Family) (N y : PTm n)
    (alg : Γ ⊢[PRAAx] isRatAlg E a (inst1 F.width x)) :
    Γ ⊢[PRAAx] isBlockAlgMat E a N N (inst1 F.width x) (regularPart F E N x y) := by
  unfold isBlockAlgMat
  ipra_enter [hi,hj] with [alg] using [subst_isRatAlg,subst_inst1,subst_inRegAlg,subst_blk,
    subst_regularPart]
  exact inRegAlg_congr_matEq (matEq_symm (regularPart_at F _ _ _ hi hj))
    (inRegAlg_regRep _ _ _ _ alg)

#print axioms regularPart_at
#print axioms quotient_factor
#print axioms regularPart_block

end LeanProofs.IPRA.Analysis.RationalGrid
