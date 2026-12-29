import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockScanTrace
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockTraceSum
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFieldTraceTest
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixScalingLaws

/-! # The block trace of a field-linear projector

Pair the partial trace with any field scalar. Block elimination gives
the same pairing as the rank times the identity. If the difference
were nonzero, its inverse would itself be an admissible test. -/

set_option autoImplicit false
set_option maxHeartbeats 1220000
set_option maxRecDepth 21500

namespace LeanProofs.IPRA.Analysis.RationalBlockTrace

open_ipra


open GaussianRationalSyntheticBounds (natCode)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalBlockAlgebraDeterminant (isRatField isRatField_comm isRatField_zero_or_nonzero_inRegAlg
  isBlockAlgMat)
open RationalBlockRank (count weighted_trace_count)
open RationalDivision (rationalEq_of_eq rationalEq_trans rationalEq_refl)
open RationalIndependentColumns (idempotent equal_of_retraction_trace)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat scaleMat_mul_right scaleMat_congr_matEq)
open RationalMatrixTraceAndProjectors (matTrace matSub matEq_of_matSub_zero matTrace_congr_matEq
  matTrace_mul_cyclic matTrace_scale)
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_right)
open RationalStarAlgebraTraceForm (inRegAlg inRegAlg_id inRegAlg_scale inRegAlg_sub inRegAlg_ratInv)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E u m h A W : PTm n}

theorem partialTrace_pair (field : Γ ⊢[PRAAx] isRatField E u h)
    (ha : Γ ⊢[PRAAx] isBlockAlgMat E u m m h A)
    (q : Γ ⊢[PRAAx] idempotent A (m*h)) (hw : Γ ⊢[PRAAx] inRegAlg E u h W) :
    let B := scaleMat (natCode (count A m m h)) (identityMat h) h h
    Γ ⊢[PRAAx] rationalEq (matTrace (matMul (partialTrace A m h) W h h h) h)
      (matTrace (matMul B W h h h) h) := by
  let r := natCode (count A m m h)
  have e := matEq_trans (scaleMat_mul_right (Γ := Γ) r (identityMat h) W h h h)
    (scaleMat_congr_matEq (rationalEq_refl _) (matMul_id_left W h h))
  have lhs := (matTrace_mul_cyclic (Γ := Γ) (partialTrace A m h) W h h).eqTrans
    (trace_blockMetric_mul W A m h).eqSymm
  have rhs := (matTrace_congr_matEq e).eqTrans (matTrace_scale _ _ _)
  exact rationalEq_trans (rationalEq_of_eq lhs)
    (rationalEq_trans (weighted_trace_count field ha q hw) (rationalEq_of_eq rhs.eqSymm))

theorem partialTrace_projector (field : Γ ⊢[PRAAx] isRatField E u h)
    (ha : Γ ⊢[PRAAx] isBlockAlgMat E u m m h A)
    (q : Γ ⊢[PRAAx] idempotent A (m*h)) :
    Γ ⊢[PRAAx] matEq (partialTrace A m h)
      (scaleMat (natCode (count A m m h)) (identityMat h) h h) h h := by
  let B := scaleMat (natCode (count A m m h)) (identityMat h) h h
  let D := matSub (partialTrace A m h) B h h
  have alg := (isRatField_comm field).andE₁
  have reg := inRegAlg_sub (partialTrace_regular ha)
    (inRegAlg_scale (natCode (count A m m h)) (inRegAlg_id E u h alg))
  ipra_rcases isRatField_zero_or_nonzero_inRegAlg field reg as z | nz with [field,ha,q,alg,reg]
  · exact matEq_of_matSub_zero z
  have t := partialTrace_pair field ha q (inRegAlg_ratInv alg reg nz)
  refine equal_of_retraction_trace ?_ t
  exact matEq_trans (matMul_congr_left D h h h (ratInv_mul_right D h nz)) (matMul_id_left D h h)

#print axioms partialTrace_pair
#print axioms partialTrace_projector

end LeanProofs.IPRA.Analysis.RationalBlockTrace
