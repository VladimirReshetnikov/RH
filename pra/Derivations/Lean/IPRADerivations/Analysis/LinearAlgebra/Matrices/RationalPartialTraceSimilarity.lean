import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockAction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockTraceSum
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalConjugateWeight
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFieldTraceTest

/-! # Invariance of the partial trace under field-linear similarity

The intertwiner commutes with every regular scalar, so conjugation
preserves all scalar trace pairings. Testing with the inverse of a
nonzero difference separates the two partial traces. -/

set_option autoImplicit false
set_option maxHeartbeats 1140000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.Analysis.RationalBlockTrace

open_ipra

open RationalBlockAlgebraDeterminant (isRatField isRatField_comm isRatField_zero_or_nonzero_inRegAlg
  isBlockAlgMat)
open RationalBlockRank (reg_commute)
open RationalDivision (rationalEq_of_eq)
open RationalIndependentColumns (equal_of_retraction_trace)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace matSub matEq_of_matSub_zero
  matTrace_mul_cyclic trace_conjugate_of_commute)
open RationalPositiveDefiniteInverse (ratInv_mul_right)
open RationalStarAlgebraTraceForm (inRegAlg inRegAlg_sub inRegAlg_ratInv)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E u m h A B V W D : PTm n}

theorem partialTrace_similar_pair (field : Γ ⊢[PRAAx] isRatField E u h)
    (hv : Γ ⊢[PRAAx] isBlockAlgMat E u m m h V)
    (link : Γ ⊢[PRAAx] matEq (matMul A V (m*h) (m*h) (m*h)) (matMul V B (m*h) (m*h) (m*h)) (m*h) (m*h))
    (vw : Γ ⊢[PRAAx] matEq (matMul V W (m*h) (m*h) (m*h)) (identityMat (m*h)) (m*h) (m*h))
    (wv : Γ ⊢[PRAAx] matEq (matMul W V (m*h) (m*h) (m*h)) (identityMat (m*h)) (m*h) (m*h))
    (hd : Γ ⊢[PRAAx] inRegAlg E u h D) :
    Γ ⊢[PRAAx] matTrace (matMul (partialTrace A m h) D h h h) h ≐
      matTrace (matMul (partialTrace B m h) D h h h) h := by
  have conj := matEq_trans (matEq_symm (matMul_inverse_pair_right A (m*h) vw))
    (matMul_congr_left W (m*h) (m*h) (m*h) link)
  have comm := reg_commute (isRatField_comm field) hd hv
  exact ipra_chain [matTrace_mul_cyclic (partialTrace A m h) D h h,
    ← trace_blockMetric_mul D A m h,trace_conjugate_of_commute comm wv conj,
    trace_blockMetric_mul D B m h,matTrace_mul_cyclic D (partialTrace B m h) h h]

theorem partialTrace_similar (field : Γ ⊢[PRAAx] isRatField E u h)
    (ha : Γ ⊢[PRAAx] isBlockAlgMat E u m m h A)
    (hb : Γ ⊢[PRAAx] isBlockAlgMat E u m m h B)
    (hv : Γ ⊢[PRAAx] isBlockAlgMat E u m m h V)
    (link : Γ ⊢[PRAAx] matEq (matMul A V (m*h) (m*h) (m*h)) (matMul V B (m*h) (m*h) (m*h)) (m*h) (m*h))
    (vw : Γ ⊢[PRAAx] matEq (matMul V W (m*h) (m*h) (m*h)) (identityMat (m*h)) (m*h) (m*h))
    (wv : Γ ⊢[PRAAx] matEq (matMul W V (m*h) (m*h) (m*h)) (identityMat (m*h)) (m*h) (m*h)) :
    Γ ⊢[PRAAx] matEq (partialTrace A m h) (partialTrace B m h) h h := by
  let X := matSub (partialTrace A m h) (partialTrace B m h) h h
  have alg := (isRatField_comm field).andE₁
  have reg := inRegAlg_sub (partialTrace_regular ha) (partialTrace_regular hb)
  ipra_rcases isRatField_zero_or_nonzero_inRegAlg field reg as z | nz
    with [field,hv,link,vw,wv,alg,reg]
  · exact matEq_of_matSub_zero z
  have t := partialTrace_similar_pair field hv link vw wv (inRegAlg_ratInv alg reg nz)
  refine equal_of_retraction_trace ?_ (rationalEq_of_eq t)
  exact matEq_trans (matMul_congr_left X h h h (ratInv_mul_right X h nz)) (matMul_id_left X h h)

#print axioms partialTrace_similar_pair
#print axioms partialTrace_similar

end LeanProofs.IPRA.Analysis.RationalBlockTrace
