import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalIntegralPlane
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalJacobi
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftChainExchange

/-! # Changing from a diagonal form to a plane basis

In a form with diagonal blocks T and −C, replace the first block
of basis vectors by the columns of (A,Q). The new block is isotropic
and pairs with the unchanged last block by −T.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.Analysis.RationalIntegralPlane

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalBlockMatrices (blockDiagMat)
open RationalBlockPartitions (blocks subst_blocks)
open RationalBlockTriangular (blockLowerTri matNeg zeroMat matAdd_congr_matEq
  transpose_identityMat matMul_zero_left matMul_zero_right matAdd_zero_left
  matAdd_neg_cancel matMul_blockDiag_blockLowerTri matEq_blockLowerTri
  matEq_blockUpperTri transpose_blockLowerTri matNeg_congr_matEq subst_matNeg subst_zeroMat)
open RationalLiftChainExchange (matMul_congr_matEq)
open RationalLocalExceptional (matMul_neg_left matMul_neg_right)
open RationalLocalJacobi (blocks_mul_blocks matEq_blocks)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)

variable {n : ℕ} {Γ : List (Fm PTm n)} {T C A Q h : PTm n}

def paired (T C h : PTm n) :=
  blocks (zeroMat h h) (matNeg T h h) (matNeg T h h) (matNeg C h h) h h h h

ipra_subst paired [subst_blocks,subst_zeroMat,subst_matNeg]

theorem plane_gram
    (left : Γ ⊢[PRAAx] matEq (matMul C Q h h h) T h h)
    (right : Γ ⊢[PRAAx] matEq (matMul (transpose Q h h) C h h h) T h h)
    (iso : Γ ⊢[PRAAx] matEq (metricGram T A h h) (matMul (transpose Q h h) T h h h) h h) :
    Γ ⊢[PRAAx] matEq (metricGram (blockDiagMat T (matNeg C h h) h h)
      (blockLowerTri A Q (identityMat h) h h) (h+h) (h+h)) (paired T C h) (h+h) (h+h) := by
  let I := identityMat h
  let Z := zeroMat h h
  let U := transpose A h h
  let V := transpose Q h h
  let D := matNeg C h h
  let B := matNeg T h h
  let Y := matMul T A h h h
  have adj := matEq_trans (transpose_blockLowerTri (Γ := Γ) A Q I h h)
    (matEq_blockUpperTri (matEq_refl U h h) (matEq_refl V h h) (transpose_identityMat h))
  have prod := matEq_trans (matMul_blockDiag_blockLowerTri T D A Q I h h)
    (matEq_blockLowerTri (matEq_refl Y h h)
      (matEq_trans (matMul_neg_left C Q h h h) (matNeg_congr_matEq left)) (matMul_id_right D h h))
  refine matEq_trans (matMul_assoc _ _ _ (h+h) (h+h) (h+h) (h+h)) ?_
  refine matEq_trans (matMul_congr_matEq adj prod) ?_
  refine matEq_trans (blocks_mul_blocks U V Z I Y Z B D h h h h h h) (matEq_blocks ?_ ?_ ?_ ?_)
  · have first := matEq_trans (matEq_symm (matMul_assoc U T A h h h h)) iso
    exact matEq_trans (matAdd_congr_matEq first (matMul_neg_right V T h h h))
      (matAdd_neg_cancel _ h h)
  · exact matEq_trans (matAdd_congr_matEq (matMul_zero_right h h h U)
      (matEq_trans (matMul_neg_right V C h h h) (matNeg_congr_matEq right))) (matAdd_zero_left _ h h)
  · exact matEq_trans (matAdd_congr_matEq (matMul_zero_left h h h Y) (matMul_id_left B h h))
      (matAdd_zero_left _ h h)
  exact matEq_trans (matAdd_congr_matEq (matMul_zero_left h h h Z) (matMul_id_left D h h))
    (matAdd_zero_left _ h h)

#print axioms plane_gram

end LeanProofs.IPRA.Analysis.RationalIntegralPlane
