import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTailKernel
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPairingRetraction

/-! # A graph containing the kernel of a rectangular matrix

If the first j columns have a left inverse, every kernel vector
is determined by its last k coordinates. Hence any k independent
kernel vectors give an invertible matrix in those coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 540000

namespace LeanProofs.IPRA.Analysis.RationalBorderedColumns

open_ipra
open RationalBlockMatrices (subMat)
open RationalBlockPartitions (lower)
open RationalBlockTriangular (zeroMat matNeg matEq_hcatMat matAdd_neg_cancel matMul_zero_right)
open RationalLocalDefect (matEq_hcat_subMat matEq_eq_matNeg_of_matAdd_zero)
open RationalMatrixAlgebra
open RationalMetricPairing (nonzero_det_of_left_inverse)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P R Z L d j k m : PTm n}

def graphRows (R P j k d : PTm n) :=
  matNeg (subMat (matMul R P j d (j+k)) zero j j k) j k

theorem graph_on_kernel
    (left : Γ ⊢[PRAAx] matEq (matMul R (matMul P (initial j k) d (j+k) j) j d j)
      (identityMat j) j j)
    (ker : Γ ⊢[PRAAx] matEq (matMul P Z d (j+k) m) (zeroMat d m) d m) :
    let V := matMul (lower j k) Z k (j+k) m
    Γ ⊢[PRAAx] matEq (matMul (tailBlock (graphRows R P j k d) j k) V (j+k) k m) Z (j+k) m := by
  let H := matMul R P j d (j+k)
  have fst := matEq_trans (matEq_symm (first_columns (Γ := Γ) H j j k))
    (matEq_trans (matMul_assoc R P (initial j k) j d (j+k) j) left)
  have snd := matEq_eq_matNeg_of_matAdd_zero (matAdd_neg_cancel (Γ := Γ) (subMat H zero j j k) j k)
  have form := matEq_trans (matEq_hcat_subMat H j j k) (matEq_hcatMat fst snd)
  exact recover_kernel (matEq_trans (matMul_congr_left Z _ _ _ (matEq_symm form))
    (matEq_trans (matMul_assoc R P Z j d (j+k) m)
      (matEq_trans (matMul_congr_right R _ _ _ ker) (matMul_zero_right _ _ _ _))))

theorem invertible_tail
    (left : Γ ⊢[PRAAx] matEq (matMul R (matMul P (initial j k) d (j+k) j) j d j)
      (identityMat j) j j)
    (ker : Γ ⊢[PRAAx] matEq (matMul P Z d (j+k) k) (zeroMat d k) d k)
    (ind : Γ ⊢[PRAAx] matEq (matMul L Z k (j+k) k) (identityMat k) k k) :
    Γ ⊢[PRAAx] nonzero (determinant (matMul (lower j k) Z k (j+k) k) k) := by
  let A := tailBlock (graphRows R P j k d) j k
  refine nonzero_det_of_left_inverse (matMul L A k (j+k) k) _ k ?_
  exact matEq_trans (matMul_assoc L A _ k (j+k) k k)
    (matEq_trans (matMul_congr_right L _ _ _ (graph_on_kernel left ker)) ind)

#print axioms graph_on_kernel
#print axioms invertible_tail

end LeanProofs.IPRA.Analysis.RationalBorderedColumns
