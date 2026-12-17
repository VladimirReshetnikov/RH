import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalReverseTail
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameProductRows
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMinorReader

/-! # Reverse the shared isotropic columns of a frame

The product rows kill the standard columns. They therefore kill
the image of the shared columns, so the leading minor supplies the
kernel constraint for reversing the tail. -/

set_option autoImplicit false
set_option maxHeartbeats 680000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates

open_ipra
open RationalBlockPartitions (upper top)
open RationalBlockTriangular (zeroMat matMul_zero_left matNeg_congr_matEq)
open RationalBorderedColumns (initial first_columns minorBlock read_minor)
open RationalLocalExceptional (matMul_neg_left)
open RationalMatrixAlgebra
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalTailSystem (front solve tailTest reverse_of_kernel)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F B U C p h d r j k : PTm n}

theorem reverse_shared (x : Coordinates n) (N : PTm n)
    (fr : Γ ⊢[PRAAx] x.frame F p h (j+k) d)
    (dual : Γ ⊢[PRAAx] matEq (matMul x.dual F (j+k) d (j+k+h)) (upper (j+k) h) (j+k) (j+k+h))
    (lead : Γ ⊢[PRAAx] nonzero (determinant (minorBlock (x.products B N h (j+k) d) j k h) j))
    (tail : Γ ⊢[PRAAx] tailTest F B d j k) :
    Γ ⊢[PRAAx] tailTest B F d j k := by
  let w := j+k
  let H := x.productRows N h w d
  have inv : Γ ⊢[PRAAx] matEq (matMul x.dual (front F d w) w d w) (identityMat w) w w :=
    matEq_trans (matMul_congr_right x.dual _ _ _ (matEq_symm (first_columns F d w h)))
      (matEq_trans (matEq_symm (matMul_assoc x.dual F (initial w h) w d (w+h) w))
        (matEq_trans (matMul_congr_left _ _ _ _ dual) (top _ _ _ _ _)))
  unfold tailTest at tail
  have eq := solve tail
  have signed := matEq_trans (matMul_neg_left (Γ := Γ) (front F d w) _ d w k)
    (matEq_trans (matNeg_congr_matEq eq) (matEq_symm (matMul_neg_left _ _ _ _ _)))
  refine reverse_of_kernel eq inv (read_minor lead) ?_
  refine matEq_trans (matMul_congr_left _ _ _ _ (matEq_symm (x.read_signed B N h w d)))
    (matEq_trans (matMul_assoc H _ _ (w+h) d w k) ?_)
  exact matEq_trans (matMul_congr_right H _ _ _ (matEq_symm signed))
    (matEq_trans (matEq_symm (matMul_assoc H _ _ (w+h) d w k))
      (matEq_trans (matMul_congr_left _ _ _ _ (x.kill_signed N fr)) (matMul_zero_left _ _ _ _)))

#print axioms reverse_shared

end LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates
