import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKernelGraph
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSharedTailSystems

/-! # Reverse a prescribed tail relation

If A [U; I] = B C and the final square block of C is invertible,
normalize C to obtain a solution with the roles of A and B reversed.
A left inverse for A and a kernel constraint on C suffice. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.Analysis.RationalTailSystem

open_ipra
open RationalBlockPartitions (upper lower bot split_rows)
open RationalBlockTriangular (zeroMat matEq_vcatMat)
open RationalBorderedColumns (tailBlock initial invertible_tail)
open RationalMatrixAlgebra
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_right)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B U C G P L d j k b : PTm n}

theorem reverse_tail
    (eq : Γ ⊢[PRAAx] matEq (matMul A (tailBlock U j k) d (j+k) k) (matMul B C d (j+k) k) d k)
    (nz : Γ ⊢[PRAAx] nonzero (determinant (matMul (lower j k) C k (j+k) k) k)) :
    Γ ⊢[PRAAx] solvable B A d j k (j+k) := by
  let r := j+k
  let V := matMul (lower j k) C k r k
  let Y := ratInv V k
  let X := matMul C Y r k k
  let W := matMul (upper j k) X j r k
  have id := matEq_trans (matEq_symm (matMul_assoc (Γ := Γ) (lower j k) C Y k r k k))
    (ratInv_mul_right V k nz)
  have block : Γ ⊢[PRAAx] matEq X (tailBlock W j k) r k :=
    matEq_trans (split_rows X j k k) (matEq_vcatMat (matEq_refl _ _ _) id)
  refine necessary (U := W) (X := matMul (tailBlock U j k) Y r k k) ?_
  exact matEq_trans (matMul_congr_right B _ _ _ (matEq_symm block))
    (matEq_trans (matEq_symm (matMul_assoc B C Y d r k k))
      (matEq_trans (matMul_congr_left Y _ _ _ (matEq_symm eq)) (matMul_assoc A _ Y d r k k)))

theorem reverse_of_kernel
    (eq : Γ ⊢[PRAAx] matEq (matMul A (tailBlock U j k) d (j+k) k) (matMul B C d (j+k) k) d k)
    (inv : Γ ⊢[PRAAx] matEq (matMul G A (j+k) d (j+k)) (identityMat (j+k)) (j+k) (j+k))
    (left : Γ ⊢[PRAAx] matEq (matMul L (matMul P (initial j k) b (j+k) j) j b j)
      (identityMat j) j j)
    (ker : Γ ⊢[PRAAx] matEq (matMul P C b (j+k) k) (zeroMat b k) b k) :
    Γ ⊢[PRAAx] solvable B A d j k (j+k) := by
  let r := j+k
  let D := matMul G B r d r
  have read := matEq_trans (matMul_assoc (Γ := Γ) G B C r d r k)
    (matEq_trans (matMul_congr_right G _ _ _ (matEq_symm eq))
      (matEq_trans (matEq_symm (matMul_assoc G A _ r d r k))
        (matEq_trans (matMul_congr_left _ _ _ _ inv) (matMul_id_left _ _ _))))
  refine reverse_tail eq (invertible_tail (L := matMul (lower j k) D k r r) left ker ?_)
  exact matEq_trans (matMul_assoc _ D C k r r k)
    (matEq_trans (matMul_congr_right _ _ _ _ read) (bot U (identityMat k) j k k))

#print axioms reverse_tail
#print axioms reverse_of_kernel

end LeanProofs.IPRA.Analysis.RationalTailSystem
