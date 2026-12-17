import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalHalfBorder
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalProductKernel
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPrefixCollision

/-! # Initial columns of a frame whose Gram matrix has only a final block

Extend a coefficient matrix by zero rows. Its image does not change
and the last projection vanishes, so the image pairs to zero against
the entire frame. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.Analysis.RationalBorderMetric

open_ipra
open RationalBlockMatrices (vcatMat)
open RationalBlockPartitions (lower bot)
open RationalBlockTriangular (zeroMat matNeg matNeg_congr_matEq matMul_zero_right)
open RationalLocalExceptional (matMul_neg_left)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open private drop_zero from IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPrefixCollision

variable {n : ℕ} {Γ : List (Fm PTm n)} {G B C j k r h d m : PTm n}

theorem extend_prefix (B V d h m : PTm n) (width : Γ ⊢[PRAAx] j+k ≐ r) :
    let U := vcatMat V (zeroMat k m) j k m
    let W := vcatMat U (zeroMat h m) r h m
    Γ ⊢[PRAAx] matEq (matMul B W d (r+h) m) (matMul B V d j m) d m := by
  intro U W
  refine matEq_trans (drop_zero (j := r) (h := h) B U (matEq_refl _ _ _)) ?_
  ipra_rw [← width] using [subst_matEq,subst_matMul]
  exact drop_zero B V (matEq_refl _ _ _)

private theorem front_perp (U m : PTm n)
    (eq : Γ ⊢[PRAAx] matEq (metricGram G B d (r+h))
      (matNeg (endBlock C r h) (r+h) (r+h)) (r+h) (r+h)) :
    let W := vcatMat U (zeroMat h m) r h m
    Γ ⊢[PRAAx] matEq (cross G B (matMul B W d (r+h) m) d (r+h) m)
      (zeroMat (r+h) m) (r+h) m := by
  intro W
  let w := r+h
  let L := lower r h
  let A := pairRows C L h w
  have gram := matEq_trans eq (matNeg_congr_matEq (matEq_symm (tail_gram C r h)))
  have prod := matEq_trans gram (matEq_symm (matMul_neg_left A L w h w))
  exact matEq_trans (matEq_symm (matMul_assoc (pairRows G B d w) B W w d w m))
    (matEq_trans (matMul_congr_left W w w m prod)
      (matEq_trans (matMul_assoc (matNeg A w h) L W w h w m)
        (matEq_trans (matMul_congr_right _ w h m (bot U (zeroMat h m) r h m))
          (matMul_zero_right _ _ _ _))))

theorem prefix_perp (V m : PTm n) (width : Γ ⊢[PRAAx] j+k ≐ r)
    (eq : Γ ⊢[PRAAx] matEq (metricGram G B d (r+h))
      (matNeg (endBlock C r h) (r+h) (r+h)) (r+h) (r+h)) :
    Γ ⊢[PRAAx] matEq (cross G B (matMul B V d j m) d (r+h) m)
      (zeroMat (r+h) m) (r+h) m :=
  matEq_trans (matMul_congr_right (pairRows G B d (r+h)) (r+h) d m
    (matEq_symm (extend_prefix B V d h m width)))
    (front_perp _ m eq)

#print axioms extend_prefix
#print axioms prefix_perp

end LeanProofs.IPRA.Analysis.RationalBorderMetric
