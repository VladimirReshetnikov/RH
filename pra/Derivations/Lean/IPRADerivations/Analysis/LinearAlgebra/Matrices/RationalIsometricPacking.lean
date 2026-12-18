import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdempotentTrace
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIsometricFactor

/-! # Packing a projector through an isometric inclusion

For S Sᵀ = I and a symmetric projector P supported on the image of
Sᵀ, an action B satisfying B S = S P is itself a symmetric projector.
An orthonormal basis for B lifts by Sᵀ to one for P. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.Analysis.RationalIsometricFactor

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalIndependentColumns (idempotent)
open RationalLocalOptimalCarry (transpose_congr_matEq transpose_matMul transpose_transpose)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram_symmetric)
open RationalOrthogonalBasis (symmetric_congr_matEq)
open RationalPositiveDefiniteInverse (symmetric_to_matEq_transpose)
open RationalSymmetricFactorization (symmetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {S P B V N J s : PTm n}

theorem compressed_projector (hs : Γ ⊢[PRAAx] symmetric P N)
    (hi : Γ ⊢[PRAAx] idempotent P N)
    (iso : Γ ⊢[PRAAx] matEq (matMul S (transpose S J N) J N J) (identityMat J) J J)
    (act : Γ ⊢[PRAAx] matEq (matMul B S J J N) (matMul S P J N N) J N) :
    Γ ⊢[PRAAx] symmetric B J ⋏ idempotent B J := by
  let T := transpose S J N
  have recover (X : PTm n) : Γ ⊢[PRAAx] matEq (matMul (matMul X S J J N) T J N J) X J J :=
    matEq_trans (matMul_assoc X S T J J N J)
      (matEq_trans (matMul_congr_right _ _ _ _ iso) (matMul_id_right _ _ _))
  have sq := matEq_trans (matMul_assoc B B S J J J N)
    (matEq_trans (matMul_congr_right B J J N act)
      (matEq_trans (matEq_symm (matMul_assoc B S P J J N N))
        (matEq_trans (matMul_congr_left P J N N act)
          (matEq_trans (matMul_assoc S P P J N N N)
            (matEq_trans (matMul_congr_right S J N N hi) (matEq_symm act))))))
  refine .andI ?_ (matEq_trans (matEq_symm (recover _))
    (matEq_trans (matMul_congr_left T J N J sq) (recover B)))
  have gram := matEq_trans (matMul_congr_left T J N J
      (matMul_congr_left P J N N (transpose_transpose S J N)))
    (matEq_trans (matMul_congr_left T J N J (matEq_symm act)) (recover B))
  exact symmetric_congr_matEq gram (metricGram_symmetric P T N J hs)

theorem expand_projector (hs : Γ ⊢[PRAAx] symmetric P N) (hb : Γ ⊢[PRAAx] symmetric B J)
    (supp : Γ ⊢[PRAAx] matEq (matMul P (matMul (transpose S J N) S N J N) N N N) P N N)
    (act : Γ ⊢[PRAAx] matEq (matMul B S J J N) (matMul S P J N N) J N) :
    Γ ⊢[PRAAx] matEq (matMul (matMul (transpose S J N) B N J J) S N J N) P N N := by
  have tr := matEq_trans (matEq_symm (matMul_congr_right (transpose S J N) N J J
      (symmetric_to_matEq_transpose hb)))
    (matEq_trans (matEq_symm (transpose_matMul B S J J N))
      (matEq_trans (transpose_congr_matEq act) (matEq_trans (transpose_matMul S P J N N)
        (matMul_congr_left _ _ _ _ (symmetric_to_matEq_transpose hs)))))
  exact matEq_trans (matMul_congr_left S N J N tr)
    (matEq_trans (matMul_assoc _ _ _ _ _ _ _) supp)

theorem pack_columns
    (iso : Γ ⊢[PRAAx] matEq (matMul S (transpose S J N) J N J) (identityMat J) J J)
    (proj : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose S J N) B N J J) S N J N) P N N)
    (hv : Γ ⊢[PRAAx] matEq (matMul (transpose V J s) V s J s) (identityMat s) s s)
    (range : Γ ⊢[PRAAx] matEq (matMul V (transpose V J s) J s J) B J J) :
    let W := matMul (transpose S J N) V N J s
    Γ ⊢[PRAAx] matEq (matMul (transpose W N s) W s N s) (identityMat s) s s ⋏
      matEq (matMul W (transpose W N s) N s N) P N N := by
  let T := transpose S J N
  let U := transpose V J s
  have tr := matEq_trans (Γ := Γ) (transpose_matMul T V N J s)
    (matMul_congr_right U s J N (transpose_transpose S J N))
  refine .andI ?_ ?_
  · have left := matEq_trans (matMul_assoc U S T s J N J)
      (matEq_trans (matMul_congr_right U s J J iso) (matMul_id_right U s J))
    exact matEq_trans (matMul_congr_left _ _ _ _ tr)
      (matEq_trans (matEq_symm (matMul_assoc _ T V s N J s))
        (matEq_trans (matMul_congr_left _ _ _ _ left) hv))
  have right := matEq_trans (matMul_assoc T V U N J s J) (matMul_congr_right T N J J range)
  exact matEq_trans (matMul_congr_right _ _ _ _ tr)
    (matEq_trans (matEq_symm (matMul_assoc _ U S N s J N)) (matEq_trans
      (matMul_congr_left S N J N right) proj))

#print axioms compressed_projector
#print axioms expand_projector
#print axioms pack_columns

end LeanProofs.IPRA.Analysis.RationalIsometricFactor
