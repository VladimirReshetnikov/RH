import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTailKernel
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalColumnIndexReader

/-! # Rank of a family with prescribed kernel coordinates

The first k columns lift all k final coordinates. An independent
test on the initial j coordinates bounds the rank by k even when
arbitrary additional columns of the kernel are included. -/

set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 15500

namespace LeanProofs.IPRA.Analysis.RationalFrameIndex

open_ipra
open RationalBlockMatrices (hcatMat)
open RationalBlockPartitions (lower bot)
open RationalBlockTriangular (zeroMat)
open RationalBorderedColumns (initial tailBlock kernel_tail first_columns hcat_vanish)
open RationalIntegralProjection (rank rank_le)
open RationalLocalDefect (matEq_subMat_hcat_left)
open RationalLocalLattice (matMul_hcat_right)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {P X G R U C T D b d j k m : PTm n}

theorem kernel_span_rank
    (inv : Γ ⊢[PRAAx] matEq (matMul G X (j+k) d (j+k)) (identityMat (j+k)) (j+k) (j+k))
    (test : Γ ⊢[PRAAx] matEq (matMul D X b d (j+k)) P b (j+k))
    (left : Γ ⊢[PRAAx] matEq (matMul R (matMul P (initial j k) b (j+k) j) j b j)
      (identityMat j) j j)
    (span : Γ ⊢[PRAAx] matEq (matMul X (hcatMat (tailBlock U j k) C (j+k) k m) d (j+k) (k+m))
      T d (k+m))
    (kill : Γ ⊢[PRAAx] matEq (matMul D T b d (k+m)) (zeroMat b (k+m)) b (k+m)) :
    Γ ⊢[PRAAx] rank T d (k+m) ≐ k := by
  let r := j+k
  let Z := hcatMat (tailBlock U j k) C r k m
  let L := lower j k
  let V := matMul L Z k r (k+m)
  have ker := matEq_trans (matMul_congr_left Z _ _ _ (matEq_symm test))
    (matEq_trans (matMul_assoc D X Z b d r (k+m))
      (matEq_trans (matMul_congr_right _ _ _ _ span) kill))
  have tail := (hcat_vanish (matEq_trans
    (matEq_symm (matMul_hcat_right P (tailBlock U j k) C b r k m)) ker)).andE₁
  have factor := matEq_trans (matMul_assoc X (tailBlock U j k) V d r k (k+m))
    (matEq_trans (matMul_congr_right X _ _ _ (kernel_tail left tail ker)) span)
  have read := matEq_trans (matMul_congr_right G _ _ _ (matEq_symm span))
    (matEq_trans (matEq_symm (matMul_assoc G X Z r d r (k+m)))
      (matEq_trans (matMul_congr_left Z _ _ _ inv) (matMul_id_left Z r (k+m))))
  have section₀ := matEq_trans (first_columns (Γ := Γ) Z r k m) (matEq_subMat_hcat_left _ _ _ _ _)
  exact rank_of_reader (rank_le factor)
    (matEq_trans (matMul_assoc L G T k r d (k+m)) (matMul_congr_right L _ _ _ read))
    (matEq_trans (matMul_assoc L Z (initial k m) k r (k+m) k)
      (matEq_trans (matMul_congr_right L _ _ _ section₀) (bot _ _ j k k)))

#print axioms kernel_span_rank

end LeanProofs.IPRA.Analysis.RationalFrameIndex
