import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSharedListSpan
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalStabilizedRows

/-! # Orthogonality of both lists from the two frame row maps

Each pairing row is a combination of the corresponding product rows.
The multipliers can differ and need not be invertible. The same
calculation applies to the last two blocks and the saturated tail. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis

open_ipra
open RationalBlockMatrices (hcatMat)
open RationalBlockRank (unstack_zero)
open RationalBlockTriangular (zeroMat matNeg matNeg_congr_matEq matMul_zero_left
  matMul_zero_right subst_zeroMat)
open RationalBorderPairing (orthogonal_hcat_right)
open RationalBorderedColumns (initial first_columns)
open RationalFrameIndex (kill_basis)
open RationalIntegralProjection (rank)
open RationalLocalExceptional (matMul_neg_right)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalOrthogonalSplit (cross_symm)
open RationalSymmetricFactorization (symmetric)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {J F B L M U A A' N h r d j k : PTm n}

namespace RationalBorderMetric

theorem cross_columns {W p : PTm n} (Z q : PTm n)
    (zero : Γ ⊢[PRAAx] matEq (cross J U W d k p) (zeroMat k p) k p) :
    Γ ⊢[PRAAx] matEq (cross J U (matMul W Z d p q) d k q) (zeroMat k q) k q :=
  matEq_trans (matEq_symm (matMul_assoc _ W Z k d p q))
    (matEq_trans (matMul_congr_left Z _ _ _ zero) (matMul_zero_left _ _ _ _))

theorem row_perp {Z p : PTm n} (sj : Γ ⊢[PRAAx] symmetric J d)
    (rows : Γ ⊢[PRAAx] matEq (matMul L Z p p d) (pairRows J F d p) p d)
    (ker : Γ ⊢[PRAAx] matEq (matMul Z U p d k) (zeroMat p k) p k) :
    Γ ⊢[PRAAx] matEq (cross J U F d k p) (zeroMat k p) k p :=
  cross_symm J F U d p k sj (matEq_trans (matMul_congr_left U _ _ _ (matEq_symm rows))
    (matEq_trans (matMul_assoc L Z U p p d k)
      (matEq_trans (matMul_congr_right L _ _ _ ker) (matMul_zero_right _ _ _ _))))

end RationalBorderMetric

namespace RationalMetricGraph.Coordinates

open RationalBorderMetric (cross pairRows row_perp cross_columns)

def lastPair (F B d r h : PTm n) :=
  let X := inclusion r h
  hcatMat (matMul F X d (r+h) h) (matMul B X d (r+h) h) d h h

theorem cross_signed (zero : Γ ⊢[PRAAx] matEq (cross J U F d k (r+h)) (zeroMat k (r+h)) k (r+h)) :
    Γ ⊢[PRAAx] matEq (cross J U (signedColumns F d r) d k r) (zeroMat k r) k r := by
  have eq := matEq_trans (matMul_neg_right (Γ := Γ) F (initial r h) d (r+h) r)
    (matNeg_congr_matEq (first_columns F d r h))
  exact matEq_trans (matMul_congr_right _ _ _ _ (matEq_symm eq))
    (cross_columns (matNeg (initial r h) (r+h) r) r zero)

theorem list_orthogonal (x y : Coordinates n)
    (sj : Γ ⊢[PRAAx] symmetric J d)
    (first : Γ ⊢[PRAAx] matEq (matMul L (x.productRows N h (j+k) d) (j+k+h) (j+k+h) d)
      (pairRows J F d (j+k+h)) (j+k+h) d)
    (second : Γ ⊢[PRAAx] matEq (matMul M (y.productRows N h (j+k) d) (j+k+h) (j+k+h) d)
      (pairRows J B d (j+k+h)) (j+k+h) d)
    (size : Γ ⊢[PRAAx] rank (sharedTails F B A A' d j k) d (k+k) ≐ k) :
    let r := j+k
    let U := RationalFrameIndex.basis (sharedTails F B A A' d j k) d (k+k)
    (Γ ⊢[PRAAx] matEq (matMul (x.oppositeRows y N h r d) U (r+h+(r+h)) d k)
      (zeroMat (r+h+(r+h)) k) (r+h+(r+h)) k) →
    (Γ ⊢[PRAAx] matEq (metricGram J U d k) (zeroMat k k) k k ⋏
      matEq (cross J U (listPair F B d j k) d k (j+j)) (zeroMat k (j+j)) k (j+j) ⋏
      matEq (cross J U (lastPair F B d r h) d k (h+h)) (zeroMat k (h+h)) k (h+h)) := by
  intro r U ker
  ipra_rcases unstack_zero ker as ⟨ku,kv⟩
  have uf := row_perp sj first kv
  have ub := row_perp sj second ku
  have lists := orthogonal_hcat_right J _ _ U d r r k (cross_signed uf) (cross_signed ub)
  have last := orthogonal_hcat_right J _ _ U d h h k (cross_columns (inclusion r h) h uf)
    (cross_columns (inclusion r h) h ub)
  have tails : Γ ⊢[PRAAx] matEq (cross J U (sharedTails F B A A' d j k) d k (k+k))
      (zeroMat k (k+k)) k (k+k) := cross_columns _ _ lists
  have sat := kill_basis tails
  dsimp only at sat
  ipra_rw [size] at sat using [subst_matEq,subst_matMul,subst_zeroMat]
  exact .andI sat (.andI (cross_columns (listSelection j k) (j+j) lists) last)

#print axioms cross_columns
#print axioms cross_signed
#print axioms row_perp
#print axioms list_orthogonal

end RationalMetricGraph.Coordinates
end LeanProofs.IPRA.Analysis
