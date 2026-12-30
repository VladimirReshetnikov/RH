import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicCommutation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFrameRestriction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGeneratedRestriction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicColumnBound
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalCap
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGreedyImages
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdentityMetric

/-! # Projection onto a subspace preserved by a rational frame

A projector commuting with the compressed frame operator is orthogonal
for the frame metric too. Therefore the columns selected from it cost
at most the original squared lengths of columns of WᵀW. -/

set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalFrameRestriction

open_ipra

open GaussianRationalRowIndependence (transpose)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram metricGram_symmetric)
open RationalMetricTraceInequalities (orthProjector selfAdjoint)
open RationalIdentityMetric (sym pivots)
open RationalIndependentColumns (columnCap cap_congr orthogonal_cap column_cap_mul column_cap_gram
  absorbed_cap cap_empty selectedRank selected_factorization reader)
open RationalOrthogonalBasis (absorbBasis positivePivots_zero)
open RationalFullRankSolver (fullColumns full_of_left_inverse gram_of_rank)
open RationalInvariantSubspace (restrict)
open RationalCyclicAction (commutes)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G H P T k b W B L D m c : PTm n}

theorem projector_change (pr : Γ ⊢[PRAAx] orthProjector G P k)
    (comm : Γ ⊢[PRAAx] commutes T P k)
    (eq : Γ ⊢[PRAAx] matEq H (matMul G T k k k) k k) :
    Γ ⊢[PRAAx] orthProjector H P k := by
  have sa := pr.andE₂
  refine .andI pr.andE₁ ?_
  unfold selfAdjoint at sa ⊢
  unfold commutes at comm
  ipra_mat_mul [eq,comm,sa]

theorem compressed_frame
    (back : Γ ⊢[PRAAx] matEq (matMul B D m k b) W m b)
    (left : Γ ⊢[PRAAx] matEq (matMul L B k m k) (identityMat k) k k) :
    let R := transpose W m b
    let T := restrict B L (matMul W R m b m) m k
    Γ ⊢[PRAAx] matEq (metricGram (identityMat b) (matMul R B b m k) b k)
      (matMul (metricGram (identityMat m) B m k) T k k k) k k := by
  intro R T
  have fixed : Γ ⊢[PRAAx] matEq (matMul (matMul B L m k m) W m m b) W m b := by
    ipra_mat_mul [matEq_symm back, left]
  have act : Γ ⊢[PRAAx] matEq (matMul B T m k k)
      (matMul W (matMul R B b m k) m b k) m k := by
    unfold T restrict
    ipra_mat_mul [fixed]
  exact matEq_trans (matMul_congr_left _ k b k (matMul_id_right _ _ _))
    (matEq_trans (gram_mul_action act) (matMul_congr_left T k k k
      (matEq_symm (matMul_congr_left B k m k (matMul_id_right _ _ _)))))

theorem selected_frame_cap (W m b P : PTm n) :
    let R := transpose W m b
    let k := selectedRank (identityMat m) W m b
    let B := absorbBasis (identityMat m) zero W m zero b
    let G := metricGram (identityMat m) B m k
    let T := restrict B (reader (identityMat m) W m b k) (matMul W R m b m) m k
    let J := absorbBasis G zero P k zero k
    let u := selectedRank G P k k
    (Γ ⊢[PRAAx] orthProjector G P k) → (Γ ⊢[PRAAx] commutes T P k) →
    (Γ ⊢[PRAAx] columnCap (identityMat b) (matMul R W b m b) b b c) →
      (Γ ⊢[PRAAx] columnCap (identityMat b) (matMul R (matMul B J m k u) b m u) b u c) := by
  intro R k B G T J u pr comm cap
  let S := matMul R B b m k
  have fac := selected_factorization _ W m b (sym (Γ := Γ) m) (pivots m)
  have rb := full_of_left_inverse fac.andE₂.andE₂
  have rs := analysis_full rb fac.andE₁
  have hs := metricGram_symmetric _ S b k (sym (Γ := Γ) b)
  have hp := gram_of_rank _ S b k (sym b) (pivots b) rs
  have proj := projector_change pr comm (compressed_frame fac.andE₂.andE₁ fac.andE₂.andE₂)
  have raw := absorbed_cap _ _ R zero W b m zero b c (sym m) (pivots m)
    (positivePivots_zero _) (cap_empty _ _ _ _) cap
  have unit := column_cap_gram (cap_congr (matEq_symm (matMul_id_right S b k)) raw)
  have pc := column_cap_mul (cap_congr (matMul_id_right P k k) (orthogonal_cap hs hp proj unit))
  have pick := absorbed_cap G _ S zero P b k zero k c (metricGram_symmetric _ B m k (sym m))
    (gram_of_rank _ B m k (sym m) (pivots m) rb) (positivePivots_zero _) (cap_empty _ _ _ _) pc
  exact cap_congr (matMul_assoc R B J b m k u) pick

#print axioms projector_change
#print axioms compressed_frame
#print axioms selected_frame_cap

end LeanProofs.IPRA.Analysis.RationalFrameRestriction
