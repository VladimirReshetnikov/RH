import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.FrameEdgeMatch
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.FrameLineCut
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalStabilizerMetric

/-! # A line cut with the inverse stabilizer metric

Pairing return and forward moves with their stabilizer labels gives
the adjoint identity. Together with the local chart conditions this
constructs the cut system without a matrix balance hypothesis. -/

set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArgmin (subst_rationalEq)
open RationalEqualizerTrace (cutSystem)
open RationalMatrixAlgebra
open RationalMetricTraceInequalities (orthProjector selfAdjoint)
open RationalSignedInteger (natCode natCode_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F G g r h D E s : PTm 2} {p t i m x y z v j k A : PTm n}

theorem forwardMatrix_at (r : PTm 2) (p t i x : PTm n)
    (hj : Γ ⊢[PRAAx] lt j m) (hk : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] cell (forwardMatrix r p t i m x) j k ≐ natCode (forwardCount r p t i (pairT j x) k) :=
  naturalRow_at (forwardMatrix_row r p t i x hj) hk

theorem returnMatrix_at (h : PTm 2) (p t i z : PTm n)
    (hj : Γ ⊢[PRAAx] lt j m) (hk : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] cell (returnMatrix h p t i m z) j k ≐ natCode (returnCount h p t i (pairT j z) k) :=
  (naturalColumn_at (returnMatrix_column h p t i z hk) hj).eqTrans
    (natCode_congr (returnColumn_at _ _ _ _ _ _ _))

theorem lineBalance_of_reversal (hp : Γ ⊢[PRAAx] le one p)
    (pos : Γ ⊢[PRAAx] stabilizersPositive s m v)
    (rev : Γ ⊢[PRAAx] edgeReversal F G r h s p t i m x z v) :
    Γ ⊢[PRAAx] lineBalance r h p t i m x z (stabilizerMetric s m v) := by
  unfold lineBalance matEq matEqRow
  ipra_enter [hj,hk] with [hp,pos,rev] using [subst_stabilizersPositive,subst_edgeReversal,subst_cell,
    subst_rationalEq,subst_matMul,subst_stabilizerMetric,subst_forwardMatrix,subst_returnMatrix,
    GaussianRationalRowIndependence.subst_transpose]
  exact stabilizer_balance_cell hj hk pos (returnMatrix_at _ _ _ _ _ hj hk)
    (forwardMatrix_at _ _ _ _ _ hk hj) (reversed_counts hp rev hj hk)

theorem stabilizer_line_mean (hp : Γ ⊢[PRAAx] prime p) (ht : Γ ⊢[PRAAx] le two t)
    (hi : Γ ⊢[PRAAx] lt i t) (paths : Γ ⊢[PRAAx] linePaths g r h p t i m x y z)
    (charts : Γ ⊢[PRAAx] lineCharts g D E p t m y)
    (pos : Γ ⊢[PRAAx] stabilizersPositive s m v)
    (rev : Γ ⊢[PRAAx] edgeReversal F G r h s p t i m x z v) :
    Γ ⊢[PRAAx] orthProjector (stabilizerMetric s m v) (lineMean g p t m y) m :=
  lineMean_orthogonal hp ht hi paths charts (stabilizerMetric_symmetric _ _ _)
    (stabilizerMetric_pivots pos) (lineBalance_of_reversal (le_trans Common.one_le_two hp.andE₁) pos rev)

theorem stabilizer_line_cut (hp : Γ ⊢[PRAAx] prime p) (ht : Γ ⊢[PRAAx] le two t)
    (hi : Γ ⊢[PRAAx] lt i t) (paths : Γ ⊢[PRAAx] linePaths g r h p t i m x y z)
    (charts : Γ ⊢[PRAAx] lineCharts g D E p t m y)
    (pos : Γ ⊢[PRAAx] stabilizersPositive s m v)
    (rev : Γ ⊢[PRAAx] edgeReversal F G r h s p t i m x z v)
    (ha : Γ ⊢[PRAAx] selfAdjoint (stabilizerMetric s m v) A m)
    (ta : Γ ⊢[PRAAx] RationalCyclicAction.commutes (forwardMatrix r p t i m x) A m) :
    Γ ⊢[PRAAx] cutSystem (stabilizerMetric s m v) A (forwardMatrix r p t i m x)
      (lineReturn h p t i m z) (lineMean g p t m y) (natCode (pred (pw p t))) m :=
  line_cut_system hp ht hi paths charts (stabilizerMetric_symmetric _ _ _) (stabilizerMetric_pivots pos)
    (lineBalance_of_reversal (le_trans Common.one_le_two hp.andE₁) pos rev) ha ta

#print axioms forwardMatrix_at
#print axioms returnMatrix_at
#print axioms lineBalance_of_reversal
#print axioms stabilizer_line_mean
#print axioms stabilizer_line_cut

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
