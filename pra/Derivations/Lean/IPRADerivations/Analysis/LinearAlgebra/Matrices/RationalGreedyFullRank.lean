import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGreedySubspaceSelection
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMetricLeftInverse
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFullRows
import IPRADerivations.Foundations.BoundedInductTactic

/-! Every greedy basis has full column rank. Independence only
uses the metric and the absorption step, even for an empty menu. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIndependentColumns

open_ipra
open RationalFullRankSolver (fullColumns full_of_left_inverse)
open RationalGreedySubspaceSelection (greedyBasis greedyRank greedyPick greedyBasis_succ
  greedyRank_succ greedyRank_zero subst_greedyRank subst_greedyBasis)
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)
open RationalOrthogonalBasis (positivePivots_zero absorbCols_kernel_complement)
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable (W : PTm 2) (G N m k y j : PTm n)

theorem greedy_pivots (sym : Γ ⊢[PRAAx] symmetric G m) (piv : Γ ⊢[PRAAx] positivePivots G m) :
    let B := greedyBasis W G N m k y j
    let r := greedyRank W G N m k y j
    Γ ⊢[PRAAx] positivePivots (metricGram G B m r) r := by
  dsimp only
  ipra_binduct j using [subst_greedyBasis,subst_greedyRank,subst_metricGram,subst_positivePivots]
  · ipra_rw [greedyRank_zero] using [subst_metricGram,subst_positivePivots]
    exact positivePivots_zero _
  · ipra_step [ih] with [sym,piv] using [subst_symmetric,subst_positivePivots,
      subst_greedyBasis,subst_greedyRank,subst_metricGram]
    ipra_scope i sh Δ shifting [G,N,m,k,y]
    let B := greedyBasis W G' N' m' k' y' i
    let r := greedyRank W G' N' m' k' y' i
    let g := greedyPick W G' B r N' m' k' y'
    have eb := greedyBasis_succ (Γ := Δ) W G' N' m' k' y' i
    have er := greedyRank_succ (Γ := Δ) W G' N' m' k' y' i
    dsimp only at eb er
    ipra_rw [eb,er] using [subst_metricGram,subst_positivePivots]
    exact (absorbCols_kernel_complement G' B (inst2 W g y') m' r k' sym piv ih).andE₁

theorem greedy_full (sym : Γ ⊢[PRAAx] symmetric G m) (piv : Γ ⊢[PRAAx] positivePivots G m) :
    Γ ⊢[PRAAx] fullColumns (greedyBasis W G N m k y j) m (greedyRank W G N m k y j) :=
  full_of_left_inverse (metric_left _ _ _ _ sym (greedy_pivots W G N m k y j sym piv))

#print axioms greedy_pivots
#print axioms greedy_full

end LeanProofs.IPRA.Analysis.RationalIndependentColumns
