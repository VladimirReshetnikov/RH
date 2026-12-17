import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRegularKernel
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSelectedAction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCommutingRange

/-! # An isometric representation on the column space of a kernel

Use arbitrary entries indexed by two copies and a relative group
element. The column span is stable. Select its basis and compute the
action and the metric in the selected coordinates. Neither a rank
assumption nor an idempotence test on the kernel is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular

open_ipra
open RationalPermutationSum (copies copies_at copies_permutes copies_compose permutes)
open RationalMatrixAlgebra (identityMat subst_identityMat matEq subst_matEq matMul subst_matMul)
open RationalMetricTraceInequalities (isMetricIsometry subst_isMetricIsometry)

variable {n : ℕ} {Γ : List (Fm PTm n)}
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
  (total subst_total args subst_args total_pos permutation permutes_ranks permutation_compose)
open RationalIndependentColumns (isometries)

variable {q p d f g h : PTm n}
open RationalPermutationMatrix (intertwines transpose_intertwines)
open RationalIndependentColumns (commutes_selected selectedRank selectedProjector reader)
open RationalOrthogonalBasis (absorbBasis subst_absorbBasis subst_absorbRank)
open RationalMatrixTraceAndProjectors (metricGram subst_metricProjector)
open RationalSymmetricFactorization (symmetric positivePivots)
open RationalInvariantSubspace (selected_action)

theorem preserves_span (K : PTm 2) (m k d f z : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p) :
    let N := total q p d f
    let u := args q p d f
    let W := kernel K m k N u z
    let P := selectedProjector (identityMat (m*N)) W (m*N) (k*N)
    Γ ⊢[PRAAx] preserves (action (permutation true)) P N (m*N) (data m N u) := by
  dsimp only [preserves]
  ipra_enter [hg] with [hq,hp] using [subst_matEq,subst_matMul,subst_inst2,subst_kernel,
    subst_data,subst_total,subst_args,subst_identityMat,selectedProjector,selectedRank,
    subst_metricProjector,subst_absorbBasis,subst_absorbRank]
  ipra_rw [eval_action] using [subst_matEq,subst_matMul]
  have a := inverse_copies (Syn.shift m) hq hp hg
  have b := inverse_copies (Syn.shift k) hq hp hg
  have e := kernel_invariant K (Syn.shift m) (Syn.shift k) (Syn.shift z) hq hp hg
  exact commutes_selected (intertwines a b e) (transpose_intertwines a b e)

theorem span_action (K : PTm 2) (m k d f z : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p) :
    let N := total q p d f
    let u := args q p d f
    let W := kernel K m k N u z
    let G := identityMat (m*N)
    let r := selectedRank G W (m*N) (k*N)
    let B := absorbBasis G zero W (m*N) zero (k*N)
    let L := reader G W (m*N) (k*N) r
    let H := metricGram G B (m*N) r
    let U := RationalInvariantSubspace.action (action (permutation true))
    let y := RationalInvariantSubspace.data B L (m*N) r (data m N u)
    Γ ⊢[PRAAx] symmetric H r ⋏ positivePivots H r ⋏ isometries U H N r y ⋏
      leftAction U (permutation false) (permutation true) N r y u := by
  intro N u W G r B L H U y
  exact selected_action W (m*N) (k*N) (preserves_span K m k d f z hq hp)
    (regular_action m d f hq hp) (regular_isometries m d f hq hp)

#print axioms preserves_span
#print axioms span_action

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular
