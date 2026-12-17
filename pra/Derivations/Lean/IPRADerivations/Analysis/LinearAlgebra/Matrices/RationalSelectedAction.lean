import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalInvariantAction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSelectedFactorization
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdentityMetric

/-! # Restrict an action to the span of a list of columns

Select a basis even when the list is redundant. Its coordinate reader
splits the projector, and the induced metric makes the restricted
action isometric. The translation programs keep their original indices. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Analysis.RationalInvariantSubspace

open_ipra
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram metricGram_symmetric metricProjector_mul_V)
open RationalSymmetricFactorization (symmetric positivePivots symmetric_positive_nonzero)
open RationalOrthogonalBasis (absorbBasis absorbCols_kernel_complement positivePivots_zero)
open RationalIndependentColumns (selectedProjector selectedRank reader metric_right isometries)
open RationalProjectedEnergy (preserves leftAction)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem selected_image (G W m k : PTm n)
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m) :
    let r := selectedRank G W m k
    let B := absorbBasis G zero W m zero k
    let L := reader G W m k r
    let Q := selectedProjector G W m k
    let H := metricGram G B m r
    Γ ⊢[PRAAx] symmetric H r ⋏ positivePivots H r ⋏
      matEq (matMul B L m r m) Q m m ⋏ matEq (matMul Q B m m r) B m r := by
  intro r B L Q H
  have hs := metricGram_symmetric G B m r gs
  have hp := (absorbCols_kernel_complement G zero W m zero k gs gp (positivePivots_zero _)).andE₁
  have nz := symmetric_positive_nonzero H r hs hp
  exact .andI hs (.andI hp (.andI (metric_right G B m r) (metricProjector_mul_V G B m r nz)))

theorem selected_action {U p q : PTm 2} {N y w : PTm n} (W m k : PTm n)
    (comm : Γ ⊢[PRAAx] preserves U (selectedProjector (identityMat m) W m k) N m y)
    (act : Γ ⊢[PRAAx] leftAction U p q N m y w)
    (iso : Γ ⊢[PRAAx] isometries U (identityMat m) N m y) :
    let G := identityMat m
    let r := selectedRank G W m k
    let B := absorbBasis G zero W m zero k
    let L := reader G W m k r
    let H := metricGram G B m r
    let z := data B L m r y
    Γ ⊢[PRAAx] symmetric H r ⋏ positivePivots H r ⋏
      isometries (action U) H N r z ⋏ leftAction (action U) p q N r z w := by
  intro G r B L H z
  ipra_rcases selected_image G W m k (RationalIdentityMetric.sym m) (RationalIdentityMetric.pivots m)
    as ⟨hs,hp,split,fixed⟩
  exact .andI hs (.andI hp (.andI (restricted_isometries split fixed comm iso)
    (restricted_action split fixed comm act)))

#print axioms selected_image
#print axioms selected_action

end LeanProofs.IPRA.Analysis.RationalInvariantSubspace
