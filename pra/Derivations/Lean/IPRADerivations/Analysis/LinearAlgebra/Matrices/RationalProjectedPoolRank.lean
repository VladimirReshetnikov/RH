import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSelectedImages
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalProjectedRank

/-! # Projection loss for a redundant pool after an embedding

Measure the input rank in the pulled back metric. The projector
onto the selected projected columns fixes the projected images
of the original pivots, so the same codimension estimate applies. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 6900

namespace LeanProofs.IPRA.Analysis.RationalIndependentColumns

open_ipra
open GaussianRationalRowIndependence (transpose)
open GaussianRationalSyntheticBounds (natCode)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram metricGram_symmetric metricProjector
  matTrace matTrace_mul_cyclic matTrace_congr_matEq matTrace_id)
open RationalMetricTraceInequalities (rectMetricAdjoint isMetricIsometry)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSymmetricFactorization (symmetric positivePivots symmetric_positive_nonzero)
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_left)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open RationalMetricTraceInequalities (orthProjector orthProjector_metricProjector)
open RationalMatrixTraceAndProjectors (metricProjector_trace)
open RationalOrthogonalBasis (positivePivots_congr_matEq)

theorem projected_pool_rank (G P A W L m k r : PTm n)
    (sym : Γ ⊢[PRAAx] symmetric G L) (piv : Γ ⊢[PRAAx] positivePivots G L)
    (pr : Γ ⊢[PRAAx] orthProjector G P L)
    (tr : Γ ⊢[PRAAx] matTrace P L ≐ natCode r)
    (inj : Γ ⊢[PRAAx] positivePivots (metricGram G A L m) m) :
    let H := metricGram G A L m
    let Y := matMul (matMul P A L L m) W L m k
    Γ ⊢[PRAAx] le (selectedRank H W m k + r) (selectedRank G Y L k + L) := by
  intro H Y
  let s := selectedRank H W m k
  let V := selectedBlock H W m k s
  let X := matMul A V L m s
  let Q := selectedProjector G Y L k
  have src := select_prefix H W m k s (metricGram_symmetric _ _ _ _ sym) inj (le_refl s)
  have ok := positivePivots_congr_matEq (matEq_symm (gram_product G A V L m s)) src.andE₁
  have nz := symmetric_positive_nonzero _ _ (metricGram_symmetric G X L s sym) ok
  have tgt := selected_projector G Y L k sym piv
  have sel := fixed_selected_image Q (matMul P A L L m) L src.andE₂ tgt.andE₂.andE₂
  have eq := matMul_assoc (Γ := Γ) P A V L L m s
  have fix : Γ ⊢[PRAAx] matEq (matMul Q (matMul P X L L s) L L s) (matMul P X L L s) L s :=
    matEq_trans (matMul_congr_right Q L L s (matEq_symm eq)) (matEq_trans sel eq)
  exact rank_loss_of_fix G P _ Q L r s _ sym piv pr
    (orthProjector_metricProjector G X L s sym nz) tgt.andE₁ tr (metricProjector_trace G X L s nz)
    tgt.andE₂.andE₁ (fixes_projected_range G fix)

#print axioms projected_pool_rank

end LeanProofs.IPRA.Analysis.RationalIndependentColumns
