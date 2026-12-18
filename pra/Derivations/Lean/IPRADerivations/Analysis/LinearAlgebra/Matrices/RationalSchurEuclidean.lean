import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSchurCompression
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdentityMetric
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSpectralAndTraceBounds
import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianHadamardScalar

/-! # Comparing a rectangular Euclidean Gram determinant with a metric one

The upper spectral bound for the metric is charged only on the missing
dimensions. The full determinant stays on the left so small and large
scalings of the metric can both be used. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalSchurRatio

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalHadamardScalar (rational_power_add)
open GaussianRationalRowIndependence (transpose)
open RationalAlgebra (multiply_associative)
open RationalArgmin (rationalEq rationalLE)
open RationalArithmetic (multiply)
open RationalDivision (positive rationalEq_multiply_congr rationalEq_refl rationalEq_of_eq
  rationalEq_trans rationalEq_recode multiply_one_right)
open RationalLocalInversion (scaleMat scaleMat_mul_left scaleMat_mul_right determinant_scaleMat)
open RationalLoewnerAndFischer (rationalLE_cancel_pos_left positive_power)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace metricGram)
open RationalOrthogonalBasis (completeBasis_rank_eq_m)
open RationalPositiveDefiniteEquivalence (loewnerLe symmetric_scaleMat)
open RationalPositiveDefiniteInverse (rationalLE_of_rationalEq)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalScalarPowerGaussianEmbedding (power subst_power)
open RationalSpectralAndTraceBounds (posDef_trace_pos posDef_le_trace_id)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G V m r t : PTm n}

theorem scaled_euclidean (t V m r : PTm n) :
    Γ ⊢[PRAAx] rationalEq (determinant (metricGram (scaleMat t (identityMat m) m m) V m r) r)
      (multiply (power t r) (determinant (matMul (transpose V m r) V r m r) r)) := by
  let W := transpose V m r
  have first := matEq_trans (Γ := Γ) (scaleMat_mul_left t W (identityMat m) r m m)
    (RationalLocalInversion.scaleMat_congr_matEq (rationalEq_refl _) (matMul_id_right W r m))
  have eq := matEq_trans (matMul_congr_left V r m r first) (scaleMat_mul_right t W V r m r)
  exact rationalEq_trans (determinant_congr_matEq _ _ _ eq) (determinant_scaleMat _ _ _)

theorem scaled_identity (t m : PTm n) :
    Γ ⊢[PRAAx] rationalEq (determinant (scaleMat t (identityMat m) m m) m) (power t m) :=
  rationalEq_trans (determinant_scaleMat _ _ _)
    (rationalEq_trans (rationalEq_multiply_congr (rationalEq_refl _) (determinant_identityMat m))
      (rationalEq_trans (rationalEq_of_eq (multiply_one_right _)) (rationalEq_recode _)))

private theorem split_at (t : PTm n) (hr : Γ ⊢[PRAAx] le r m) :
    Γ ⊢[PRAAx] power t m ≐ multiply (power t r) (power t (monus m r)) := by
  have h : Γ ⊢[PRAAx] power t m ≐ power t (r+monus m r) := by
    ipra_congr (power (var 0) (var 1) : PTm 2) with [.eqRefl t,eq_add_of_le hr] using [subst_power]
  exact h.eqTrans (rational_power_add _ _ _)

theorem euclidean (sg : Γ ⊢[PRAAx] symmetric G m) (pg : Γ ⊢[PRAAx] positivePivots G m)
    (hv : Γ ⊢[PRAAx] positivePivots (metricGram G V m r) r)
    (ht : Γ ⊢[PRAAx] positive t)
    (h : Γ ⊢[PRAAx] loewnerLe G (scaleMat t (identityMat m) m m) m) :
    Γ ⊢[PRAAx] rationalLE
      (multiply (determinant G m) (determinant (matMul (transpose V m r) V r m r) r))
      (multiply (power t (monus m r)) (determinant (metricGram G V m r) r)) := by
  have dim := (completeBasis_rank_eq_m G V m r sg pg hv).andE₂.andE₁
  have hr : Γ ⊢[PRAAx] le r m := le_congr (.eqRefl _) dim.eqSymm (le_add_right _ _)
  have cmp := compression sg (symmetric_scaleMat _ _ _ (RationalIdentityMetric.sym m)) pg h hv
  refine rationalLE_cancel_pos_left (positive_power t r ht) (rationalLE_of_rationalEq ?_ ?_ cmp)
  · exact rationalEq_trans (rationalEq_multiply_congr (rationalEq_refl _) (scaled_euclidean t V m r))
      (rationalEq_of_eq (swap_outer _ _ _))
  · exact rationalEq_trans (rationalEq_multiply_congr (rationalEq_trans (scaled_identity t m)
      (rationalEq_of_eq (split_at t hr))) (rationalEq_refl _)) (rationalEq_of_eq (multiply_associative _ _ _))

theorem euclidean_trace (hm : Γ ⊢[PRAAx] le one m)
    (sg : Γ ⊢[PRAAx] symmetric G m) (pg : Γ ⊢[PRAAx] positivePivots G m)
    (hv : Γ ⊢[PRAAx] positivePivots (metricGram G V m r) r) :
    Γ ⊢[PRAAx] rationalLE
      (multiply (determinant G m) (determinant (matMul (transpose V m r) V r m r) r))
      (multiply (power (matTrace G m) (monus m r)) (determinant (metricGram G V m r) r)) :=
  euclidean sg pg hv (posDef_trace_pos hm sg pg) (posDef_le_trace_id sg pg)

#print axioms scaled_euclidean
#print axioms scaled_identity
#print axioms euclidean
#print axioms euclidean_trace

end LeanProofs.IPRA.Analysis.RationalSchurRatio
