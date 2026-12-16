import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGreedyBlockMoments

/-! # Rank gain is monotone in the span of the incoming columns

The old basis is arbitrary. The two blocks may have different widths.
No inverse to the matrix relating the blocks is required. -/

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

open RationalOrthogonalBasis (absorbBasis absorbRank absorbGain absorbCols_kernel_complement subMat_full)
open RationalGreedySubspaceSelection (absorb_in_subspace)
open RationalBlockMatrices (subMat)
open RationalLocalDefect (matEq_subMat matMul_subMat_cols)
open RationalDivision (rationalEq_of_eq)
open RationalMatrixTraceAndProjectors (metricProjector_trace metricProjector_mul_V)
open RationalMetricTraceInequalities (orthProjector_metricProjector)

theorem fixes_equal {P X Y m s : PTm n}
    (eq : Γ ⊢[PRAAx] matEq X Y m s) (fix : Γ ⊢[PRAAx] matEq (matMul P X m m s) X m s) :
    Γ ⊢[PRAAx] matEq (matMul P Y m m s) Y m s :=
  matEq_trans (matMul_congr_right P m m s (matEq_symm eq)) (matEq_trans fix eq)

theorem fixes_prefix {P X V m r k : PTm n}
    (fix : Γ ⊢[PRAAx] matEq (matMul P X m m k) X m k)
    (pre : Γ ⊢[PRAAx] matEq (subMat X zero zero m r) V m r)
    (size : Γ ⊢[PRAAx] le r k) :
    Γ ⊢[PRAAx] matEq (matMul P V m m r) V m r := by
  have hr := le_congr (zero_add r).eqSymm (.eqRefl _) size
  have hm : Γ ⊢[PRAAx] le (zero+m) m := le_congr (zero_add m).eqSymm (.eqRefl _) (le_refl m)
  exact fixes_equal pre (matEq_trans (matMul_subMat_cols P X m m zero r k hr)
    (matEq_subMat hm hr fix))

theorem gain_le (G V X Y C m r s k : PTm n)
    (sym : Γ ⊢[PRAAx] symmetric G m) (piv : Γ ⊢[PRAAx] positivePivots G m)
    (pos : Γ ⊢[PRAAx] positivePivots (metricGram G V m r) r)
    (factor : Γ ⊢[PRAAx] matEq (matMul Y C m k s) X m s) :
    Γ ⊢[PRAAx] le (absorbGain G V X m r s) (absorbGain G V Y m r k) := by
  let B := absorbBasis G V Y m r k
  let t := absorbRank G V Y m r k
  let P := metricProjector G B m t
  have hy := absorbCols_kernel_complement G V Y m r k sym piv pos
  have hx := absorbCols_kernel_complement G V X m r s sym piv pos
  dsimp only at hy hx
  ipra_rcases hy as ⟨bypos,_,sy,pre,fy,_,_,_,_,_,_,_⟩
  have nz := symmetric_positive_nonzero _ _ (metricGram_symmetric G B m t sym) bypos
  have pr := orthProjector_metricProjector G B m t sym nz
  have tr := rationalEq_of_eq (metricProjector_trace G B m t nz)
  have fv := fixes_prefix (metricProjector_mul_V G B m t nz) pre
    (le_congr (.eqRefl _) sy.eqSymm (le_add_right r _))
  have fx := fixes_equal factor (fixes_right_mul C s (fixes_equal (subMat_full Y m k) fy))
  have keep := (absorb_in_subspace G P V X m r s sym piv pos pr fv
    (fixes_equal (matEq_symm (subMat_full X m s)) fx)).andE₁
  have xn := symmetric_positive_nonzero _ _ (metricGram_symmetric G _ m _ sym) hx.andE₁
  have size := ambient_bound G P _ m _ t sym piv pr tr xn keep
  exact RationalPrimeValuationOrder.le_of_add_le_add_left (le_congr hx.andE₂.andE₂.andE₁ sy size)

#print axioms gain_le

end LeanProofs.IPRA.Analysis.RationalIndependentColumns
