import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalRoundedDiagonal
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalShortMetric

/-! # A short vector from an integral multiple of the inverse form

Round the diagonal weights of a rational factorization, then apply
the Euclidean lattice bound to the resulting rational matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 28000

namespace LeanProofs.IPRA.Analysis.RationalGaugeMinimum

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalArgmin (rationalLE)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalDivision (rationalEq_refl)
open RationalGramDiagonal (metric subst_metric metric_square rounded_lower rounded_upper)
open RationalGramPullback (metricGram_mul)
open RationalIntegralBlocks (integerRect)
open RationalLiftChainExchange (metricGram_scale_metric)
open RationalLocalInversion (scaleMat scaleMat_congr_matEq)
open RationalLoewnerAndFischer (loewnerLe_congr_matEq loewnerLe_metricGram)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalOrthogonalBasis (vecZero)
open RationalPositiveDefiniteEquivalence (loewnerLe)
open RationalPositiveDefiniteInverse (ratInv quadForm pd_factor_matEq)
open RationalSymmetricFactorization (symmetric positivePivots positive_pivots_weights
  scaledFactor subst_scaledFactor pivotWeight)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G m C : PTm n}

def roundedFactor (G m : PTm n) :=
  matMul (metric (isqrt pivotWeight) m (pairT G m)) (scaledFactor G m) m m m

def shortVector (G m : PTm n) := shortColumn (roundedFactor G m) m

ipra_subst roundedFactor [subst_metric,subst_scaledFactor,subst_matMul]
ipra_subst shortVector [subst_roundedFactor,subst_shortColumn]

theorem rounded_comparison (sg : Γ ⊢[PRAAx] symmetric G m) (pg : Γ ⊢[PRAAx] positivePivots G m) :
    let T := roundedFactor G m
    let Q := metricGram (identityMat m) T m m
    Γ ⊢[PRAAx] loewnerLe Q G m ⋏ loewnerLe G (scaleMat (natCode (num 4)) Q m m) m := by
  intro T Q
  let L := scaledFactor G m
  let D := metric (isqrt pivotWeight) m (pairT G m)
  have lower := rounded_lower (Γ := Γ) pivotWeight m (pairT G m)
  have upper := rounded_upper pivotWeight (positive_pivots_weights G m pg)
  have gram := metricGram_mul L m (metric_square (Γ := Γ) (isqrt pivotWeight) m (pairT G m))
  have orig := matEq_symm (pd_factor_matEq G m sg pg)
  have scale := matEq_trans (metricGram_scale_metric (natCode (num 4)) (matMul D D m m m) L m m)
    (scaleMat_congr_matEq (rationalEq_refl _) (matEq_symm gram))
  exact .andI (loewnerLe_congr_matEq (matEq_symm gram) orig (loewnerLe_metricGram _ _ L m m lower))
    (loewnerLe_congr_matEq orig scale (loewnerLe_metricGram _ _ L m m upper))

theorem short_vector (hm : Γ ⊢[PRAAx] le one m) (hc : Γ ⊢[PRAAx] le one C)
    (sg : Γ ⊢[PRAAx] symmetric G m) (pg : Γ ⊢[PRAAx] positivePivots G m)
    (inv : Γ ⊢[PRAAx] integerMatrix (scaleMat (natCode C) (ratInv G m) m m) m) :
    let u := shortVector G m
    Γ ⊢[PRAAx] integerRect u m one ⋏ neg (vecZero u m) ⋏
      rationalLE (quadForm G u m) (natCode (num 4*(m*C))) := by
  have close := rounded_comparison sg pg
  exact short_metric hm hc sg pg inv close.andE₁ close.andE₂

#print axioms rounded_comparison
#print axioms subst_shortVector
#print axioms short_vector

end LeanProofs.IPRA.Analysis.RationalGaugeMinimum
