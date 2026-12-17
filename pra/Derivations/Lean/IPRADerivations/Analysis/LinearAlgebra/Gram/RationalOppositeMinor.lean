import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalWeightedSwap
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceRetainedWeight
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTracePowerForm

/-! # A single leading minor for opposite trace products

Restrict the weighted pairing twice. First remove the final block,
then retain only the columns before the cut. The remaining weight
is the trace metric repeated once for each retained block. -/

set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates

open_ipra
open RationalBlockTriangular (matNeg)
open RationalBorderMetric (pairRows)
open RationalBorderedColumns (leading_pairing minorBlock)
open RationalDeterminantPrimeIntegral (integerMatrix determinant_denominator_one)
open RationalMatrixAlgebra
open RationalMetricPairing (weighted_swap)
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalStarAlgebraTraceForm (blockMetric)
open RationalSymmetricFactorization (symmetric)
open private abs_integer from IPRADerivations.Analysis.LinearAlgebra.Gram.RationalUnimodularGram

variable {n : ℕ} {Γ : List (Fm PTm n)} {J F B T N d s t j k h : PTm n}

theorem opposite_minor (x y : Coordinates n)
    (sj : Γ ⊢[PRAAx] symmetric J d)
    (hh : Γ ⊢[PRAAx] le one h)
    (width : Γ ⊢[PRAAx] j+k ≐ s*h) (cols : Γ ⊢[PRAAx] j ≐ t*h)
    (it : Γ ⊢[PRAAx] integerMatrix T h)
    (nt : Γ ⊢[PRAAx] nonzero (determinant T h)) :
    let r := j+k
    let D := pairingWeight T s h
    (Γ ⊢[PRAAx] matEq (matMul D (x.productRows N h r d) (r+h) (r+h) d)
      (pairRows J F d (r+h)) (r+h) d) →
    (Γ ⊢[PRAAx] matEq (matMul D (y.productRows N h r d) (r+h) (r+h) d)
      (pairRows J B d (r+h)) (r+h) d) →
    (Γ ⊢[PRAAx] nonzero (determinant (minorBlock (x.products B N h r d) j k h) j)) →
    (Γ ⊢[PRAAx] nonzero (determinant (minorBlock (y.products F N h r d) j k h) j)) := by
  intro r D first second nz
  have split := trace_weight_split T hh width cols
  have a := x.product_pairing B (reindex_pairing_weight width first)
  have b := y.product_pairing F (reindex_pairing_weight width second)
  have a' := leading_pairing split (leading_pairing (matEq_refl _ _ _) a)
  have b' := leading_pairing split (leading_pairing (matEq_refl _ _ _) b)
  have wt : Γ ⊢[PRAAx] nonzero (determinant (blockMetric T t h) j) := by
    ipra_rw [cols] using [subst_nonzero,subst_determinant]
    exact blockMetric_nonzero nt (abs_integer _ (determinant_denominator_one _ _ it))
  exact weighted_swap sj a' b' wt nz

#print axioms opposite_minor

end LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates
