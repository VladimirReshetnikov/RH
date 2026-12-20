import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOriginalTruncation
import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianWeightedNormVariation
import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianWeightedNormRoots
import IPRADerivations.Analysis.Series.ReciprocalSquares.GaussianReciprocalSquarePrefixBound
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumConstants
import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianFiniteSumSquaredNorm

/-! A uniform inverse-square envelope for the original reciprocal-time theta
integrand. It bounds the literal finite samples with any coefficient cutoff. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaTailIntegrand

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (fraction fraction_order)
open GaussianFiniteSumSquaredNorm (squared_norm_nonnegative)
open GaussianRationalMetric (bounded qnormSq qnormSq_canonical)
open GaussianRationalSyntheticBounds (natCode_nonnegative)
open GaussianRationalL1 (nonnegative_of_lower)
open GaussianRationalReciprocal (bound_congr)
open GaussianReciprocalSquareInterval (scaledRowsBoundedOn)
open RationalAlgebra (multiply_commutative multiply_monotone_right)
open RationalArgmin (rationalLE rationalLE_congr transitive)
open RationalSumConstants (multiply_one_right)
open RetainedBoundedSquareSummation (prefix_bound)
open TwistThetaAmplitudes (unitAmplitudes amplitude_at subst_unitAmplitudes)
open TwistThetaCandidateReadback (primeThetaBody)
open GaussianWeightedNormRoots (lower bracket)
open TwistThetaOriginalCoefficients (originalBody originalData subst_originalData)
open TwistThetaOriginalTruncation (thetaSum prime_row_inverse_square)
open GaussianWeightedNormVariation (weightedNorm scalar_le_of_square_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The sum of the literal original prime coefficients is at most
`2 V²/U²` in norm, uniformly in the positive coefficient cutoff. -/
theorem theta_bound (f : PTm 2) (N d U V j p x z : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hU : Γ ⊢[PRAAx] le one U) (hV : Γ ⊢[PRAAx] le one V)
    (hj : Γ ⊢[PRAAx] le j one) (coef : Γ ⊢[PRAAx] unitAmplitudes f N x) :
    Γ ⊢[PRAAx] bounded (thetaSum f N d U V j p x z) (two*(V*V)) (U*U) := by
  let body := primeThetaBody (originalBody f)
  let data := pairT d (originalData U V j p x z)
  have hD : Γ ⊢[PRAAx] le one (U*U) := by ipra_pos with [hU]
  apply prefix_bound body N (V*V) (U*U) data hN hD
  unfold RetainedBoundedSquareSummation.squareRows scaledRowsBoundedOn
  ipra_enter [i] with [hU, hV, hj, coef] using [data, subst_originalData, subst_unitAmplitudes]
  have r := prime_row_inverse_square f (var 0) (Syn.shift d) (Syn.shift U) (Syn.shift V)
    (Syn.shift j) (Syn.shift p) (Syn.shift x) (Syn.shift z) hU hV hj
    (amplitude_at f (Syn.shift N) (Syn.shift x) (var 0) coef i)
  have index := congrSucc (zero_add (Γ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) (var 0))
  exact bound_congr (.eqRefl _) (.eqRefl _)
    (congrMul (.eqRefl _) (congrMul index.eqSymm index.eqSymm)) r

/-- The reciprocal-time weight does not increase the sampled norm after time one. -/
theorem lower_reciprocal_of_norm_bound (v U V H A B : PTm n)
    (hV : Γ ⊢[PRAAx] le one V) (ht : Γ ⊢[PRAAx] le V U) (hH : Γ ⊢[PRAAx] le one H)
    (hB : Γ ⊢[PRAAx] le one B) (cap : Γ ⊢[PRAAx] bounded v A B) :
    Γ ⊢[PRAAx] rationalLE (lower v V U H) (fraction A B) := by
  have hU := le_trans hV ht
  have weight := fraction_order V U one one hU (le_refl one)
    (le_congr (one_mul V).eqSymm (one_mul U).eqSymm ht)
  have weighted : Γ ⊢[PRAAx] rationalLE (weightedNorm v V U) (qnormSq v) := by
    have smaller := multiply_monotone_right (fraction V U) (fraction one one) (qnormSq v)
      (nonnegative_of_lower _ _ (natCode_nonnegative zero) (squared_norm_nonnegative v)) weight
    have unit := (multiply_commutative (Γ := Γ) (fraction one one) (qnormSq v)).eqTrans
      (multiply_one_right (qnormSq v) (qnormSq_canonical v))
    exact rationalLE_congr (.eqRefl _) unit smaller
  apply scalar_le_of_square_bound _ A B hB
  exact transitive (bracket v V U H hU hH).andE₂.andE₁
    (transitive weighted cap)

/-- Beyond time one the reciprocal square-root weight can only decrease
the norm. The same inverse-square envelope bounds the lower observation. -/
theorem lower_reciprocal_integrand_le (f : PTm 2) (N d U V j p x z H : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hV : Γ ⊢[PRAAx] le one V) (ht : Γ ⊢[PRAAx] le V U)
    (hH : Γ ⊢[PRAAx] le one H) (hj : Γ ⊢[PRAAx] le j one)
    (coef : Γ ⊢[PRAAx] unitAmplitudes f N x) :
    Γ ⊢[PRAAx] rationalLE (lower (thetaSum f N d U V j p x z) V U H)
      (fraction (two*(V*V)) (U*U)) := by
  have hU := le_trans hV ht
  exact lower_reciprocal_of_norm_bound _ U V H _ _ hV ht hH (by ipra_pos with [hU])
    (theta_bound f N d U V j p x z hN hU hV hj coef)

#print axioms theta_bound
#print axioms lower_reciprocal_of_norm_bound
#print axioms lower_reciprocal_integrand_le

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaTailIntegrand
