import IPRADerivations.Analysis.Exponential.PositiveAxis.FiniteEstimates.GaussianPositiveExponentialOrder
import IPRADerivations.Analysis.Exponential.PositiveAxis.FiniteEstimates.GaussianPositiveRationalExponentialDecay
import IPRADerivations.Analysis.Exponential.IntegerPowers.GaussianNaturalExponentialDyadicBound
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianNaturalFraction
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.SignAverages.GaussianRealPartLower

/-! # A rational sampler for exp(−a/b) with exact dyadic decay

If a/b ≥ R, every observation has modulus at most 2^(-R).
The sampler uses the reciprocal of a positive partial sum of degree
at least a. It does not need the lower bound R as an input. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianShellDecay

open_ipra

open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianEuclideanDistanceName (pointCN)
open GaussianNaturalExponentialDyadicBound (natural_scalar_partial_lower)
open GaussianNaturalFraction (natural_radius)
open GaussianPositiveExponentialOrder (original_fraction_order)
open GaussianPositiveExponentialTermBound (prefix_real_mono)
open GaussianPositiveRationalExponentialDecay (expF expData negF negData inverseData inverseQuery
  inverse_sample_at actual_positive_input positive_apart named_negative_is_reciprocal degree_in_cutoff)
open GaussianPositiveRealArithmetic (positive_natural)
open GaussianRationalFiniteSum (sum_index_congr)
open GaussianRationalLowerBounds (lower inverse_bound)
open GaussianRationalMetric (bounded)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalPolynomialExponential (scalarSum scalarBody)
open GaussianRationalReciprocal (bound_congr)
open GaussianRealMaximum (lower_of_real)
open RationalArgmin (rationalLE_congr transitive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def decayF := GaussianNameReciprocal.nameF expF
def data (a b : PTm n) := inverseData a b a
def decay (a b p : PTm n) := ap2 decayF p (data a b)
ipra_subst data [inverseData,expData]
ipra_subst decay

theorem decay_fast (a b : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] pointCN decayF (data a b) :=
  GaussianNameReciprocal.name_fast expF zero (expData a b a)
    (GaussianRadiusExponentialName.name_regular _ _ _ (actual_positive_input a b a hb))
    (positive_apart a b a hb)

theorem decay_value (a b : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] GaussianNameEquivalence.crossEquivalent decayF negF (data a b) (negData a b a) :=
  named_negative_is_reciprocal a b a hb

theorem scalar_lower (a b R K : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (h : Γ ⊢[PRAAx] le (R*b) a) (hk : Γ ⊢[PRAAx] le R K) :
    Γ ⊢[PRAAx] lower (scalarSum (radiusPoint a b) K) (unit R) one := by
  have mono := prefix_real_mono (Γ := Γ) (naturalPoint R) (succ R) (succ K)
    (positive_natural R) ((succ_monus_succ R K).eqTrans hk)
  have e := sum_index_congr (Γ := Γ) scalarBody (.eqRefl (succ K)) (natural_radius R)
  have cap := rationalLE_congr (.eqRefl _) (congrFst e)
    (transitive (natural_scalar_partial_lower R) mono)
  exact lower_of_real _ _ _ (le_refl _) (transitive cap
    (original_fraction_order R one a b K (le_refl _) hb
      (le_congr (.eqRefl _) (Common.mul_one_right a).eqSymm h)))

theorem decay_bound (a b R p : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (h : Γ ⊢[PRAAx] le (R*b) a) :
    Γ ⊢[PRAAx] bounded (decay a b p) one (unit R) := by
  have hr := le_trans (le_congr (Common.mul_one_right R) (.eqRefl _)
    (Common.mul_le_mul (le_refl R) hb)) h
  have hk := le_trans hr (degree_in_cutoff a a (inverseQuery p))
  exact bound_congr (inverse_sample_at a b a p).eqSymm (.eqRefl _) (.eqRefl _)
    (inverse_bound _ _ _ (unit_positive R) (le_refl _) (scalar_lower a b R _ hb h hk))

theorem decay_one (a b p : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] bounded (decay a b p) one one :=
  bound_congr (.eqRefl _) (.eqRefl _) (pw_zero two)
    (decay_bound a b zero p hb (le_congr (zero_mul b).eqSymm (.eqRefl _) (zero_le a)))

#print axioms decay_fast
#print axioms decay_value
#print axioms scalar_lower
#print axioms decay_bound
#print axioms decay_one

end LeanProofs.IPRA.Analysis.GaussianShellDecay
