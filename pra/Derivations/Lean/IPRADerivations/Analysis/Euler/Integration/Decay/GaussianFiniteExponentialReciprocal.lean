import IPRADerivations.Core.OrderTactics
import IPRADerivations.Analysis.Euler.Integration.Decay.GaussianEulerDecayFactorBounds
import IPRADerivations.Analysis.Exponential.PositiveAxis.NamedValues.GaussianFiniteExponentialLower
import IPRADerivations.Analysis.Names.Rates.Reciprocals.GaussianNamedInverseRate
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRadiusLowerBounds

/-! # Approximating exp(−U/V) by a reciprocal polynomial

At the inverse evaluator's next precision, its sample is the reciprocal
of a positive Taylor sum. Extending that sum to any larger degree costs
at most one more half-tick. Taking reciprocals preserves the error since
every partial sum includes 1. The degree can thus be enlarged to satisfy
a separate algebraic constraint. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.GaussianFiniteExponentialReciprocal

open_ipra
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianDominantPairAlgebra (radiusPoint subst_radiusPoint)
open GaussianEulerDecayFactorBounds (original_decay_matches_reciprocal)
open GaussianEulerIntegrandName (decayF decayData)
open GaussianFiniteExponentialLower (top bottom subst_top subst_bottom readback numerator_positive
  denominator_positive denominator_le_numerator)
open GaussianGammaCanonicalExponent (constantF constant_at)
open GaussianNamedInverseRate (independentRate rateNumerator rateDenominator)
open GaussianPositiveRationalExponentialDecay (expF input_bound inverseQuery inverseData inverse_sample_at)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalHorner (positive_product)
open GaussianRationalLowerBounds (lower lower_congr radius_lower_one reciprocal_radius)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalPolynomialExponential (scalarSum)
open GaussianRationalReciprocal (reciprocal)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def cutoff (U p : PTm n) :=
  GaussianRadiusExponentialName.index (U+zero) (inverseQuery (succ p))

ipra_subst cutoff [inverseQuery]

theorem unit_margin (U V K : PTm n) (hV : Γ ⊢[PRAAx] le one V) :
    Γ ⊢[PRAAx] lower (scalarSum (radiusPoint U V) K) one one :=
  lower_congr (readback U K hV).eqSymm (.eqRefl _) (.eqRefl _)
    (radius_lower_one (denominator_positive _ _ _) (denominator_le_numerator U K hV))

theorem reciprocal_readback (U V K : PTm n) (hV : Γ ⊢[PRAAx] le one V) :
    Γ ⊢[PRAAx] reciprocal (scalarSum (radiusPoint U V) K) ≐
      radiusPoint (bottom U V K) (top U V K) :=
  (GaussianNameReciprocal.reciprocal_congr (readback U K hV)).eqTrans
    (reciprocal_radius (numerator_positive U K hV) (denominator_positive U V K))

theorem cutoff_distance (U V K p : PTm n) (hV : Γ ⊢[PRAAx] le one V)
    (hK : Γ ⊢[PRAAx] le (cutoff U p) K) :
    Γ ⊢[PRAAx] distanceBounded (radiusPoint (bottom U V K) (top U V K))
      (ap2 (GaussianNameReciprocal.nameF expF) (succ p) (inverseData U V zero)) one (unit (succ p)) := by
  let s := inverseQuery (succ p)
  have tail := GaussianExponentialReference.later_cutoff _ _ s K (input_bound U V zero hV) hK
  have hs : Γ ⊢[PRAAx] le (succ p) (succ s) :=
    le_trans (le_trans (le_add_right _ _) (le_add_right _ _)) (le_succ_self s)
  have short := GaussianExponentialReference.dyadic_weaken _ _ _ _ _ hs tail
  exact distance_congr (reciprocal_readback U V K hV) (inverse_sample_at U V zero (succ p)).eqSymm
    (by ipra_ring) (.eqRefl _) (GaussianNameReciprocal.inverse_distance _ _ one _ _ (le_refl _)
      (unit_positive _) (unit_margin U V K hV) (unit_margin U V _ hV) short)

/-- Independent query t of the original decay name costs only its
own error in addition to the requested approximation precision p. -/
theorem proximity (U V K p t : PTm n) (hV : Γ ⊢[PRAAx] le one V)
    (hK : Γ ⊢[PRAAx] le (cutoff U p) K) :
    Γ ⊢[PRAAx] distanceBounded (radiusPoint (bottom U V K) (top U V K)) (ap2 decayF t (decayData U V))
      (unit p+unit t) (unit p*unit t) := by
  have pre := unit_positive (Γ := Γ) (succ p)
  have prod := positive_product _ _ pre (unit_positive t)
  have cross := GaussianNameEquivalence.cross_at _ _ _ _ (succ p) t
    (original_decay_matches_reciprocal U V zero hV)
  have joined := GaussianReconstructionRoots.distance_triangle _ _ _ _ _ _ _ pre prod
    (cutoff_distance U V K p hV hK) cross
  refine distance_radius_mono _ _ _ _ _ _ (positive_product _ _ pre prod)
    (positive_product _ _ (unit_positive p) (unit_positive t)) ?_ joined
  have step : Γ ⊢[PRAAx] unit (succ p) ≐ unit p*two := pw_succ _ _
  ipra_rw [step]
  exact le_of_eq_add (d := zero) (by ipra_ring)

theorem rate (U V K p : PTm n) (hV : Γ ⊢[PRAAx] le one V)
    (hK : Γ ⊢[PRAAx] le (cutoff U p) K) :
    Γ ⊢[PRAAx] independentRate constantF decayF (radiusPoint (bottom U V K) (top U V K))
      (decayData U V) one (unit p) := by
  ipra_enter with [hV,hK] using [subst_cutoff,subst_radiusPoint,subst_top,subst_bottom,subst_unit,
    decayData,GaussianGammaFiniteApproximantName.exponentialInputData]
  have close := proximity _ _ _ _ (var 0) hV hK
  refine distance_radius_mono _ _ _ _ _ _ (positive_product _ _ (unit_positive _) (unit_positive _))
    (GaussianNamedInverseRate.denominator_positive _ _ _ (unit_positive _)) ?_
    (distance_congr (constant_at (var 1) _).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) close)
  unfold rateNumerator rateDenominator
  ipra_le!

#print axioms subst_cutoff
#print axioms unit_margin
#print axioms reciprocal_readback
#print axioms cutoff_distance
#print axioms proximity
#print axioms rate

end LeanProofs.IPRA.Analysis.GaussianFiniteExponentialReciprocal
