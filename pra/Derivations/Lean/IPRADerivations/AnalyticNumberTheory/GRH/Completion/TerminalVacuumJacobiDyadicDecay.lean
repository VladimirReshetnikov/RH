import IPRADerivations.Analysis.RationalArithmetic.Distances.MetricTactics
import IPRADerivations.Analysis.Euler.Integration.Decay.GaussianEulerDecayFactorBounds
import IPRADerivations.Analysis.Exponential.PositiveAxis.FiniteEstimates.GaussianPositiveExponentialOrder

/-! A rational Gaussian time can use any smaller integral dyadic decay
index. The bound is for the original sampled exponential, with a
separate charge at its actual observation clock. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.TerminalVacuumJacobiDyadicDecay

open_ipra
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianEulerDecayFactorBounds (fraction_is_radius_point original_decay_matches_reciprocal)
open GaussianEulerIntegrandName (decayF decayData decayPoint)
open GaussianNameEquivalence (cross_symm cross_diagonal_at)
open GaussianNaturalExponentialDyadicBound (natural_scalar_partial_lower)
open GaussianPositiveExponentialOrder (argument_and_cutoff_monotone radius_real_representation)
open GaussianPositiveExponentialProduct (positive_scalar_sum)
open GaussianPositiveExponentialTermBound (actual_positive_fraction as_lower_bound)
open GaussianPositiveRationalExponentialDecay (expF inverseData inverseQuery inverse_sample_at degree_in_cutoff)
open GaussianRationalFiniteSum (sum_index_congr sum_canonical)
open GaussianRationalLowerBounds (inverse_bound)
open GaussianRationalMetric (bounded qsub comparison_of_cleared)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalPolynomialExponential (scalarSum scalarBody)
open GaussianRationalReciprocal (bound_congr bounded_sum)
open GaussianRationalSyntheticBounds (natCode_represents)
open GaussianGammaCanonicalExponent (constantF)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- At an arbitrary positive rational time at least R, the actual
reciprocal Taylor observation has norm at most `2^(-R)`. -/
theorem inverse_bound_at (R a b p : PTm n) (hb : Γ ⊢[PRAAx] le one b) (h : Γ ⊢[PRAAx] le (R*b) a) :
    Γ ⊢[PRAAx] bounded (ap2 (GaussianNameReciprocal.nameF expF) p (inverseData a b a)) one (unit R) := by
  let K := GaussianRadiusExponentialName.index (a+a) (inverseQuery p)
  let v := radiusPoint a b
  let u := radiusPoint R one
  let s := scalarSum v K
  have time := le_trans (le_congr (Common.mul_one_right R) (.eqRefl _) (mul_le_mul_left R hb)) h
  have room := le_trans time (degree_in_cutoff a a (inverseQuery p))
  have arg := comparison_of_cleared _ _ R a one b (le_refl one) hb
    (radius_real_representation R one (le_refl one)) (radius_real_representation a b hb)
    (le_congr (mul_comm R b) (Common.mul_one_right a).eqSymm h)
  have traversed := argument_and_cutoff_monotone u v R K (actual_positive_fraction R one (le_refl one))
    (actual_positive_fraction a b hb) arg room
  have first := RationalArgmin.rationalLE_congr (Γ := Γ) (.eqRefl _)
    (congrFst (sum_index_congr scalarBody (.eqRefl (succ R)) (fraction_is_radius_point R one (le_refl one))))
    (natural_scalar_partial_lower R)
  have cap : Γ ⊢[PRAAx] RationalArgmin.rationalLE (fstT (radiusPoint (unit R) one))
      (GaussianRationalSyntheticBounds.natCode (unit R)) :=
    comparison_of_cleared _ _ _ _ one one (le_refl one) (le_refl one)
      (radius_real_representation _ _ (le_refl one)) (natCode_represents _) (le_congr (mul_comm one (unit R)).eqSymm (.eqRefl _) (le_refl _))
  have floor := as_lower_bound s (unit R) one (positive_scalar_sum v K (actual_positive_fraction a b hb))
    (sum_canonical scalarBody (succ K) v) (le_refl one)
    (RationalArgmin.transitive cap (RationalArgmin.transitive first traversed))
  exact bound_congr (inverse_sample_at a b a p).eqSymm (.eqRefl _) (.eqRefl _)
    (inverse_bound s _ _ (unit_positive R) (le_refl one) floor)

/-- The finite Gaussian value obeys the same dyadic norm bound plus
the original two observation units. -/
theorem decay_at (R a b p : PTm n) (hb : Γ ⊢[PRAAx] le one b) (h : Γ ⊢[PRAAx] le (R*b) a) :
    Γ ⊢[PRAAx] bounded (ap2 decayF p (decayData a b)) (unit p+two*unit R) (unit R*unit p) := by
  let F := GaussianNameReciprocal.nameF expF
  let x := ap2 decayF p (decayData a b)
  let y := ap2 F p (inverseData a b a)
  have raw := inverse_bound_at R a b p hb h
  have e := cross_symm F decayF (inverseData a b a) (decayData a b) (original_decay_matches_reciprocal a b a hb)
  have err := cross_diagonal_at p e
  have canon := GaussianRadiusExponentialName.sample_canonical (Γ := Γ) constantF (GaussianNameBounds.U constantF (decayPoint a b)) p (decayPoint a b)
  exact bound_congr (GaussianRationalLinearProduct.add_sub_right y x canon) (by ipra_ring) (.eqRefl _)
    (bounded_sum y (qsub x y) one (unit R) two (unit p) (unit_positive R) (unit_positive p) raw err)

#print axioms inverse_bound_at
#print axioms decay_at

end LeanProofs.IPRA.Analysis.TerminalVacuumJacobiDyadicDecay
