import IPRADerivations.Analysis.Exponential.Estimates.Shells.GaussianNamedTimeLower
import IPRADerivations.Analysis.Names.Arithmetic.GaussianWeightedSquare

/-! # A bounded sampler for the exponential of a negative real name

The integer lower bound J is used only in proofs. The sampler reads a
radius and the original time data. At every clock it satisfies the
exact dyadic bound and represents the exponential of the negated time. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianNamedTime

open_ipra

open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono_den)
open GaussianEuclideanDistanceName (pointCN)
open GaussianFastValueCut (recode_bound_iff)
open GaussianNameArithmetic (multiplyF multiplyData)
open GaussianNameEquivalence (crossEquivalent cross_trans)
open GaussianNameRingLaws (negativeF negativeData oneF)
open GaussianPositiveRationalExponentialDecay (inverseQuery)
open GaussianRationalLowerBounds (inverse_bound)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def decayF (f : PR 2) := GaussianNameReciprocal.nameF (positiveF f)
def data (U x : PTm n) := GaussianNameReciprocal.nameData zero (positiveData U x)
ipra_subst data

theorem regular (f : PR 2) (U x J : PTm n) (h : Γ ⊢[PRAAx] input f U x J) :
    Γ ⊢[PRAAx] pointCN (decayF f) (data U x) :=
  GaussianNameReciprocal.name_fast _ _ _
    (GaussianRadiusExponentialName.name_regular f (U+U) x h.andE₁) (apart f U x J h)

theorem value (f : PR 2) (U x J : PTm n) (h : Γ ⊢[PRAAx] input f U x J) :
    Γ ⊢[PRAAx] crossEquivalent (decayF f) (positiveF (negativeF f))
      (data U x) (positiveData U (negativeData x)) := by
  let g := positiveF f
  let v := positiveF (negativeF f)
  let y := positiveData U x
  let z := positiveData U (negativeData x)
  exact GaussianBoundedInverseApartness.reciprocal_matches_inverse g v zero y z
    (GaussianRadiusExponentialName.name_regular f (U+U) x h.andE₁)
    (GaussianRadiusExponentialName.name_regular (negativeF f) (U+U) (negativeData x)
      (GaussianExponentialInverse.negative_input f (U+U) x h.andE₁))
    (apart f U x J h)
    (cross_trans (multiplyF g v) oneF oneF (multiplyData g v y z) x y
      (GaussianExponentialInverse.exponential_inverse f (U+U) x h.andE₁)
      (GaussianBoundedInverseApartness.ones_equivalent x y))

theorem decay_bound (f : PR 2) (U x J p : PTm n) (h : Γ ⊢[PRAAx] input f U x J) :
    Γ ⊢[PRAAx] bounded (ap2 (decayF f) p (data U x)) one (unit J) := by
  have bound := inverse_bound _ _ _ (unit_positive J) (le_refl _)
    (sample_lower f U x J (inverseQuery p) h)
  exact bound_congr (GaussianNameReciprocal.name_at (positiveF f) zero (positiveData U x) p).eqSymm
    (.eqRefl _) (.eqRefl _) ((recode_bound_iff _ _ _ (unit_positive J)).iffMpr bound)

theorem unit_inputs (f : PR 2) (U x J : PTm n) (h : Γ ⊢[PRAAx] input f U x J) :
    Γ ⊢[PRAAx] GaussianWeightedSquare.unitInputs (decayF f) (data U x) := by
  ipra_enter with [h] using [subst_data]
  exact bounded_radius_mono_den (le_refl one) (unit_positive _)
    (decay_bound f _ _ _ (var 0) h)

theorem decay_bound_closed (f : PR 2) : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 4
    (input f (var 0) (var 1) (var 2) ⟶
      bounded (ap2 (decayF f) (var 3) (data (var 0) (var 1))) one (unit (var 2))) :=
  closeUniv 4 (.impI (decay_bound f _ _ _ _ Prf.hyp0))

#print axioms regular
#print axioms value
#print axioms decay_bound
#print axioms unit_inputs
#print axioms decay_bound_closed

end LeanProofs.IPRA.Analysis.GaussianNamedTime
