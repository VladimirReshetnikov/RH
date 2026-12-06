import IPRADerivations.Analysis.Names.Order.GaussianNamedRationalCeiling
import IPRADerivations.Analysis.Exponential.PositiveAxis.NamedValues.GaussianRealExponentialCompactLower
import IPRADerivations.Analysis.Euler.Integration.Decay.GaussianEulerDecayOrder
import IPRADerivations.Analysis.Euler.VerticalBounds.Integrands.GaussianEulerVerticalRealSamples

/-! # Positive rational ceilings of actual signed exponentials

Read one actual exponential observation and add its dyadic error.
The compact lower bound makes the result a strictly positive rational.
The returned independent proximity bound pays just the old query
error and the new observation's own error.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianNamedExponentialCeiling

open_ipra
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEuclideanDistanceName (fraction fraction_represents)
open GaussianGammaCanonicalExponent (constantF constant_regular)
open GaussianNameEquivalence (cross_refl point_at)
open GaussianNamedPositiveExponentialOrder (realOrder)
open GaussianNamedRationalCeiling (observedCeiling order_to_observed_ceiling)
open GaussianPositiveRealArithmetic (sign numerator natural_representation)
open GaussianRadiusExponentialName (input nameF data name_regular)
open GaussianRationalHorner (positive_product canonical_unique)
open GaussianRationalMetric (distanceBounded comparison_to_cleared)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_scaled_left)
open GaussianRationalReciprocal (bound_congr)
open GaussianSignedNameExponentialOrder (realSamples real_sample_at)
open RationalArgmin (denominator_positive rationalLE)
open RationalGaussianEmbedding (embed embed_add embed_canonical embed_from_representation native)
open RationalSupMetric (denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "positiveFraction" => GaussianPositiveRationalLogarithm.fraction

def ceilingNumerator (f : PR 2) (R x p : PTm n) : PTm n :=
  numerator (observedCeiling (nameF f) (data R x) p)

def ceilingDenominator (f : PR 2) (R x p : PTm n) : PTm n :=
  denominatorOf (observedCeiling (nameF f) (data R x) p)

private theorem positive_readback (f : PR 2) (R x p : PTm n)
    (hf : Γ ⊢[PRAAx] input f R x) (fr : Γ ⊢[PRAAx] realSamples f x) :
    let U := ceilingNumerator f R x p
    let V := ceilingDenominator f R x p
    Γ ⊢[PRAAx] GaussianPositiveRationalLogarithm.source U V ⋏
      (embed (observedCeiling (nameF f) (data R x) p) ≐ positiveFraction U V) := by
  intro U V
  let q := observedCeiling (nameF f) (data R x) p
  let B := pw (num 3) R
  have hB : Γ ⊢[PRAAx] le one B := pw_one_le (Common.one_le_succ (num 2)) _
  have hV : Γ ⊢[PRAAx] le one V := denominator_positive q
  have low := GaussianRealExponentialCompactLower.original_observation_lower f p R x hf fr
  have floor : Γ ⊢[PRAAx] rationalLE (fraction one B) q :=
    RationalConvexEndpointBudget.order_of_upper _ _ _ _ (unit_positive p) low
  have reprFloor := fraction_represents (Γ := Γ) one B hB
  have floorSign := GaussianRationalL1.nonnegative_of_representation _ _ _ hB reprFloor
  have signQ := GaussianRationalL1.nonnegative_of_lower _ _ floorSign floor
  have rep : Γ ⊢[PRAAx] RationalArithmetic.represents q (ZT.ofNat U) V := natural_representation q signQ
  have charged := comparison_to_cleared (fraction one B) q one U B V reprFloor rep floor
  have hU : Γ ⊢[PRAAx] le one U := by
    refine .orE (zero_or_succ U) ?_ (Order.zero_lt_of_eq_succ Prf.hyp0)
    have mulZ := (congrMul (Prf.hyp0 : (U ≐ zero) :: Γ ⊢[PRAAx] U ≐ zero) (.eqRefl B)).eqTrans (zero_mul B)
    exact lt_zero_absurd _ (le_trans hV.wk (le_congr (Common.mul_one_right V) mulZ charged.wk))
  refine .andI (.andI hU hV) ?_
  have asFraction : Γ ⊢[PRAAx] q ≐ fraction U V := by
    apply RationalFiniteSum.canonical_equal _ _ _ _ V V
      (RationalArithmetic.add_guard _ _) (RationalNormalForm.normalize_well_formed _ _ hV)
      rep (fraction_represents U V hV) hV hV
    exact ZT.derive rfl
  exact (RationalGaussianEmbedding.embed_congr asFraction).eqTrans (GaussianEulerDecayOrder.fraction_embedding U V hV)

/-- A computed positive rational bounds the actual signed exponential. -/
theorem exponential_ceiling_order (f : PR 2) (R x p : PTm n)
    (hf : Γ ⊢[PRAAx] input f R x) (fr : Γ ⊢[PRAAx] realSamples f x) :
    let U := ceilingNumerator f R x p
    let V := ceilingDenominator f R x p
    Γ ⊢[PRAAx] GaussianPositiveRationalLogarithm.source U V ⋏
      realOrder (nameF f) constantF (data R x) (positiveFraction U V) := by
  intro U V
  have paid := positive_readback f R x p hf fr
  have regular := name_regular f R x hf
  have order := order_to_observed_ceiling (nameF f) (data R x) p regular
  exact .andI paid.andE₁
    (GaussianNamedRealOrderTransport.transport _ _ _ _ _ _ _ _ (cross_refl _ _ regular)
      (GaussianSignedNameExponentialOrder.constant_equal_cross _ _ paid.andE₂) order)

/-- The upper enclosure remains within two of its own dyadic units,
plus the error of an independent actual exponential query. -/
theorem exponential_ceiling_distance (f : PR 2) (R x p t : PTm n)
    (hf : Γ ⊢[PRAAx] input f R x) (fr : Γ ⊢[PRAAx] realSamples f x) :
    let U := ceilingNumerator f R x p
    let V := ceilingDenominator f R x p
    Γ ⊢[PRAAx] distanceBounded (ap2 (nameF f) t (data R x)) (positiveFraction U V)
      (unit p+two*unit t) (unit t*unit p) := by
  intro U V
  let s := data R x
  let q := observedCeiling (nameF f) s p
  let e := embed (fraction one (unit p))
  let v := ap2 (nameF f) p s
  let ceil := positiveFraction U V
  have paid := positive_readback f R x p hf fr
  have reality := real_sample_at (nameF f) s p
    (GaussianEulerVerticalRealSamples.original_exponential_real_samples f R x fr)
  have vRead := RationalGaussianEmbedding.canonical_axis_roundtrip v reality.andE₁ reality.andE₂
  have ceilRead : Γ ⊢[PRAAx] ceil ≐ GaussianRationalHorner.qadd v e :=
    paid.andE₂.eqSymm.eqTrans ((embed_add _ _).eqTrans (GaussianRationalSyntheticDivision.qadd_congr vRead (.eqRefl _)))
  have up := unit_positive (Γ := Γ) p
  have ut := unit_positive (Γ := Γ) t
  have bound := bound_congr ((GaussianEulerDecayOrder.fraction_embedding one (unit p) up).eqTrans
    (GaussianEulerDecayFactorBounds.fraction_is_radius_point one (unit p) up)).eqSymm (.eqRefl _) (.eqRefl _)
    (GaussianDominantPairAlgebra.radius_bounded one (unit p) up)
  have close : Γ ⊢[PRAAx] distanceBounded ceil v one (unit p) :=
    distance_congr ceilRead.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
      (bound_congr (GaussianRationalSyntheticDivision.qadd_sub_cancel v e (embed_canonical _)).eqSymm (.eqRefl _) (.eqRefl _) bound)
  have cofinal := point_at (nameF f) s p t (name_regular f R x hf)
  have combined := distance_triangle_scaled_left up ut close
    (distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (mul_comm _ _) cofinal)
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_symmetric _ _ _ _ (positive_product _ _ ut up) combined)

end LeanProofs.IPRA.Analysis.GaussianNamedExponentialCeiling
