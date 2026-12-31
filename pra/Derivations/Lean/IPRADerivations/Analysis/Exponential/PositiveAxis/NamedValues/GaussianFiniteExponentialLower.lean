import IPRADerivations.Analysis.Exponential.PositiveAxis.NamedValues.GaussianNamedPositiveExponentialOrder
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianPositiveRadiusBound

/-! # Finite lower bounds for the exponential of a nonnegative rational

An arbitrary Taylor cutoff gives a rational minorant of the named
exponential. At any requested observation we extend the cutoff beyond
both indices and use monotonicity before charging the reference error.
The same ratio bounds the modulus of the finite sum exactly. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.Analysis.GaussianFiniteExponentialLower

open_ipra
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint subst_radiusPoint)
open GaussianGammaCanonicalExponent (constantF constant_at constant_regular)
open GaussianGammaFiniteApproximantName (exponentialInputData exponential_input)
open GaussianNamedPositiveExponentialOrder (realOrder subst_realOrder scalar_coordinate_distance)
open GaussianPositiveRadiusBound (positive_radius positive_self_radius)
open GaussianPositiveRealArithmetic (positive subst_positive positive_as_radius numerator)
open GaussianRadiusExponentialName (nameF inputPrecision index)
open GaussianRationalMetric (bounded subst_distanceBounded)
open GaussianRationalPolynomialExponential (scalarSum subst_scalarSum)
open RationalSupMetric (denominatorOf numeratorOf subst_denominatorOf)
open RationalValueBounds (upper upper_congr upper_triangle upper_of_order upper_of_radius)

variable {n : ℕ} {Γ : List (Fm PTm n)} {V : PTm n}

theorem observation (x K p q : PTm n) (hx : Γ ⊢[PRAAx] positive x) :
    Γ ⊢[PRAAx] upper (fstT (ap2 constantF p (scalarSum x K)))
      (fstT (ap2 (nameF constantF) q (exponentialInputData constantF x)))
      (unit p+unit q) (unit p*unit q) := by
  let R := GaussianNameBounds.U constantF x
  let j := inputPrecision R q
  let L := K+index R q
  have ref := GaussianExponentialReference.finite_reference (Γ := Γ) constantF R x q j L
    (exponential_input _ _ (constant_regular x)) (le_refl _) (le_add_left _ _)
  ipra_rw [constant_at j x] at ref using [subst_distanceBounded,subst_scalarSum]
  have le := GaussianPositiveExponentialOrder.argument_and_cutoff_monotone x x K L hx hx
    (RationalArgmin.reflexive _) (le_add_right _ _)
  have first := upper_of_order _ _ one (unit p) le
  have last := upper_of_radius _ _ _ _ (scalar_coordinate_distance _ _ _ _ (unit_positive q) ref)
  exact upper_congr (congrFst (constant_at p _)).eqSymm (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (upper_triangle _ _ _ _ _ _ _ first last)

theorem partial_order (x K : PTm n) (hx : Γ ⊢[PRAAx] positive x) :
    Γ ⊢[PRAAx] realOrder constantF (nameF constantF) (scalarSum x K)
      (exponentialInputData constantF x) := by
  unfold realOrder
  ipra_enter with [hx] using [subst_positive,subst_scalarSum,exponentialInputData,
    GaussianRadiusExponentialName.subst_data,GaussianNameBounds.subst_U]
  exact observation _ _ _ _ hx

def top (U V K : PTm n) := numerator (fstT (scalarSum (radiusPoint U V) K))
def bottom (U V K : PTm n) := denominatorOf (fstT (scalarSum (radiusPoint U V) K))

ipra_subst top [numerator,numeratorOf,ZT.subst,subst_fstT,subst_scalarSum,subst_radiusPoint]
ipra_subst bottom [subst_denominatorOf,subst_fstT,subst_scalarSum,subst_radiusPoint]

theorem denominator_positive (U V K : PTm n) : Γ ⊢[PRAAx] le one (bottom U V K) :=
  RationalArgmin.denominator_positive _

theorem readback (U K : PTm n) (hv : Γ ⊢[PRAAx] le one V) :
    Γ ⊢[PRAAx] scalarSum (radiusPoint U V) K ≐ radiusPoint (top U V K) (bottom U V K) :=
  positive_as_radius _ (GaussianRationalFiniteSum.sum_canonical _ _ _)
    (GaussianPositiveExponentialProduct.positive_scalar_sum _ _ (positive_radius _ _ hv))

theorem bound (U K : PTm n) (hv : Γ ⊢[PRAAx] le one V) :
    Γ ⊢[PRAAx] bounded (scalarSum (radiusPoint U V) K) (top U V K) (bottom U V K) :=
  (positive_self_radius _ (GaussianPositiveExponentialProduct.positive_scalar_sum _ _ (positive_radius _ _ hv))
    (GaussianRationalFiniteSum.sum_canonical _ _ _)).andE₂

theorem order (U K : PTm n) (hv : Γ ⊢[PRAAx] le one V) :
    Γ ⊢[PRAAx] realOrder constantF (nameF constantF) (radiusPoint (top U V K) (bottom U V K))
      (exponentialInputData constantF (radiusPoint U V)) := by
  ipra_rw [← readback U K hv] using [subst_realOrder]
  exact partial_order _ _ (positive_radius _ _ hv)

theorem denominator_le_numerator (U K : PTm n) (hv : Γ ⊢[PRAAx] le one V) :
    Γ ⊢[PRAAx] le (bottom U V K) (top U V K) := by
  let x := radiusPoint U V
  have hx := positive_radius U V hv
  have c := GaussianPositiveExponentialOrder.argument_and_cutoff_monotone x x zero K hx hx
    (RationalArgmin.reflexive _) (zero_le K)
  have e := (GaussianRationalPolynomialExponential.scalar_sum_zero (Γ := Γ) x).eqTrans
    GaussianDominantPairAlgebra.radius_one.eqSymm
  have h := RationalArgmin.rationalLE_congr (congrFst e) (congrFst (readback U K hv)) c
  exact le_congr (Common.mul_one_right _) (Common.mul_one_right _)
    (GaussianRationalMetric.comparison_to_cleared _ _ _ _ _ _
      (GaussianPositiveExponentialOrder.radius_real_representation one one (le_refl one))
      (GaussianPositiveExponentialOrder.radius_real_representation _ _ (denominator_positive U V K)) h)

theorem numerator_positive (U K : PTm n) (hv : Γ ⊢[PRAAx] le one V) :
    Γ ⊢[PRAAx] le one (top U V K) :=
  le_trans (denominator_positive U V K) (denominator_le_numerator U K hv)

theorem spec (U K : PTm n) (hv : Γ ⊢[PRAAx] le one V) :
    Γ ⊢[PRAAx] le one (bottom U V K) ⋏
      (bounded (scalarSum (radiusPoint U V) K) (top U V K) (bottom U V K) ⋏
        realOrder constantF (nameF constantF) (radiusPoint (top U V K) (bottom U V K))
          (exponentialInputData constantF (radiusPoint U V))) :=
  .andI (denominator_positive _ _ _) (.andI (bound U K hv) (order U K hv))

#print axioms observation
#print axioms partial_order
#print axioms subst_top
#print axioms subst_bottom
#print axioms denominator_positive
#print axioms readback
#print axioms bound
#print axioms order
#print axioms denominator_le_numerator
#print axioms numerator_positive
#print axioms spec

end LeanProofs.IPRA.Analysis.GaussianFiniteExponentialLower
