import IPRADerivations.Analysis.Exponential.Estimates.GaussianExponentialLinearRemainder
import IPRADerivations.Analysis.Exponential.PositiveAxis.FiniteEstimates.GaussianPositiveExponentialTermBound
import IPRADerivations.Analysis.Names.Differences.GaussianNamedDifference
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianRationalQuotientPerturbation
import IPRADerivations.Analysis.Beta.EulerProducts.GaussianEulerBetaPrimitivePascal

/-!
# A finite sampled change of geometric rate

The independently chosen physical increment is (1/S). For a nonnegative
rational log slope, the reciprocal of the actual finite positive
exponential is a unit-disk geometric multiplier. Its first difference,
divided by the physical increment, is close to the negative log slope.
-/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaExponentialRateStep

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianDominantPairAlgebra
  (radiusPoint radiusNumerator radius_bounded radius_congr radius_multiply radius_numerator_norm radius_represents)
open GaussianEulerBetaPrimitivePascal (right_product_difference)
open GaussianExponentialLinearRemainder (original_finite_linear_remainder)
open GaussianRationalPolynomialExponential (scalarSum)
open GaussianNamedDifference (difference_distance)
open GaussianPositiveExponentialTermBound (original_monomial_lower)
open GaussianRationalDistanceOrder
  (distance_congr distance_radius_mono distance_triangle_same norm_from_distance_same)
open GaussianRationalHorner (canonical ofGaussian_canonical positive_product qadd qmul qzero)
open GaussianRationalLowerBounds
  (inverse_bound lower lower_congr lower_from_representation reciprocal_identity_of_lower)
open GaussianRationalMetric (bounded distanceBounded qnegative qnegative_canonical qsub qsub_canonical)
open GaussianRationalPowerAlgebra (qmul_commutative swap_last)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalQuotientPerturbation (quotient)
open GaussianRationalReciprocal (bound_congr bounded_negative qone reciprocal reciprocal_canonical)
open GaussianRationalRoundedPower (distance_mul_left_one multiplication_difference)
open GaussianRationalSyntheticDivision (qadd_sub_cancel qmul_congr qmul_zero_left qsub_congr qzero_add reverse_difference)
open GaussianReciprocalHorner (qadd_zero_right qmul_associative qmul_one_right)
open GaussianPolynomialDeterminantTerms (one_mul_canonical)
open Products (fact)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def input (A F S : PTm n) : PTm n := radiusPoint A (F*S)

def multiplier (A F S K : PTm n) : PTm n := reciprocal (scalarSum (input A F S) K)

private theorem radius_canonical (A F : PTm n) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] canonical (radiusPoint A F) :=
  ofGaussian_canonical (radiusNumerator A) F hF

theorem fine_step_lower (S : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] lower (radiusPoint one S) one S := by
  have norm := (radius_numerator_norm (Γ := Γ) (one : PTm n)).eqTrans (one_mul one)
  exact lower_from_representation (radiusPoint one S) (radiusNumerator one) S one S hS hS
    (radius_represents one S hS) (le_congr
      (by ipra_ring : Γ ⊢[PRAAx] S*S ≐ one*one*(S*S))
      (congrMul (.eqRefl (S*S)) norm.eqSymm) (le_of_eq_add (d := zero) (by ipra_ring)))

private theorem positive_exponential_floor (A F S K : PTm n)
    (hF : Γ ⊢[PRAAx] le one F) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] lower (scalarSum (input A F S) K) one one := by
  have floor := original_monomial_lower A (F*S) zero K (positive_product _ _ hF hS) (zero_le K)
  exact lower_congr (.eqRefl _) (pw_zero A)
    ((congrMul (fact_zero zero) (pw_zero (F*S))).eqTrans (one_mul one)) floor

private theorem input_bound (A F S C : PTm n)
    (hF : Γ ⊢[PRAAx] le one F) (hS : Γ ⊢[PRAAx] le one S)
    (hC : Γ ⊢[PRAAx] le A (C*F)) : Γ ⊢[PRAAx] bounded (input A F S) C S :=
  bounded_radius_mono _ _ _ _ _ (positive_product _ _ hF hS) hS
    (le_congr (.eqRefl (A*S)) (by ipra_ring) (mul_le_mul_right S hC))
    (radius_bounded A (F*S) (positive_product _ _ hF hS))

private theorem slope_bound (A F C : PTm n) (hF : Γ ⊢[PRAAx] le one F)
    (hC : Γ ⊢[PRAAx] le A (C*F)) : Γ ⊢[PRAAx] bounded (radiusPoint A F) C one :=
  bounded_radius_mono _ _ _ _ _ hF (le_refl one)
    (le_congr (Common.mul_one_right A).eqSymm (.eqRefl _) hC) (radius_bounded A F hF)

private theorem subtract_from_zero (x : PTm n) : Γ ⊢[PRAAx] qsub qzero x ≐ qnegative x :=
  qzero_add (qnegative x) (qnegative_canonical x)

private theorem divided_input (A F S : PTm n) (hF : Γ ⊢[PRAAx] le one F) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] quotient (input A F S) (radiusPoint one S) ≐ radiusPoint A F := by
  let t := radiusPoint one S
  let w := radiusPoint A F
  let r := reciprocal t
  have product : Γ ⊢[PRAAx] qmul t w ≐ input A F S :=
    (radius_multiply one S A F hS hF).eqTrans (radius_congr (one_mul A) (mul_comm S F))
  have inverse := reciprocal_identity_of_lower t one S (le_refl one) hS (fine_step_lower S hS)
  exact (qmul_congr product.eqSymm (.eqRefl r)).eqTrans
    ((swap_last t w r).eqTrans ((qmul_congr inverse (.eqRefl w)).eqTrans
      (one_mul_canonical w (radius_canonical A F hF))))

private theorem divided_negative_input (A F S : PTm n)
    (hF : Γ ⊢[PRAAx] le one F) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] quotient (qnegative (input A F S)) (radiusPoint one S) ≐ qnegative (radiusPoint A F) := by
  let x := input A F S
  let r := reciprocal (radiusPoint one S)
  exact (qmul_congr (subtract_from_zero x).eqSymm (.eqRefl r)).eqTrans
    ((right_product_difference qzero x r).eqTrans
      ((qsub_congr (qmul_zero_left r) (divided_input A F S hF hS)).eqTrans (subtract_from_zero _)))

private theorem reciprocal_difference (v : PTm n) (hv : Γ ⊢[PRAAx] lower v one one) :
    Γ ⊢[PRAAx] qsub (reciprocal v) qone ≐ qmul (reciprocal v) (qsub qone v) := by
  let u := reciprocal v
  have inverse := (qmul_commutative u v).eqTrans
    (reciprocal_identity_of_lower v one one (le_refl one) (le_refl one) hv)
  exact (qsub_congr (qmul_one_right u (reciprocal_canonical v)).eqSymm inverse.eqSymm).eqTrans
    (multiplication_difference u qone v)

/-- All three bounds concern the actual finite rate multiplier. The
last budget is for the normalization by the physical step (1/S). -/
theorem multiplier_step (A F S C K : PTm n)
    (hF : Γ ⊢[PRAAx] le one F) (hS : Γ ⊢[PRAAx] le one S)
    (hC : Γ ⊢[PRAAx] le A (C*F)) (small : Γ ⊢[PRAAx] le C S) (hK : Γ ⊢[PRAAx] le one K) :
    let u := multiplier A F S K
    Γ ⊢[PRAAx] bounded u one one ⋏
      distanceBounded u qone (two*C) S ⋏
      distanceBounded (quotient (qsub u qone) (radiusPoint one S))
        (qnegative (radiusPoint A F)) (num 3*C*C) S := by
  intro u
  let x := input A F S
  let s := radiusPoint A F
  let t := radiusPoint one S
  let v := scalarSum x K
  let d := qsub qone v
  let B := S*S
  let cs := qnegative s
  have hB := positive_product S S hS hS
  have hx := input_bound A F S C hF hS hC
  have hs := slope_bound A F C hF hC
  have hv := positive_exponential_floor A F S K hF hS
  have hu := inverse_bound v one one (le_refl one) (le_refl one) hv
  have vLinear := original_finite_linear_remainder x C S K hS small hx
    (radius_canonical A (F*S) (positive_product _ _ hF hS)) hK
  have dropOne : Γ ⊢[PRAAx] qsub (qadd qone x) qone ≐ x :=
    qadd_sub_cancel qone x (radius_canonical A (F*S) (positive_product _ _ hF hS))
  have reverse : Γ ⊢[PRAAx] qnegative (qsub (qadd qone x) qone) ≐ qnegative x := by
    ipra_congr (qnegative (var 0) : PTm 1) with [dropOne]
      using [GaussianRationalMetric.subst_qnegative]
  have target := (reverse_difference (qadd qone x) qone).eqTrans reverse
  have dNear : Γ ⊢[PRAAx] distanceBounded d (qnegative x) (C*C) B :=
    distance_congr (.eqRefl d) target (zero_add _) (.eqRefl B)
      (difference_distance qone qone v (qadd qone x) zero (C*C) B hB (distance_refl_zero qone B hB) vLinear)
  have squaredBudget : Γ ⊢[PRAAx] le ((C*C)*S) (C*B) :=
    le_congr (by ipra_ring) (by dsimp [B]; ipra_ring) (mul_le_mul_left (C*S) small)
  have dSmall : Γ ⊢[PRAAx] distanceBounded d (qnegative x) C S :=
    distance_radius_mono d (qnegative x) (C*C) B C S hB hS squaredBudget dNear
  have dBound : Γ ⊢[PRAAx] bounded d (two*C) S :=
    bound_congr (.eqRefl _) (by ipra_ring) (.eqRefl S)
      (norm_from_distance_same hS dSmall (bounded_negative x C S hS hx))
  have uNear : Γ ⊢[PRAAx] distanceBounded u qone (two*C) S :=
    bound_congr (reciprocal_difference v hv).eqSymm (one_mul _) (.eqRefl _)
      (GaussianRationalReciprocal.bounded_product_one_left hS hu dBound)
  have hInv := inverse_bound t one S (le_refl one) hS (fine_step_lower S hS)
  have divError := distance_mul_left_one hB hInv dNear
  have actual : Γ ⊢[PRAAx] quotient d t ≐ qmul (reciprocal t) d := qmul_commutative d (reciprocal t)
  have ref : Γ ⊢[PRAAx] qmul (reciprocal t) (qnegative x) ≐ cs :=
    (qmul_commutative (reciprocal t) (qnegative x)).eqTrans (divided_negative_input A F S hF hS)
  have linear : Γ ⊢[PRAAx] distanceBounded (quotient d t) cs (C*C) S :=
    distance_radius_mono _ _ _ _ _ _ hB hS (le_of_eq_add (d := zero) (by ipra_ring))
      (distance_congr actual.eqSymm ref (.eqRefl _) (.eqRefl _) divError)
  have mulAt : Γ ⊢[PRAAx] quotient (qsub u qone) t ≐ qmul u (quotient d t) :=
    (qmul_congr (reciprocal_difference v hv) (.eqRefl _)).eqTrans (qmul_associative u d (reciprocal t))
  have first : Γ ⊢[PRAAx] distanceBounded (quotient (qsub u qone) t) (qmul u cs) (C*C) S :=
    distance_congr mulAt.eqSymm (.eqRefl _) (one_mul _) (.eqRefl _)
      (distance_mul_left_one hS hu linear)
  have last : Γ ⊢[PRAAx] distanceBounded (qmul u cs) cs (C*(two*C)) S :=
    distance_congr (qmul_commutative cs u) (qmul_one_right cs (qnegative_canonical _)) (.eqRefl _) (.eqRefl _)
      (distance_mul_left_one hS (bounded_negative s C one (le_refl one) hs) uNear)
  exact .andI hu (.andI uNear (distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ hS first last)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaExponentialRateStep
