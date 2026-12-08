import IPRADerivations.Analysis.Gamma.Digamma.LogGammaDerivative.Fractions.GaussianLogGammaEulerDigammaFractionsCofinal
import IPRADerivations.Analysis.Gamma.EulerProducts.LogGamma.Derivatives.GaussianLogGammaEulerLinearSlope
import IPRADerivations.Analysis.Gamma.EulerProducts.LogGamma.NamedValues.GaussianLogGammaEulerPositiveAxis
import IPRADerivations.Analysis.Gamma.Digamma.GaussianGammaDigammaSeries
import IPRADerivations.Analysis.Beta.EulerProducts.GaussianEulerBetaProductPascal
import IPRADerivations.Analysis.Names.FiniteOperations.Sums.GaussianNamedAddRate
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics

/-!
# The two digamma series on the positive rational axis

The complex C27 reciprocal rows agree with the native C28 rows at positive
rational inputs. At the same final reciprocal row, the two finite
corrections differ by one terminal reciprocal.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.Analysis.GaussianLogGammaEulerDigammaPositiveAxis

open_ipra
open ComplexLogarithmRemainder (scale oneCode)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianGammaCanonicalExponent (constantF harmonicPoint)
open GaussianGammaDerivativeAtOne (negativeGammaF negativeGammaData negativeGamma_regular)
open GaussianGammaDigammaFiniteSum (reciprocal_entry)
open GaussianLogGammaEulerHead (argument)
open GaussianLogGammaEulerRepresentation (subst_argument)
open GaussianLogGammaEulerReciprocalSlope (shiftedPoint rowBody reciprocalSum row_at)
open GaussianLogGammaEulerResidualDomain (native)
open GaussianLogGammaEulerResidualRadius (radius)
open GaussianNameEquivalence (crossEquivalent cross_symm cross_trans)
open GaussianNamedInverseRate (rateNumerator rateDenominator rate_at denominator_positive)
open GaussianPositiveRationalLogarithm (fraction)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric)
open GaussianRationalFiniteSum (termsEqual)
open GaussianRationalHorner (positive_product qadd qmul)
open GaussianRationalMetric (qsub distanceBounded)
open GaussianRationalReciprocal (qone reciprocal)
open GaussianRationalSyntheticDivision (qadd_congr qsub_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "realSource" => GaussianStirlingGammaLogarithm.source
local notation "realBody" => GaussianGammaDigammaFiniteSum.reciprocalBody
local notation "realSum" => GaussianGammaDigammaFiniteSum.reciprocalSum
local notation "realPart" => GaussianGammaDigammaSeries.partialValue
local notation "complexPart" => GaussianLogGammaEulerDigammaFractions.correction
local notation "finiteF" => GaussianLogGammaEulerDigammaFractions.nameF
local notation "finiteData" => GaussianLogGammaEulerDigammaFractions.data
local notation "realFiniteF" => GaussianGammaDigammaSeries.nameF
local notation "realFiniteData" => GaussianGammaDigammaSeries.data
local notation "realF" => GaussianGammaDigammaNative.nameF
local notation "realData" => GaussianGammaDigammaNative.data
local notation "slopeF" => GaussianLogGammaEulerReciprocalSlopeCofinal.nameF
local notation "slopeData" => GaussianLogGammaEulerReciprocalSlopeCofinal.canonicalData
local notation "complexF" => GaussianLogGammaEulerDigammaFractionsCofinal.nameF
local notation "complexData" => GaussianLogGammaEulerDigammaFractionsCofinal.data

private theorem half_plane (A D : PTm n) (h : Γ ⊢[PRAAx] realSource A D) :
    Γ ⊢[PRAAx] GaussianRightHalfPlaneLogarithm.source A D zero :=
  .andI (.andI h.andE₁ (.orI₁ (.eqRefl _))) h.andE₂

private theorem argument_axis (A D : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] argument A zero D zero ≐ fraction A D :=
  GaussianGammaFiniteValueProperness.fraction_equal (native A zero zero) (scale A oneCode) D hD
    (GaussianLogGammaEulerPositiveAxis.native_axis_equal A zero (.orI₁ (.eqRefl _)))

private theorem fraction_reciprocal (A D : PTm n) (hA : Γ ⊢[PRAAx] le one A)
    (hD : Γ ⊢[PRAAx] le one D) : Γ ⊢[PRAAx] reciprocal (fraction A D) ≐ fraction D A := by
  ipra_gauss_eq

theorem row_agrees (A D k : PTm n) (h : Γ ⊢[PRAAx] realSource A D) :
    Γ ⊢[PRAAx] inst2 rowBody k (argument A zero D zero) ≐ inst2 realBody k (pairT A D) := by
  have ha := le_trans h.andE₁ (le_add_right A (k*D))
  have x := (GaussianLogGammaEulerLinearSlope.shifted_point A zero D zero k h.andE₂).eqTrans
    (argument_axis (A+k*D) D h.andE₂)
  exact (row_at (argument A zero D zero) k).eqTrans
    ((GaussianNameReciprocal.reciprocal_congr x).eqTrans
      ((fraction_reciprocal (A+k*D) D ha h.andE₂).eqTrans (reciprocal_entry A D k).eqSymm))

theorem reciprocal_sum_agrees (A D N : PTm n) (h : Γ ⊢[PRAAx] realSource A D) :
    Γ ⊢[PRAAx] reciprocalSum A zero D zero N ≐ realSum A D N := by
  apply GaussianRationalFiniteSum.sum_congr_bounded rowBody realBody N (argument A zero D zero) (pairT A D)
  ipra_enter [_hi] with [h]
  simpa only [termsEqual,subst_argument,subst_pairT,ConciseIPRA.PTm.subst_zero] using
    row_agrees _ _ (var 0) h

theorem correction_endpoint (A D N : PTm n) (h : Γ ⊢[PRAAx] realSource A D) :
    Γ ⊢[PRAAx] complexPart A zero D zero N ≐
      qsub (realPart A D N) (reciprocal (shiftedPoint (argument A zero D zero) N)) := by
  let z := argument A zero D zero
  let w := reciprocal (shiftedPoint z N)
  have e : Γ ⊢[PRAAx] reciprocalSum A zero D zero (succ N) ≐ qadd (realSum A D N) w :=
    (GaussianRationalFiniteSum.sum_succ rowBody N z).eqTrans
      (qadd_congr (reciprocal_sum_agrees A D N h) (row_at z N))
  exact (GaussianLogGammaEulerDigammaFractions.correction_value A zero D zero N h.andE₂).eqTrans
    ((qsub_congr (.eqRefl _) e).eqTrans
      (GaussianRationalInverseQuadraticAlgebra.subtract_sum (harmonicPoint N) (realSum A D N) w).eqSymm)

theorem correction_distance (A D N : PTm n) (h : Γ ⊢[PRAAx] realSource A D)
    (hN : Γ ⊢[PRAAx] le one N) : Γ ⊢[PRAAx] distanceBounded (complexPart A zero D zero N) (realPart A D N) one N := by
  let c := complexPart A zero D zero N
  let x := realPart A D N
  let z := shiftedPoint (argument A zero D zero) N
  let w := reciprocal z
  have recover : Γ ⊢[PRAAx] qsub x c ≐ w := by
    ipra_gauss_eq with [correction_endpoint A D N h]
  have bound := GaussianRationalReciprocal.inverse_bound z N hN
    (GaussianLogGammaEulerReciprocalSlope.shifted_lower A zero D zero N (half_plane A D h))
  exact distance_symmetric x c one N hN
    (GaussianRationalReciprocal.bound_congr recover.eqSymm (.eqRefl _) (.eqRefl _) bound)

theorem finite_observations (A D N p q : PTm n) (h : Γ ⊢[PRAAx] realSource A D)
    (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] distanceBounded (ap2 finiteF p (finiteData A zero D zero N)) (ap2 realFiniteF q (realFiniteData A D N))
      (rateNumerator one N p q) (rateDenominator N p q) := by
  let C := complexPart A zero D zero N
  let R := realPart A D N
  have move := GaussianNamedAddRate.constant_rate C R one N hN (correction_distance A D N h hN)
  have common := GaussianNamedAddRate.self_rate (Γ := Γ) negativeGammaF negativeGammaData negativeGamma_regular
  have raw := GaussianNamedAddRate.independent_at negativeGammaF constantF negativeGammaF constantF
    negativeGammaData C negativeGammaData R zero one one N p q (.andI (.andI (le_refl one) hN) (.andI common move))
  exact distance_congr (.eqRefl _) (.eqRefl _)
    (by unfold rateNumerator GaussianNamedRateComposition.leadingNumerator GaussianNamedRateComposition.leadingDenominator; ipra_ring)
    (by unfold rateDenominator GaussianNamedRateComposition.leadingDenominator; ipra_ring) raw

private theorem slope_observations (A D p q : PTm n) (h : Γ ⊢[PRAAx] realSource A D) :
    Γ ⊢[PRAAx] distanceBounded (ap2 slopeF p (slopeData A zero D zero)) (ap2 realF q (realData A D))
      (unit p+unit q) (unit p*unit q) := by
  let X := ap2 slopeF p (slopeData A zero D zero)
  let Y := ap2 realF q (realData A D)
  let P := unit p
  let Q := unit q
  let L := radius A zero + two
  let C := L + A + num 5
  have hp := unit_positive (Γ := Γ) p
  have hq := unit_positive (Γ := Γ) q
  have hpq := positive_product _ _ hp hq
  apply GaussianRationalSlackRemoval.slack_removal_at (qsub X Y) (P+Q) (P*Q) C hpq
  let t := GaussianRationalSlackRemoval.precision (qsub X Y) (P+Q) (P*Q) C
  let N := unit t
  let W := (P*Q)*N
  have ht := unit_positive (Γ := Γ) t
  have a₁ := rate_at slopeF finiteF (slopeData A zero D zero) (finiteData A zero D zero N) L N p t
    (GaussianLogGammaEulerDigammaFractionsRate.canonical_fraction_rate A zero D zero N (half_plane A D h) ht)
  have b₀ := finite_observations A D N t t h ht
  have c₁ := rate_at realF realFiniteF (realData A D) (realFiniteData A D N) A N q t
    (GaussianGammaDigammaSeries.original_rate A D N h ht)
  change Γ ⊢[PRAAx] distanceBounded X Y ((P+Q)*N+C*(P*Q)) W
  ipra_metric_chain [a₁, b₀, c₁]
    with [denominator_positive N p t ht, denominator_positive N t t ht, denominator_positive N q t ht]
    using [rateNumerator, rateDenominator]

theorem original_gamma_derivative_over_gamma (A D : PTm n) (h : Γ ⊢[PRAAx] realSource A D) :
    Γ ⊢[PRAAx] crossEquivalent complexF realF (complexData A zero D zero) (realData A D) := by
  have direct : Γ ⊢[PRAAx] crossEquivalent slopeF realF (slopeData A zero D zero) (realData A D) := by
    ipra_enter [] with [h]
    simpa only [crossEquivalent,GaussianLogGammaEulerReciprocalSlopeCofinal.canonicalData,
      GaussianLogGammaEulerReciprocalSlopeCofinal.subst_data,GaussianLogGammaEulerResidualRadius.subst_radius,
      GaussianGammaDigammaNative.subst_data,ConciseIPRA.PTm.subst_zero] using slope_observations _ _ (var 1) (var 0) h
  have literal := GaussianLogGammaEulerDigammaFractionsCofinal.cofinal_equivalent A zero D zero (half_plane A D h)
  exact cross_trans complexF slopeF realF _ _ _ (cross_symm slopeF complexF _ _ literal) direct

theorem actual_complex_digamma_positive_axis_is_original_closed :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 2
      (realSource (var 0) (var 1) ⟶ crossEquivalent complexF realF
        (complexData (var 0) zero (var 1) zero) (realData (var 0) (var 1))) :=
  closeUniv 2 (.impI (original_gamma_derivative_over_gamma _ _ Prf.hyp0))

end LeanProofs.IPRA.Analysis.GaussianLogGammaEulerDigammaPositiveAxis
