import IPRADerivations.Analysis.Polynomials.Horner.GaussianContractiveHornerTail
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorUniformCoefficientBound
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightRawDifference
import IPRADerivations.Analysis.Polynomials.Horner.GaussianRationalHornerDerivativeDilation
import IPRADerivations.Analysis.Polynomials.Horner.GaussianRationalContractiveDifference
import IPRADerivations.Analysis.Euler.Integration.Incomplete.IntegerValues.GaussianEulerIncompleteFactorialDenominator

/-! A fixed disk gap gives stage-independent derivative and mesh bounds for the principal buffer. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightUniformDerivative

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded radius_congr)
open GaussianEulerIncompleteFactorialDenominator (radius_rescale)
open GaussianRationalContractiveDifference (dividedValue divided_derivative_bound value_increment)
open GaussianRationalHorner (canonical evaluate positive_product qmul qmul_canonical)
open GaussianRationalHornerDerivativeDilation (derivative_unscaled)
open GaussianRationalInvertibleNorm (qmul_roundtrip)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalPolynomialDilation (dilated dilation_evaluation)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (bound_congr bounded_product bounded_product_one)
open GaussianRationalRootLogDerivative (derivative_congr)
open GaussianRationalRoundedPower (multiplication_difference)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr)
open GaussianRationalTranslation (evaluate_congr)
open GaussianRationalTravelScaling (inverse inverse_radius inverse_unit radius ratio)
open GaussianReciprocalHorner (qmul_associative)
open PrincipalRightRawDifference (adjacentQuotient)
open PrincipalTaylorActiveRadius (three_le_eight_anchor)
open PrincipalTaylorActiveWeight (quarterScale radius_read)
open PrincipalTaylorSplit (source source_length)
open PrincipalTaylorUniformCoefficientBound (quarterTable sourceCoefficientCap source_coefficients_bounded)
open QuadraticTaylorSplit (horizon)
open QuarticTaylorBudgets (anchor_positive)
open QuarticTaylorCoefficientProgram (anchor)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

def innerNumerator (J : PTm n) : PTm n := monus (num 8*anchor J) (num 3)
def outerNumerator (J : PTm n) : PTm n := succ (innerNumerator J)

def derivativeCap (q J : PTm n) : PTm n := sourceCoefficientCap q J*outerNumerator J*outerNumerator J

private theorem eight_le_outer (J : PTm n) : Γ ⊢[PRAAx] le (num 8) (outerNumerator J) := by
  have hA := QuarticTaylorBudgets.anchor_at_least_1024 (Γ := Γ) J
  have h2 : Γ ⊢[PRAAx] le two (anchor J) :=
    le_trans (le_of_eq_add (d := num 1022) (by ipra_ring)) hA
  have e := natEq (eq_add_of_le (three_le_eight_anchor (Γ := Γ) J))
  unfold outerNumerator innerNumerator
  ipra_le 8*sl h2+sl (zero_le (num 6 : PTm n)) using linear_combination -e

theorem outer_radius_is_quarter (J : PTm n) :
    Γ ⊢[PRAAx] radius (outerNumerator J) (num 8) ≐ quarterScale J := by
  let A := anchor J
  let R := monus (num 4*A) one
  have hA := anchor_positive (Γ := Γ) J
  have b₁ : Γ ⊢[PRAAx] le one (num 4*A) :=
    le_trans (Common.one_le_succ (num 3))
      (le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left (num 4) hA))
  have e₁ := natEq (eq_add_of_le b₁)
  have e₂ := natEq (eq_add_of_le (three_le_eight_anchor (Γ := Γ) J))
  have e : Γ ⊢[PRAAx] outerNumerator J ≐ R*two := by
    apply deriveNat
    dsimp only [outerNumerator,innerNumerator,R,A]
    ipra_simps
    linear_combination 2*e₁-e₂
  exact (radius_congr e (by ipra_ring)).eqTrans
    ((radius_rescale R (num 4) two (Common.one_le_succ (num 3)) Common.one_le_two).eqTrans (radius_read J))

private theorem model_query (J z : PTm n)
    (hz : Γ ⊢[PRAAx] bounded z (innerNumerator J) (num 8)) :
    Γ ⊢[PRAAx] bounded (ratio (outerNumerator J) (num 8) z) (innerNumerator J) (outerNumerator J) := by
  let R := outerNumerator J
  let D : PTm n := num 8
  have hD : Γ ⊢[PRAAx] le one D := Common.one_le_succ (num 7)
  have hR := le_trans hD (eight_le_outer J)
  exact bounded_radius_mono _ _ _ _ _ (positive_product _ _ hR hD) hR
    (le_of_eq_add (d := zero) (by ipra_ring))
    (bounded_product _ _ _ _ _ _ hR hD (radius_bounded D R hR) hz)

private theorem model_derivative (q J k z : PTm n) :
    Γ ⊢[PRAAx] qmul (inverse (outerNumerator J) (num 8))
      (GaussianRationalHornerDerivative.evaluate (quarterTable q J k) (ratio (outerNumerator J) (num 8) z)) ≐
      GaussianRationalHornerDerivative.evaluate (source q J k) z := by
  let R := outerNumerator J
  let D : PTm n := num 8
  let C := source q J k
  let N := horizon q J k
  let w := ratio R D z
  have hD : Γ ⊢[PRAAx] le one D := Common.one_le_succ (num 7)
  have hR := le_trans hD (eight_le_outer J)
  have e : Γ ⊢[PRAAx] quarterTable q J k ≐ dilated C N (radius R D) := by
    change Γ ⊢[PRAAx] dilated C N (quarterScale J) ≐ dilated C N (radius R D)
    ipra_congr (dilated (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl C,.eqRefl N,(outer_radius_is_quarter J).eqSymm]
  exact (qmul_congr (.eqRefl _) (derivative_congr e (.eqRefl w))).eqTrans
    (derivative_unscaled C N R D z (source_length q J k) hR hD)

theorem scheduled_derivative_bounded (q J k z : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hz : Γ ⊢[PRAAx] bounded z (innerNumerator J) (num 8)) :
    Γ ⊢[PRAAx] bounded (GaussianRationalHornerDerivative.evaluate (source q J k) z) (derivativeCap q J) one := by
  have cap := GaussianRationalContractiveHorner.derivative_bounded (quarterTable q J k) _ (innerNumerator J)
    (sourceCoefficientCap q J) (model_query J z hz) (source_coefficients_bounded q J k hq)
  have hi := inverse_unit (Γ := Γ) (outerNumerator J) (num 8) (Common.one_le_succ (num 7)) (eight_le_outer J)
  exact bound_congr (model_derivative q J k z) (one_mul _) (.eqRefl _) (bounded_product_one hi cap)

private theorem model_value (q J k z : PTm n) (hz : Γ ⊢[PRAAx] canonical z) :
    Γ ⊢[PRAAx] evaluate (quarterTable q J k) (ratio (outerNumerator J) (num 8) z) ≐ evaluate (source q J k) z := by
  let R := outerNumerator J
  let D : PTm n := num 8
  let C := source q J k
  let N := horizon q J k
  let w := ratio R D z
  let r := radius R D
  let ir := inverse R D
  have hD : Γ ⊢[PRAAx] le one D := Common.one_le_succ (num 7)
  have hR := le_trans hD (eight_le_outer J)
  have ei := (qmul_commutative r ir).eqTrans (inverse_radius R D hR hD)
  have read := (qmul_congr (outer_radius_is_quarter J).eqSymm (.eqRefl w)).eqTrans
    (qmul_roundtrip r ir z ei hz)
  exact (dilation_evaluation C N (quarterScale J) w (source_length q J k)).eqTrans
    (evaluate_congr (.eqRefl _) read)

/-- Allow either orientation of a mesh segment. The argument of the derivative
is always the first point, and the inverse step is supplied explicitly. -/
theorem scheduled_derivative_error_at_step (q J k z w t u S : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hS : Γ ⊢[PRAAx] le one S)
    (hz : Γ ⊢[PRAAx] bounded z (innerNumerator J) (num 8))
    (hw : Γ ⊢[PRAAx] bounded w (innerNumerator J) (num 8))
    (cz : Γ ⊢[PRAAx] canonical z) (cw : Γ ⊢[PRAAx] canonical w)
    (step : Γ ⊢[PRAAx] qsub w z ≐ t) (ht : Γ ⊢[PRAAx] bounded t one S)
    (hu : Γ ⊢[PRAAx] qmul u t ≐ GaussianRationalReciprocal.qone) :
    let C := source q J k
    let R := outerNumerator J
    Γ ⊢[PRAAx] distanceBounded (qmul u (qsub (evaluate C w) (evaluate C z)))
      (GaussianRationalHornerDerivative.evaluate C z) (derivativeCap q J*R) S := by
  intro C R
  let E := quarterTable q J k
  let ir := inverse R (num 8)
  let a := ratio R (num 8) z
  let b := ratio R (num 8) w
  let v := dividedValue E a b
  have inv := inverse_unit (Γ := Γ) R (num 8) (Common.one_le_succ (num 7)) (eight_le_outer J)
  have delta := (multiplication_difference ir w z).eqTrans (qmul_congr (.eqRefl _) step)
  have gap : Γ ⊢[PRAAx] distanceBounded b a one S :=
    bound_congr delta.eqSymm (by ipra_ring) (by ipra_ring)
      (bounded_product _ _ _ _ _ _ (le_refl one) hS inv ht)
  have slope := divided_derivative_bound E a b (innerNumerator J) (sourceCoefficientCap q J) one S
    (source_coefficients_bounded q J k hq) (model_query J z hz) (model_query J w hw) hS gap
  have diff := (qsub_congr (model_value q J k w cw).eqSymm (model_value q J k z cz).eqSymm).eqTrans
    ((value_increment E a b).eqTrans (qmul_congr delta (.eqRefl _)))
  have group : Γ ⊢[PRAAx] qmul (qmul ir t) v ≐ qmul t (qmul ir v) :=
    (qmul_congr (qmul_commutative ir t) (.eqRefl _)).eqTrans (qmul_associative t ir v)
  have read := (qmul_congr (.eqRefl u) (diff.eqTrans group)).eqTrans
    (qmul_roundtrip _ _ _ hu (qmul_canonical _ _))
  have perturb := bounded_product _ _ _ _ _ _ (le_refl one) hS inv slope
  exact bound_congr ((qsub_congr read (model_derivative q J k z).eqSymm).eqTrans
    (multiplication_difference ir v (GaussianRationalHornerDerivative.evaluate E a))).eqSymm
    (by dsimp only [derivativeCap,R,outerNumerator]; ipra_ring) (by ipra_ring) perturb

/-- The original source difference quotient has a uniform finite-mesh
error at any pair in the inner disk separated by one real mesh step. -/
theorem scheduled_adjacent_derivative_error (q J k z w S : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hS : Γ ⊢[PRAAx] le one S)
    (hz : Γ ⊢[PRAAx] bounded z (innerNumerator J) (num 8))
    (hw : Γ ⊢[PRAAx] bounded w (innerNumerator J) (num 8))
    (cz : Γ ⊢[PRAAx] canonical z) (cw : Γ ⊢[PRAAx] canonical w)
    (step : Γ ⊢[PRAAx] qsub w z ≐ radiusPoint one S) :
    let C := source q J k
    let R := outerNumerator J
    Γ ⊢[PRAAx] distanceBounded (adjacentQuotient (evaluate C z) (evaluate C w) S)
      (GaussianRationalHornerDerivative.evaluate C z) (derivativeCap q J*R) S := by
  exact scheduled_derivative_error_at_step q J k z w (radiusPoint one S) (radiusPoint S one) S
    hq hS hz hw cz cw step (radius_bounded one S hS) (inverse_radius one S (le_refl _) hS)

def normCap (q J : PTm n) := sourceCoefficientCap q J*outerNumerator J

/-- The original pole-corrected Taylor norm has a stage-independent
upper bound involving only the chart and the modulus. -/
theorem scheduled_bound (q J k z : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hz : Γ ⊢[PRAAx] bounded z (innerNumerator J) (num 8)) (cz : Γ ⊢[PRAAx] canonical z) :
    Γ ⊢[PRAAx] bounded (evaluate (source q J k) z) (normCap q J) one := by
  let E := quarterTable q J k
  let a := ratio (outerNumerator J) (num 8) z
  have b := GaussianContractiveHornerTail.prefix_bound E a (sourceCoefficientCap q J) (innerNumerator J)
    (LeanProofs.IPRA.Foundations.SequenceComposition.length E) (source_coefficients_bounded q J k hq)
    (model_query J z hz) (le_refl _)
  exact bound_congr (model_value q J k z cz) (.eqRefl _) (.eqRefl _) b

def valueCap (q J : PTm n) := derivativeCap q J*outerNumerator J+derivativeCap q J

/-- The same bound applies to every original principal Taylor stage and
every displacement of length at most 1/D in the inner chart. -/
theorem scheduled_distance (q J k z w D : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hz : Γ ⊢[PRAAx] bounded z (innerNumerator J) (num 8))
    (hw : Γ ⊢[PRAAx] bounded w (innerNumerator J) (num 8))
    (cz : Γ ⊢[PRAAx] canonical z) (cw : Γ ⊢[PRAAx] canonical w)
    (hD : Γ ⊢[PRAAx] le one D) (near : Γ ⊢[PRAAx] distanceBounded w z one D) :
    Γ ⊢[PRAAx] distanceBounded (evaluate (source q J k) w) (evaluate (source q J k) z) (valueCap q J) D := by
  let E := quarterTable q J k
  let P := innerNumerator J
  let R := outerNumerator J
  let a := ratio R (num 8) z
  let b := ratio R (num 8) w
  let H := derivativeCap q J
  have za := model_query J z hz
  have wb := model_query J w hw
  have coeff := source_coefficients_bounded q J k hq
  have inv := inverse_unit (Γ := Γ) R (num 8) (Common.one_le_succ (num 7)) (eight_le_outer J)
  have step : Γ ⊢[PRAAx] distanceBounded b a one D :=
    GaussianRationalRoundedPower.multiply_distance_bound (inverse R (num 8)) w z one D hD inv near
  have tangent := GaussianRationalContractiveHorner.derivative_bounded E a P (sourceCoefficientCap q J) za coeff
  have close := divided_derivative_bound E a b P (sourceCoefficientCap q J) one D coeff za wb hD step
  have err : Γ ⊢[PRAAx] distanceBounded (dividedValue E a b) (GaussianRationalHornerDerivative.evaluate E a)
      (H*R) one := GaussianRationalDistanceOrder.distance_radius_mono_den (le_refl one) hD
      (GaussianRationalDistanceOrder.distance_congr (.eqRefl _) (.eqRefl _)
        (by dsimp only [H,derivativeCap,R,P,outerNumerator]; ipra_ring) (.eqRefl _) close)
  have slope := GaussianReconstructionRoots.norm_from_distance _ _ (H*R) one H one (le_refl one) (le_refl one) err tangent
  have cap : Γ ⊢[PRAAx] bounded (dividedValue E a b) (valueCap q J) one :=
    bound_congr (.eqRefl _) (by change _ ⊢[PRAAx] _ ≐ H*R+H; ipra_ring) (one_mul _) slope
  have diff : Γ ⊢[PRAAx] distanceBounded (evaluate E b) (evaluate E a) (valueCap q J) D :=
    bound_congr (value_increment E a b).eqSymm (one_mul _) (Common.mul_one_right _)
      (bounded_product _ _ _ _ _ _ hD (le_refl one) step cap)
  exact GaussianRationalDistanceOrder.distance_congr (model_value q J k w cw) (model_value q J k z cz)
    (.eqRefl _) (.eqRefl _) diff

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightUniformDerivative
