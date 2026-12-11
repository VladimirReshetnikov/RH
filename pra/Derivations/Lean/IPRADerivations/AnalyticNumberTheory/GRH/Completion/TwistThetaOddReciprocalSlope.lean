import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaReciprocalGaussianCoefficient
import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierDriftFactorization
import IPRADerivations.Analysis.Integration.CompactGrids.Splits.GaussianCompactRiemannSplit
import IPRADerivations.Analysis.Stirling.Expansions.OddSeries.GaussianStirlingOddCoefficients

/-! The imaginary multiplier of the first-moment Fourier model
has its original sign and reciprocal physical slope. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOddReciprocalSlope

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianCompactRiemannName (fraction_congr)
open GaussianCompactRiemannSplit (fraction_cancel)
open GaussianEulerDecayFactorBounds (fraction_is_radius_point)
open GaussianEulerExponentCompactBounds (fraction_bound)
open GaussianFourierDriftFactorization (point_scale)
open GaussianFourierPhasePoint (point subst_point point_bound)
open GaussianGammaHalfSqrtBrackets (fraction_gap)
open GaussianGammaHalfWallisRate (fraction_distance)
open GaussianPositiveRationalLogarithm (fraction)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalExponentialTangent (fraction_one)
open GaussianRationalHorner (qmul positive_product ofGaussian_canonical)
open GaussianRationalMetric (distanceBounded bounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (bound_congr bounded_product_one)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open GaussianStirlingOddCoefficients (fraction_product)
open TwistThetaDetectorPanelSchedule (pi_sample_upper)
open TwistThetaFrozenGaussianMass (numerator denominator)
open TwistThetaGaussianSchedule (piNumerator piDenominator pi_guard pi_sample_at)
open TwistThetaSqrtPiSnapshot (rootNumerator rootDenominator root_range square_at_pi_sample)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk _ t)

def ratioNumerator (h q : PTm n) : PTm n := piNumerator q*(rootDenominator h*rootDenominator h)
def ratioDenominator (h q : PTm n) : PTm n := piDenominator q*(rootNumerator h*rootNumerator h)

def ratio (h q : PTm n) : PTm n := fraction (ratioNumerator h q) (ratioDenominator h q)

def units (h q : PTm n) : PTm n := rootDenominator h*unit q

def error (h q j L : PTm n) : PTm n := ((L*L)*j)*(num 6*unit q+rootDenominator h)

private theorem ratio_denominator_positive (h q : PTm n) :
    Γ ⊢[PRAAx] le one (ratioDenominator h q) := by
  have hβ : Γ ⊢[PRAAx] le one (rootDenominator h) := unit_positive _
  have hα := le_trans hβ (root_range (Γ := Γ) h).andE₁
  exact positive_product _ _ (pi_guard q).andE₁ (positive_product _ _ hα hα)

theorem units_positive (h q : PTm n) : Γ ⊢[PRAAx] le one (units h q) :=
  positive_product _ _ (unit_positive _) (unit_positive _)

theorem ratio_near_one (h q x : PTm n) :
    Γ ⊢[PRAAx] distanceBounded (ratio h q) (fraction one one)
      (num 6*unit q+rootDenominator h) (units h q) := by
  let α := rootNumerator h
  let β := rootDenominator h
  let P := piNumerator q
  let Q := piDenominator q
  let A := α*α
  let B := β*β
  let C := ratioNumerator h q
  let D := ratioDenominator h q
  let E := num 6*unit q+β
  let M := units h q
  have hβ : Γ ⊢[PRAAx] le one β := unit_positive _
  have hQ : Γ ⊢[PRAAx] le one Q := (pi_guard (Γ := Γ) q).andE₁
  have cap : Γ ⊢[PRAAx] le B A := sq_le_sq (root_range (Γ := Γ) h).andE₁
  have read : Γ ⊢[PRAAx] ap2 GaussianGammaHalfPiName.nameF q x ≐ fraction P Q :=
    (pi_sample_at q x).eqTrans (fraction_is_radius_point P Q hQ).eqSymm
  have near : Γ ⊢[PRAAx] distanceBounded (fraction A B) (fraction P Q) E M :=
    distance_congr (.eqRefl _) read (.eqRefl _) (.eqRefl _) (square_at_pi_sample h q x)
  have gaps := fraction_gap A B P Q E M (positive_product _ _ hβ hβ) hQ (units_positive h q) near
  have first : Γ ⊢[PRAAx] le (M*(C*one)) (M*(one*D)+E*D*one) := by
    change Γ ⊢[PRAAx] le (M*((P*B)*one)) (M*(one*(Q*A))+E*(Q*A)*one)
    ipra_le sl gaps.andE₂+𝔞 E*𝔞 Q*sl cap
  have second : Γ ⊢[PRAAx] le (M*(one*D)) (M*(C*one)+E*one*D) := by
    change Γ ⊢[PRAAx] le (M*(one*(Q*A))) (M*((P*B)*one)+E*one*(Q*A))
    ipra_le sl gaps.andE₁+𝔞 E*𝔞 Q*sl cap
  exact fraction_distance C D one one E M (ratio_denominator_positive h q) (le_refl one) (units_positive h q) first second

private theorem ratio_bound (h q : PTm n) : Γ ⊢[PRAAx] bounded (ratio h q) (num 4) one := by
  let P := piNumerator q
  let Q := piDenominator q
  let A := rootNumerator h*rootNumerator h
  let B := rootDenominator h*rootDenominator h
  have cap := Common.mul_le_mul (pi_sample_upper (Γ := Γ) q) (sq_le_sq (root_range (Γ := Γ) h).andE₁)
  have room : Γ ⊢[PRAAx] le (ratioNumerator h q) (num 4*ratioDenominator h q) :=
    le_congr (.eqRefl _) (by unfold ratioDenominator; ipra_ring) cap
  exact fraction_bound _ _ _ (ratio_denominator_positive h q) room

private theorem physical_power_bound (U V j L : PTm n) (hU : Γ ⊢[PRAAx] le one U)
    (range : Γ ⊢[PRAAx] le V (L*U)) :
    Γ ⊢[PRAAx] bounded (fraction ((V*V)*j) (U*U)) ((L*L)*j) one := by
  have cap := mul_le_mul_right j (sq_le_sq range)
  exact fraction_bound _ _ _ (positive_product _ _ hU hU) (le_congr (.eqRefl _) (by ipra_ring) cap)

private theorem slope_readback (negative : Bool) (h q U V j : PTm n)
    (hU : Γ ⊢[PRAAx] le one U) :
    let a := numerator h U
    let b := denominator h V
    Γ ⊢[PRAAx] qmul (fraction (b*b) (two*(a*a))) (point negative ((two*piNumerator q)*j) (piDenominator q)) ≐
      qmul (point negative one one) (qmul (fraction ((V*V)*j) (U*U)) (ratio h q)) := by
  intro a b
  let P := piNumerator q
  let Q := piDenominator q
  let s : PTm n := point negative one one
  let f := fraction (b*b) (two*(a*a))
  let g := fraction ((two*P)*j) Q
  let X := ((V*V)*j)*ratioNumerator h q
  let Y := (U*U)*ratioDenominator h q
  have hα := le_trans (unit_positive (Γ := Γ) (GaussianGammaHalfSqrtPi.rootClock h)) (root_range h).andE₁
  have ha : Γ ⊢[PRAAx] le one a := positive_product _ _ hα hU
  have h2c := positive_product (Γ := Γ) two (a*a) Common.one_le_two (positive_product _ _ ha ha)
  have hU₂ := positive_product (Γ := Γ) U U hU hU
  have hQ : Γ ⊢[PRAAx] le one Q := (pi_guard (Γ := Γ) q).andE₁
  have hR := ratio_denominator_positive (Γ := Γ) h q
  have hY := positive_product (Γ := Γ) _ _ hU₂ hR
  have pointRead : Γ ⊢[PRAAx] qmul s g ≐ point negative ((two*P)*j) Q := by
    apply (point_scale negative one one ((two*P)*j) Q (le_refl one) hQ).eqTrans
    ipra_congr (point negative (var 0) (var 1) : PTm 2) with [one_mul _, one_mul _] using [subst_point]
  have read : Γ ⊢[PRAAx] qmul f g ≐ fraction X Y := by
    apply (fraction_product (b*b) (two*(a*a)) ((two*P)*j) Q h2c hQ).eqTrans
    exact (fraction_congr _ (two*X) _ (two*Y)
      (by unfold b denominator P X ratioNumerator; ipra_ring)
      (by unfold a numerator Q Y ratioDenominator; ipra_ring)).eqTrans (fraction_cancel two X Y Common.one_le_two hY)
  exact (qmul_congr (.eqRefl f) pointRead.eqSymm).eqTrans
    ((qmul_associative f s g).eqSymm.eqTrans
      ((qmul_congr (qmul_commutative f s) (.eqRefl g)).eqTrans
        ((qmul_associative s f g).eqTrans (qmul_congr (.eqRefl s)
          (read.eqTrans (fraction_product ((V*V)*j) (U*U) (ratioNumerator h q) (ratioDenominator h q) hU₂ hR).eqSymm)))))

/-- This slope estimate keeps the original imaginary sign at every
mode, including zero. -/
theorem slope_comparison (negative : Bool) (h q U V j x L : PTm n)
    (hU : Γ ⊢[PRAAx] le one U) (range : Γ ⊢[PRAAx] le V (L*U)) :
    let a := numerator h U
    let b := denominator h V
    Γ ⊢[PRAAx] distanceBounded
      (qmul (fraction (b*b) (two*(a*a))) (point negative ((two*piNumerator q)*j) (piDenominator q)))
      (qmul (point negative one one) (fraction ((V*V)*j) (U*U))) (error h q j L) (units h q) := by
  intro a b
  let s : PTm n := point negative one one
  let X := fraction ((V*V)*j) (U*U)
  have hD := units_positive (Γ := Γ) h q
  have hs := point_bound (Γ := Γ) negative one one one one (le_refl one) (le_refl one) (le_refl _)
  have hx := physical_power_bound U V j L hU range
  have raw := distance_mul_left_one hD hs (distance_mul_left_one hD hx (ratio_near_one h q x))
  have oneRead := (qmul_congr (Γ := Γ) (.eqRefl X) (fraction_one one (le_refl one))).eqTrans
    (qmul_one_right X (ofGaussian_canonical _ _ (positive_product _ _ hU hU)))
  exact distance_congr (slope_readback negative h q U V j hU).eqSymm (qmul_congr (.eqRefl s) oneRead)
    (one_mul _) (.eqRefl _) raw

theorem slope_bound (negative : Bool) (h q U V j L : PTm n)
    (hU : Γ ⊢[PRAAx] le one U) (range : Γ ⊢[PRAAx] le V (L*U)) :
    let a := numerator h U
    let b := denominator h V
    Γ ⊢[PRAAx] bounded
      (qmul (fraction (b*b) (two*(a*a))) (point negative ((two*piNumerator q)*j) (piDenominator q)))
      (num 4*((L*L)*j)) one := by
  intro a b
  have hs := point_bound (Γ := Γ) negative one one one one (le_refl one) (le_refl one) (le_refl _)
  have hx := physical_power_bound U V j L hU range
  exact bound_congr (slope_readback negative h q U V j hU).eqSymm (by ipra_ring) (.eqRefl _)
    (bounded_product_one hs (bounded_product_one hx (ratio_bound h q)))

#print axioms slope_comparison
#print axioms slope_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOddReciprocalSlope
