import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierGaussianRecurrence
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaGaussianCoefficientComparison
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaFrozenGaussianMass

/-! Read the Fourier Gaussian model at the reciprocal physical time,
with independent clocks for its decay and mass. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaReciprocalGaussianCoefficient

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEulerDecayMesh (observation observation_rescale subst_observation)
open GaussianFourierCofinalTransform (initialReference)
open GaussianFourierGaussianRecurrence (gaussian)
open GaussianFourierMomentCommonGrid (weight)
open GaussianGammaHalfSqrtBrackets (fraction_gap)
open GaussianGammaHalfWallisRate (fraction_distance)
open GaussianPositiveRationalLogarithm (fraction)
open GaussianRadiusExponentialLipschitzRate (factor)
open GaussianRationalDistanceOrder (distance_congr distance_radius_scale)
open GaussianRationalHorner (positive_product qmul)
open GaussianRationalMetric (distanceBounded)
open TwistThetaDetectorPanelSchedule (pi_sample_upper)
open TwistThetaFrozenGaussianMass (numerator denominator mass_at_frozen_scale)
open TwistThetaGaussianCoefficientComparison (coefficient_comparison)
open TwistThetaGaussianSchedule (piNumerator piDenominator pi_guard pi_sample_at)
open TwistThetaOriginalGaussian (weightF weightData)
open TwistThetaPiFrozenArgument (scaleRadius)
open TwistThetaSqrtPiSnapshot (rootNumerator rootDenominator root_range square_at_pi_sample)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk _ t)

def reciprocalNumerator (h q : PTm n) : PTm n :=
  (piNumerator q*piNumerator q)*(rootDenominator h*rootDenominator h)

def reciprocalDenominator (h q : PTm n) : PTm n :=
  (piDenominator q*piDenominator q)*(rootNumerator h*rootNumerator h)

theorem reciprocal_denominator_positive (h q : PTm n) :
    Γ ⊢[PRAAx] le one (reciprocalDenominator h q) := by
  have hB : Γ ⊢[PRAAx] le one (rootDenominator h) := unit_positive _
  have hA := le_trans hB (root_range (Γ := Γ) h).andE₁
  have hQ := (pi_guard (Γ := Γ) q).andE₁
  exact positive_product _ _ (positive_product _ _ hQ hQ) (positive_product _ _ hA hA)

/-- The Fourier model uses π_q² divided by the frozen root square.
It lies within four times the error of that square at π_q. -/
theorem reciprocal_multiplier (h q x : PTm n) :
    let β := rootDenominator h
    let H := unit q
    Γ ⊢[PRAAx] distanceBounded (fraction (reciprocalNumerator h q) (reciprocalDenominator h q))
      (fraction (piNumerator q) (piDenominator q)) (num 4*(num 6*H+β)) (β*H) := by
  intro β H
  let α := rootNumerator h
  let P := piNumerator q
  let Q := piDenominator q
  let B := β*β
  let A := α*α
  let C := reciprocalNumerator h q
  let D := reciprocalDenominator h q
  let M := β*H
  let L := num 6*H+β
  have hβ : Γ ⊢[PRAAx] le one β := unit_positive _
  have hH : Γ ⊢[PRAAx] le one H := unit_positive _
  have hα := le_trans hβ (root_range (Γ := Γ) h).andE₁
  have hM := positive_product _ _ hβ hH
  have hQ : Γ ⊢[PRAAx] le one Q := (pi_guard (Γ := Γ) q).andE₁
  have pCap : Γ ⊢[PRAAx] le P (num 4*Q) := pi_sample_upper q
  have rootCap : Γ ⊢[PRAAx] le B A := sq_le_sq (root_range (Γ := Γ) h).andE₁
  have read : Γ ⊢[PRAAx] ap2 GaussianGammaHalfPiName.nameF q x ≐ fraction P Q :=
    (pi_sample_at q x).eqTrans (GaussianEulerDecayFactorBounds.fraction_is_radius_point _ _ hQ).eqSymm
  have near : Γ ⊢[PRAAx] distanceBounded (fraction A B) (fraction P Q) L M :=
    distance_congr (.eqRefl _) read (.eqRefl _) (.eqRefl _) (square_at_pi_sample h q x)
  have gaps := fraction_gap A B P Q L M (positive_product _ _ hβ hβ) hQ hM near
  have first : Γ ⊢[PRAAx] le (M*(C*Q)) (M*(P*D)+num 4*L*D*Q) := by
    change Γ ⊢[PRAAx] le (M*(((P*P)*B)*Q)) (M*(P*((Q*Q)*A))+num 4*L*((Q*Q)*A)*Q)
    ipra_le 𝔞 P*𝔞 Q*sl gaps.andE₂+𝔞 L*(𝔞 Q)^2*(𝔞 B*sl pCap+4*𝔞 Q*sl rootCap)
  have second : Γ ⊢[PRAAx] le (M*(P*D)) (M*(C*Q)+num 4*L*Q*D) := by
    change Γ ⊢[PRAAx] le (M*(P*((Q*Q)*A))) (M*(((P*P)*B)*Q)+num 4*L*Q*((Q*Q)*A))
    ipra_le 𝔞 P*𝔞 Q*sl gaps.andE₁+𝔞 L*(𝔞 Q)^2*(𝔞 B*sl pCap+4*𝔞 Q*sl rootCap)
  exact fraction_distance C D P Q (num 4*L) M (reciprocal_denominator_positive h q) hQ hM first second

def coefficientError (p h q A x : PTm n) : PTm n :=
  let β := rootDenominator h
  let H := unit q
  let M := β*H
  ((num 8*(num 4*(num 6*H+β))*(A*A)*H+factor (scaleRadius (A*A) x)*(A*A)*M)*unit p+num 22*M*H)

def coefficientUnits (p h q : PTm n) : PTm n := rootDenominator h*unit q*unit q*unit p

/-- Each reciprocal Fourier coefficient uses the original named
Gaussian weight at the reciprocal physical time (V/U)². -/
theorem reciprocal_coefficient (p h q U V i x : PTm n) (hU : Γ ⊢[PRAAx] le one U) :
    let a := numerator h U
    let b := denominator h V
    Γ ⊢[PRAAx] distanceBounded
      (weight p ((two*piNumerator q)*i) (piDenominator q) (b*b) (num 4*(a*a)))
      (ap2 weightF p (weightData (V*i) U x))
      (coefficientError p h q (V*i) x) (coefficientUnits p h q) := by
  intro a b
  let A := V*i
  let P := piNumerator q
  let Q := piDenominator q
  let C := reciprocalNumerator h q*(A*A)
  let D := reciprocalDenominator h q*(U*U)
  have hβ : Γ ⊢[PRAAx] le one (rootDenominator h) := unit_positive _
  have hH := unit_positive (Γ := Γ) q
  have hD₀ := reciprocal_denominator_positive (Γ := Γ) h q
  have hD := positive_product (Γ := Γ) _ _ hD₀ (positive_product _ _ hU hU)
  have read : Γ ⊢[PRAAx] weight p ((two*P)*i) Q (b*b) (num 4*(a*a)) ≐ observation (C*num 4) (D*num 4) p := by
    change Γ ⊢[PRAAx] observation ((b*b)*(((two*P)*i)*((two*P)*i))) ((num 4*(a*a))*(Q*Q)) p ≐
      observation (C*num 4) (D*num 4) p
    ipra_congr (observation (var 0) (var 1) (var 2) : PTm 3)
      with [by dsimp only [a, b, A, C, P, reciprocalNumerator, denominator]; ipra_ring,
        by dsimp only [a, D, Q, reciprocalDenominator, numerator]; ipra_ring,
        .eqRefl p] using [subst_observation]
  have exactRead := read.eqTrans (observation_rescale C D (num 4) p hD (by ipra_le 3))
  exact distance_congr exactRead.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (coefficient_comparison p q A U (reciprocalNumerator h q) (reciprocalDenominator h q) x _ _
      hU hD₀ (positive_product _ _ hβ hH) (reciprocal_multiplier h q x))

/-- Match the unmodified Fourier Gaussian, including its integral
reference, to the original named reciprocal coefficient and exact scale. -/
theorem normalized_reciprocal_coefficient (p r h q U V i x L : PTm n)
    (hU : Γ ⊢[PRAAx] le one U) (hV : Γ ⊢[PRAAx] le one V)
    (range : Γ ⊢[PRAAx] le V (L*U)) :
    let a := numerator h U
    let b := denominator h V
    let C := coefficientError p h q (V*i) x
    let D := coefficientUnits p h q
    let E := L*(unit r+unit h)+num 6*unit h
    let F := unit r*unit h
    Γ ⊢[PRAAx] distanceBounded
      (gaussian p ((two*piNumerator q)*i) (piDenominator q) (a*a) (b*b) (initialReference r (a*a) (b*b)))
      (qmul (fraction V U) (ap2 weightF p (weightData (V*i) U x)))
      (two*E*D+L*C*F) (F*D) := by
  intro a b C D E F
  let Q := piDenominator q
  let k := (two*piNumerator q)*i
  let J := num 4*(a*a)
  have hβ : Γ ⊢[PRAAx] le one (rootDenominator h) := unit_positive _
  have hα := le_trans hβ (root_range (Γ := Γ) h).andE₁
  have ha : Γ ⊢[PRAAx] le one a := positive_product _ _ hα hU
  have hQ : Γ ⊢[PRAAx] le one Q := (pi_guard (Γ := Γ) q).andE₁
  have hJ : Γ ⊢[PRAAx] le one J := positive_product _ _ (by ipra_le 3) (positive_product _ _ ha ha)
  have hF : Γ ⊢[PRAAx] le one F := positive_product _ _ (unit_positive r) (unit_positive h)
  have hq := unit_positive (Γ := Γ) q
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _
    (positive_product _ _ (positive_product _ _ hβ hq) hq) (unit_positive p)
  have mass := mass_at_frozen_scale r h U V x L hU hV range
  have coefficient := reciprocal_coefficient p h q U V i x hU
  have bound : Γ ⊢[PRAAx] GaussianRationalMetric.bounded (weight p k Q (b*b) J) two one :=
    GaussianEulerDecayGlobalIncrement.observation_bound p _ _ (positive_product _ _ hJ (positive_product _ _ hQ hQ))
  have scale := GaussianEulerExponentCompactBounds.fraction_bound V U L hU range
  have left := distance_radius_scale hF hD mass
  have right := distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (mul_comm D F)
    (distance_radius_scale hD hF coefficient)
  have joined := GaussianNameArithmetic.product_distance _ _ _ _ (E*D) (C*F) (F*D) two L
    (positive_product _ _ hF hD) left right bound scale
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _) joined

#print axioms reciprocal_multiplier
#print axioms reciprocal_coefficient
#print axioms normalized_reciprocal_coefficient

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaReciprocalGaussianCoefficient
