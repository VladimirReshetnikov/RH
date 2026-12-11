import IPRADerivations.Analysis.Euler.Integration.Decay.Increments.GaussianEulerDecayRationalComparison
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaFrozenGaussianDecay
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaSqrtPiSnapshot

/-! Pointwise comparison of rational Gaussian coefficients with the
literal named theta weight at the same observation clock. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaGaussianCoefficientComparison

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEulerDecayMesh (observation)
open GaussianEulerDecayRationalComparison (observation_comparison)
open GaussianGammaHalfSqrtBrackets (fraction_gap)
open GaussianPositiveRationalLogarithm (fraction)
open GaussianRadiusExponentialLipschitzRate (factor)
open GaussianRationalDistanceOrder (distance_congr distance_radius_scale distance_symmetric distance_triangle_same)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (distanceBounded)
open TwistThetaFrozenGaussianDecay (original_at_frozen)
open TwistThetaGaussianSchedule (piNumerator piDenominator pi_guard pi_sample_at)
open TwistThetaOriginalGaussian (weightF weightData)
open TwistThetaPiFrozenArgument (scaleRadius)
open TwistThetaSqrtPiSnapshot (rootNumerator rootDenominator square_at_pi_sample)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk _ t)

/-- A rational multiplier near the frozen π sample gives a Gaussian
coefficient near the original named weight at physical ratio A/B. -/
theorem coefficient_comparison (p h A B C D x L M : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hD : Γ ⊢[PRAAx] le one D) (hM : Γ ⊢[PRAAx] le one M)
    (near : Γ ⊢[PRAAx] distanceBounded (fraction C D) (fraction (piNumerator h) (piDenominator h)) L M) :
    Γ ⊢[PRAAx] distanceBounded (observation (C*(A*A)) (D*(B*B)) p)
      (ap2 weightF p (weightData A B x))
      ((num 8*L*(A*A)*unit h+factor (scaleRadius (A*A) x)*(A*A)*M)*unit p+num 22*M*unit h)
      (M*unit h*unit p) := by
  let X := A*A
  let Y := B*B
  let P := piNumerator h
  let Q := piDenominator h
  let U := unit p
  let H := unit h
  have hQ : Γ ⊢[PRAAx] le one Q := (pi_guard (Γ := Γ) h).andE₁
  have hY : Γ ⊢[PRAAx] le one Y := positive_product B B hB hB
  have hU := unit_positive (Γ := Γ) p
  have hH := unit_positive (Γ := Γ) h
  have hMU := positive_product _ _ hM hU
  have hHU := positive_product _ _ hH hU
  have hMHU := positive_product _ _ hM hHU
  have gaps := fraction_gap C D P Q L M hD hQ hM near
  have first : Γ ⊢[PRAAx] le (M*((C*X)*(Q*Y))) (M*((P*X)*(D*Y))+(L*X)*(D*Y)*(Q*Y)) := by
    ipra_le 𝔞 X*𝔞 Y*(sl gaps.andE₁+𝔞 L*𝔞 D*𝔞 Q*sl hY)
  have second : Γ ⊢[PRAAx] le (M*((P*X)*(D*Y))) (M*((C*X)*(Q*Y))+(L*X)*(D*Y)*(Q*Y)) := by
    ipra_le 𝔞 X*𝔞 Y*(sl gaps.andE₂+𝔞 L*𝔞 D*𝔞 Q*sl hY)
  have left := observation_comparison p (C*X) (D*Y) (P*X) (Q*Y) (L*X) M
    (positive_product _ _ hD hY) (positive_product _ _ hQ hY) hM first second
  have right := distance_symmetric _ _ _ _ hHU (original_at_frozen p h A B x hB)
  have a := distance_radius_scale hMU hH left
  have b := distance_radius_scale hHU hM right
  have a' := distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (by dsimp only [H, U]; ipra_ring : Γ ⊢[PRAAx] (M*U)*H ≐ M*(H*U)) a
  have b' := distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (mul_comm (H*U) M) b
  exact distance_congr (.eqRefl _) (.eqRefl _) (by dsimp only [X, H, U]; ipra_ring) (mul_assoc M H U).eqSymm
    (distance_triangle_same _ _ _ _ _ _ hMHU a' b')

/-- Spatial Gaussian coefficients at the frozen square parameter
compare pointwise to the actual named Gaussian. -/
theorem spatial_coefficient (p h q A B x : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    let α := rootNumerator h
    let β := rootDenominator h
    let H := unit q
    let L := num 6*H+β
    let M := β*H
    Γ ⊢[PRAAx] distanceBounded (observation ((α*A)*(α*A)) ((β*B)*(β*B)) p)
      (ap2 weightF p (weightData A B x))
      ((num 8*L*(A*A)*H+factor (scaleRadius (A*A) x)*(A*A)*M)*unit p+num 22*M*H)
      (M*H*unit p) := by
  intro α β H L M
  have hβ : Γ ⊢[PRAAx] le one β := unit_positive _
  have hH : Γ ⊢[PRAAx] le one H := unit_positive _
  have hD := (pi_guard (Γ := Γ) q).andE₁
  have read : Γ ⊢[PRAAx] ap2 GaussianGammaHalfPiName.nameF q x ≐ fraction (piNumerator q) (piDenominator q) :=
    (pi_sample_at q x).eqTrans (GaussianEulerDecayFactorBounds.fraction_is_radius_point _ _ hD).eqSymm
  have near := distance_congr (.eqRefl _) read (.eqRefl _) (.eqRefl _) (square_at_pi_sample h q x)
  have obs : Γ ⊢[PRAAx] observation ((α*α)*(A*A)) ((β*β)*(B*B)) p ≐
      observation ((α*A)*(α*A)) ((β*B)*(β*B)) p := by
    ipra_congr (observation (var 0) (var 1) (var 2) : PTm 3)
      with [by ipra_ring, by ipra_ring, .eqRefl p] using [GaussianEulerDecayMesh.subst_observation]
  exact distance_congr obs (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (coefficient_comparison p q A B (α*α) (β*β) x L M hB
      (positive_product _ _ hβ hβ) (positive_product _ _ hβ hH) near)

#print axioms coefficient_comparison
#print axioms spatial_coefficient

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaGaussianCoefficientComparison
