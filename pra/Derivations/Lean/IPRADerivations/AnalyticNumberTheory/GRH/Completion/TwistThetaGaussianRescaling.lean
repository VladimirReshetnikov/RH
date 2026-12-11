import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaGaussianParityVariation
import IPRADerivations.Analysis.Trigonometry.Pi.GaussianPiRationalScaleRepresentation

/-! The literal Gaussian evaluator can use independent rational
representations and clocks for the same time. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaGaussianRescaling

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono bounded_radius_mono_one)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianEulerIncompleteFactorialDenominator (radius_rescale)
open GaussianExponentialRadiusIndependence (independent_radii_proper)
open GaussianNameEquivalence (crossEquivalent cross_at cross_data_congr cross_trans cross_symm)
open GaussianNameRingLaws (product_right_error)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalPowerDifference (bounded_power_integer)
open GaussianRationalReciprocal (power powerF)
open GaussianRationalSyntheticDivision (qmul_congr)
open TwistThetaGaussianParityVariation (sample)
open TwistThetaGaussianShiftIdentity (argumentF argument radius signedExpF signedExpData signed_input weight_signed)
open TwistThetaGaussianVariation (unit_sample)
open TwistThetaOriginalGaussian (weightF weightData)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem argument_rescale (A B k x : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hk : Γ ⊢[PRAAx] le one k) :
    Γ ⊢[PRAAx] crossEquivalent argumentF argumentF
      (argument true ((A*k)*(A*k)) ((B*k)*(B*k)) x) (argument true (A*A) (B*B) x) := by
  let P := A*A
  let Q := B*B
  let m := k*k
  let U := (A*k)*(A*k)
  let V := (B*k)*(B*k)
  have hQ : Γ ⊢[PRAAx] le one Q := by ipra_pos with [hB] using [Q]
  have hM : Γ ⊢[PRAAx] le one m := by ipra_pos with [hk] using [m]
  have hV : Γ ⊢[PRAAx] le one V := by ipra_pos with [hB, hk] using [V]
  have room : Γ ⊢[PRAAx] le P (P*Q) :=
    le_congr (Common.mul_one_right P) (.eqRefl _) (mul_le_mul_left P hQ)
  have oldRoom : Γ ⊢[PRAAx] le U (P*V) :=
    le_congr (by dsimp only [U, m, P]; ipra_ring) (by dsimp only [V, m, P, Q]; ipra_ring)
      (mul_le_mul_left m room)
  have newRoom : Γ ⊢[PRAAx] le U (U*V) :=
    le_congr (Common.mul_one_right U) (.eqRefl _) (mul_le_mul_left U hV)
  have oldRadius := GaussianPiRationalScale.ordinary true U V P x hV oldRoom
  have newRadius := GaussianPiRationalScale.ordinary true U V U x hV newRoom
  have read : Γ ⊢[PRAAx] GaussianPiRationalScale.data true (m*P) (m*Q) P x ≐
      GaussianPiRationalScale.data true U V P x := by
    ipra_congr (GaussianPiRationalScale.data true (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [(by dsimp only [m, P, U]; ipra_ring), (by dsimp only [m, Q, V]; ipra_ring), .eqRefl P, .eqRefl x]
  have scaled := GaussianPiRationalScaleRepresentation.rescale true P Q m P x hQ hM room
  have exactScale := cross_data_congr _ _ _ _ _ _ read (.eqRefl _) scaled
  ipra_name_chain with [oldRadius, newRadius, exactScale] using [argument]

/-- The original reciprocal Gaussian names agree at a common positive
rescaling of the time numerator and denominator. -/
theorem weight_rescale (A B k x : PTm n) (hB : Γ ⊢[PRAAx] le one B) (hk : Γ ⊢[PRAAx] le one k) :
    Γ ⊢[PRAAx] crossEquivalent weightF weightF (weightData (A*k) (B*k) x) (weightData A B x) := by
  let U := (A*k)*(A*k)
  let V := (B*k)*(B*k)
  let P := A*A
  let Q := B*B
  have hV : Γ ⊢[PRAAx] le one V := by ipra_pos with [hB, hk] using [V]
  have hQ : Γ ⊢[PRAAx] le one Q := by ipra_pos with [hB] using [Q]
  have hBK : Γ ⊢[PRAAx] le one (B*k) := by ipra_pos with [hB, hk]
  have exp := independent_radii_proper argumentF argumentF (radius U x) (radius P x)
    (argument true U V x) (argument true P Q x)
    (signed_input true U V x hV) (signed_input true P Q x hQ) (argument_rescale A B k x hB hk)
  have lhs := weight_signed (A*k) (B*k) x hBK
  have rhs := weight_signed A B x hB
  exact cross_trans _ _ _ _ _ _ lhs (cross_trans _ _ _ _ _ _ exp (cross_symm _ _ _ _ rhs))

/-- Changing the representation leaves only the two dyadic observation
errors for the actual parity-weighted coefficient. -/
theorem original_weight_rescale (A B k j x M p q : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hk : Γ ⊢[PRAAx] le one k) (hM : Γ ⊢[PRAAx] le one M)
    (hj : Γ ⊢[PRAAx] le j one) (cap : Γ ⊢[PRAAx] le A (M*B)) :
    Γ ⊢[PRAAx] distanceBounded (sample (A*k) (B*k) j x p) (sample A B j x q)
      (M*(unit p+unit q)) (unit p*unit q) := by
  let a := power (radiusPoint A B) j
  let u := ap2 weightF p (weightData (A*k) (B*k) x)
  let v := ap2 weightF q (weightData A B x)
  have hBK : Γ ⊢[PRAAx] le one (B*k) := by ipra_pos with [hB, hk]
  have hD : Γ ⊢[PRAAx] le one (unit p*unit q) := by ipra_pos with [unit_positive p, unit_positive q]
  have base := bounded_radius_mono _ _ _ _ _ hB (le_refl one)
    (le_congr (Common.mul_one_right A).eqSymm (.eqRefl _) cap) (radius_bounded A B hB)
  have exponent := le_congr (.eqRefl _) (pw_one M) (pw_le_pw_exp hM hj)
  have modulus := bounded_radius_mono_one exponent (bounded_power_integer (radiusPoint A B) M j base)
  have same := cross_at _ _ _ _ p q (weight_rescale A B k x hB hk)
  have near := product_right_error a u v _ _ one M hD same (unit_sample (A*k) (B*k) x p hBK).andE₂ modulus
  have mono := congrAp2 powerF (.eqRefl j) (radius_rescale A B k hB hk)
  exact distance_congr (qmul_congr mono (.eqRefl u)).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) near

#print axioms weight_rescale
#print axioms original_weight_rescale

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaGaussianRescaling
