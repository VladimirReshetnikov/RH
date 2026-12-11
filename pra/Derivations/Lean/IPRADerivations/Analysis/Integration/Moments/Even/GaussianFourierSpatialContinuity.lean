import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierAlignedSpatialGrid
import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierPhaseContinuity
import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierPeriodization

/-! Combined spatial variation of the original discrete Gaussian
Fourier integrand, at a common rational denominator. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianFourierSpatialContinuity

open_ipra
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianCyclicExponentialSamples (sampleBound)
open GaussianEulerDecayGlobalIncrement (observation_bound)
open GaussianFourierMomentCommonGrid (weight)
open GaussianFourierPeriodization (gaussian_increment)
open GaussianFourierPhaseContinuity (phase_increment)
open GaussianFourierPhaseIncrement (phase)
open GaussianFourierPhaseNorm (phase_bound_three)
open GaussianFourierProductCell (observation)
open GaussianNameArithmetic (product_distance)
open GaussianNameRingLaws (three)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (distanceBounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk _ t)

def variationNumerator (p R c T W h P : PTm n) : PTm n :=
  let S := sampleBound R
  (num 48*c*T+two*(S+three)*W)*h*unit p+(num 60+num 12*S)*P
ipra_subst variationNumerator [sampleBound, three]

/-- A step of size `h/P` in a bounded spatial region changes the
literal Fourier integrand by a term linear in the step and a term
decaying with the original evaluation clock. -/
theorem observation_increment (negative : Bool) (p R k b a h P c d T W : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hb : Γ ⊢[PRAAx] le one b) (hP : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] le one d)
    (spatialCap : Γ ⊢[PRAAx] le (a+h) (T*P)) (phaseCap : Γ ⊢[PRAAx] le (k*(a+h)) (R*(b*P)))
    (phaseStep : Γ ⊢[PRAAx] le (k*h) (b*P)) (ratio : Γ ⊢[PRAAx] le k (W*b)) :
    Γ ⊢[PRAAx] distanceBounded (observation negative p R k b (a+h) P c d) (observation negative p R k b a P c d)
      (variationNumerator p R c T W h P) (P*unit p) := by
  let U := unit p
  let D := P*U
  let S := sampleBound R
  have hU := unit_positive (Γ := Γ) p
  have hD := positive_product (Γ := Γ) P U hP hU
  have hbP := positive_product (Γ := Γ) b P hb hP
  have hdP := positive_product (Γ := Γ) d P hd hP
  have grow : Γ ⊢[PRAAx] le (num 16*c*T*h*U) ((num 16*c*T*h*U)*d) :=
    le_congr (Common.mul_one_right _ ) (.eqRefl _) (mul_le_mul_left _ hd)
  have gaussianPay : Γ ⊢[PRAAx] le ((num 16*c*T*h*U+num 14*d*P)*D) ((num 16*c*T*h*U+num 14*P)*(d*P*U)) := by
    unfold D
    ipra_le 𝔞 P*𝔞 U*sl grow
  have g := distance_radius_mono _ _ _ _ _ _ (positive_product _ _ hdP hU) hD gaussianPay
    (gaussian_increment p a h P c d T hP hd spatialCap)
  have phaseRange : Γ ⊢[PRAAx] le (k*a+k*h) (R*(b*P)) := le_congr (by ipra_ring) (.eqRefl _) phaseCap
  have move : Γ ⊢[PRAAx] phase negative p R (k*a+k*h) (b*P) ≐ phase negative p R (k*(a+h)) (b*P) := by
    ipra_congr (phase negative (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl p, .eqRefl R, by ipra_ring, .eqRefl _] using [phase]
  have phasePay : Γ ⊢[PRAAx] le
      (((S+three)*(k*h)*U+(num 6*S+num 9)*(b*P))*D)
      (((S+three)*W*h*U+(num 6*S+num 9)*P)*(b*P*U)) := by
    unfold D
    ipra_le (𝔞 S+𝔞 three)*𝔞 h*𝔞 U*𝔞 P*𝔞 U*sl ratio
  have f := distance_radius_mono _ _ _ _ _ _ (positive_product _ _ hbP hU) hD phasePay
    (distance_congr move (.eqRefl _) (.eqRefl _) (.eqRefl _)
      (phase_increment negative p R (k*a) (k*h) (b*P) hR hbP phaseRange phaseStep))
  have pos := positive_product (Γ := Γ) d (P*P) hd (positive_product _ _ hP hP)
  have fBound := phase_bound_three negative p R (k*(a+h)) (b*P) hR hbP phaseCap
  have gBound := observation_bound p (c*(a*a)) (d*(P*P)) pos
  have raw := product_distance (weight p (a+h) P c d) (weight p a P c d)
    (phase negative p R (k*(a+h)) (b*P)) (phase negative p R (k*a) (b*P))
    _ _ D (num 3) two hD g f fBound gBound
  exact distance_congr (.eqRefl _) (.eqRefl _)
    (by unfold variationNumerator S U three; ipra_ring) (.eqRefl _) raw

#print axioms observation_increment

end LeanProofs.IPRA.Analysis.GaussianFourierSpatialContinuity
