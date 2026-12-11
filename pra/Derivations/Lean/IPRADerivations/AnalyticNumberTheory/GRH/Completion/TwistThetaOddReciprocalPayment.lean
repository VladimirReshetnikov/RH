import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaGaussianNormalizationPayment
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaNamedGaussianBilateral
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOddReciprocalSlope

/-! Pay the odd reciprocal Gaussian and imaginary slope observations
uniformly over the literal head. The charge is independent of both π
clocks, the spatial grid and the retained Fejér modes. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOddReciprocalPayment

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianFourierCofinalTransform (initialReference)
open GaussianFourierGaussianRecurrence (gaussian)
open GaussianFourierPhasePoint (point)
open GaussianPositiveRationalLogarithm (fraction)
open GaussianRationalDistanceOrder (distance_radius_mono distance_radius_mono_same)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (distanceBounded)
open TwistThetaFrozenGaussianMass (numerator denominator)
open TwistThetaGaussianNormalizationPayment (reciprocalCost reciprocal_paid)
open TwistThetaGaussianSchedule (piNumerator piDenominator)
open TwistThetaGaussianUniformCoefficientBudget (reciprocal_error_monotone reciprocal_units_positive)
open TwistThetaNamedGaussianBilateral (subst_argumentCost)
open TwistThetaOddReciprocalSlope (slope_comparison units_positive)
open TwistThetaOriginalGaussian (weightF weightData)
open TwistThetaReciprocalGaussianCoefficient (normalized_reciprocal_coefficient)
open TwistThetaSqrtPiSnapshot (rootDenominator)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk _ t)

def scale (t N L : PTm n) : PTm n :=
  succ (num 4*N*unit t*(num 5*(num 4*((L*L)*N))+num 7*((L*L)*N)*(L*two)))

def charge (t N V x L : PTm n) : PTm n :=
  let W := scale t N L
  W*reciprocalCost (V*N) x L+W

ipra_subst scale [unit]
ipra_subst charge [reciprocalCost, subst_argumentCost, subst_scale]

theorem gaussian_paid (t p r h q U V j N x L : PTm n)
    (hU : Γ ⊢[PRAAx] le one U) (hV : Γ ⊢[PRAAx] le one V)
    (range : Γ ⊢[PRAAx] le V (L*U)) (small : Γ ⊢[PRAAx] le j N)
    (root : Γ ⊢[PRAAx] le (charge t N V x L) (rootDenominator h))
    (snapshot : Γ ⊢[PRAAx] le (charge t N V x L) (unit h))
    (reference : Γ ⊢[PRAAx] le (charge t N V x L) (unit r))
    (pi : Γ ⊢[PRAAx] le (charge t N V x L) (unit q))
    (value : Γ ⊢[PRAAx] le (charge t N V x L) (unit p)) :
    let a := numerator h U
    let b := denominator h V
    Γ ⊢[PRAAx] distanceBounded
      (gaussian p ((two*piNumerator q)*j) (piDenominator q) (a*a) (b*b) (initialReference r (a*a) (b*b)))
      (qmul (fraction V U) (ap2 weightF p (weightData (V*j) U x))) (num 5) (scale t N L) := by
  intro a b
  have sufficient : Γ ⊢[PRAAx] le (scale t N L*reciprocalCost (V*N) x L) (charge t N V x L) := le_add_right _ _
  have pay := reciprocal_paid p r h q (V*N) x L (scale t N L) (le_trans sufficient root)
    (le_trans sufficient snapshot) (le_trans sufficient reference) (le_trans sufficient pi) (le_trans sufficient value)
  have hD := reciprocal_units_positive (Γ := Γ) p r h q
  have close := normalized_reciprocal_coefficient p r h q U V j x L hU hV range
  have uniform := distance_radius_mono_same hD
    (reciprocal_error_monotone p r h q (V*j) (V*N) x L (mul_le_mul_left V small)) close
  exact distance_radius_mono _ _ _ _ _ _ hD (Common.one_le_succ _) pay uniform

theorem slope_paid (t h q U V j N x L : PTm n)
    (hU : Γ ⊢[PRAAx] le one U) (range : Γ ⊢[PRAAx] le V (L*U)) (small : Γ ⊢[PRAAx] le j N)
    (root : Γ ⊢[PRAAx] le (charge t N V x L) (rootDenominator h))
    (pi : Γ ⊢[PRAAx] le (charge t N V x L) (unit q)) :
    let a := numerator h U
    let b := denominator h V
    Γ ⊢[PRAAx] distanceBounded
      (qmul (fraction (b*b) (two*(a*a))) (point false ((two*piNumerator q)*j) (piDenominator q)))
      (qmul (point false one one) (fraction ((V*V)*j) (U*U))) (num 7*((L*L)*N)) (scale t N L) := by
  intro a b
  let W := scale t N L
  let A := rootDenominator h
  let P := unit q
  have sufficient : Γ ⊢[PRAAx] le W (charge t N V x L) := le_add_left _ _
  have left : Γ ⊢[PRAAx] le W A := le_trans sufficient root
  have right : Γ ⊢[PRAAx] le W P := le_trans sufficient pi
  refine distance_radius_mono _ _ _ _ _ _ (units_positive h q) (Common.one_le_succ _) ?_
    (slope_comparison false h q U V j x L hU range)
  change Γ ⊢[PRAAx] le (((L*L)*j)*(num 6*P+A)*W) (num 7*((L*L)*N)*(A*P))
  ipra_le (𝔞 L)^2*(7*𝔞 A*𝔞 P*sl small+𝔞 j*(6*𝔞 P*sl left+𝔞 A*sl right))

theorem coefficient_paid (t N L j : PTm n) (small : Γ ⊢[PRAAx] le j N) :
    Γ ⊢[PRAAx] le
      (num 4*(num 5*(num 4*((L*L)*j))+num 7*((L*L)*N)*(L*two))*(N*unit t)) (one*scale t N L) := by
  unfold scale
  ipra_le 1+80*(𝔞 L)^2*𝔞 N*𝔞 (unit t)*sl small

#print axioms gaussian_paid
#print axioms slope_paid
#print axioms coefficient_paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOddReciprocalPayment
