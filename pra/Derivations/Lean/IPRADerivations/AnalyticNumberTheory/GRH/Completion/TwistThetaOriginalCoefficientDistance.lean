import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryAmplitudes
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOriginalCoefficients
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalRoundedPower

/-! Passing a discrepancy in the input amplitude through the original
Gaussian coefficient, at its unchanged observation clock. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOriginalCoefficientDistance

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianRationalHorner (qmul qmul_canonical)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (qone_bounded bound_congr power)
open GaussianRationalRoundedPower (multiply_distance_bound)
open GaussianReciprocalHorner (qmul_one_right)
open TwistThetaOrdinaryAmplitudes (plainBody plain_at)
open TwistThetaOriginalCoefficients (originalBody originalData originalTerm original_body_at original_weight_bound)
open TwistThetaOriginalGaussian (weightF weightData)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def gaussianWeight (i U V j p z : PTm n) : PTm n :=
  let A := succ i*U
  qmul (power (radiusPoint A V) j) (ap2 weightF p (weightData A V z))

private theorem gaussian_weight_bounded (i U V j p z : PTm n)
    (hV : Γ ⊢[PRAAx] le one V) (hj : Γ ⊢[PRAAx] le j one) :
    Γ ⊢[PRAAx] bounded (gaussianWeight i U V j p z) one one := by
  let W := gaussianWeight i U V j p z
  have hAmplitude : Γ ⊢[PRAAx] bounded (inst2 plainBody i zero) one one := by
    rw [plain_at]
    exact qone_bounded
  ipra_rcases (original_weight_bound plainBody i U V j p zero z hV hj hAmplitude) as
    ⟨hD, hC, _, hRow⟩
  have hw : Γ ⊢[PRAAx] originalTerm plainBody i U V j p zero z ≐ W := by
    unfold originalTerm
    rw [plain_at]
    exact (qmul_commutative _ W).eqTrans (qmul_one_right W (qmul_canonical _ _))
  have row := (original_body_at plainBody i U V j p zero z).eqTrans hw
  have cap := bound_congr row (.eqRefl _) (.eqRefl _) hRow
  exact bounded_radius_mono W _ _ one one hD (le_refl one)
    (le_congr (Common.mul_one_right _).eqSymm (one_mul _).eqSymm hC) cap

/-- Changing the sampled amplitude by at most A/B changes the sampled
original Gaussian coefficient by at most the same amount. -/
theorem original_coefficient_distance (f g : PTm 2) (i U V j p x y z A B : PTm n)
    (hV : Γ ⊢[PRAAx] le one V) (hj : Γ ⊢[PRAAx] le j one) (hB : Γ ⊢[PRAAx] le one B)
    (hfg : Γ ⊢[PRAAx] distanceBounded (inst2 f i x) (inst2 g i y) A B) :
    Γ ⊢[PRAAx] distanceBounded
      (inst2 (originalBody f) i (originalData U V j p x z))
      (inst2 (originalBody g) i (originalData U V j p y z)) A B := by
  let W := gaussianWeight i U V j p z
  have left := (original_body_at (Γ := Γ) f i U V j p x z).eqTrans (qmul_commutative (inst2 f i x) W)
  have right := (original_body_at (Γ := Γ) g i U V j p y z).eqTrans (qmul_commutative (inst2 g i y) W)
  exact distance_congr left.eqSymm right.eqSymm (.eqRefl _) (.eqRefl _)
    (multiply_distance_bound W _ _ _ _ hB (gaussian_weight_bounded i U V j p z hV hj) hfg)

#print axioms original_coefficient_distance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOriginalCoefficientDistance
