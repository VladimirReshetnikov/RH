import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaPoissonGaussWeight
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryAmplitudes
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaReciprocalOriginalMajorants
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics

/-! A uniform complex comparison on the compact time interval supplies
the actual weighted theta comparison at the same finite cutoffs. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryCompactPoisson

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (fraction)
open GaussianRationalDistanceOrder (distance_radius_mono_den distance_symmetric)
open GaussianRationalHorner (canonical qadd qmul qmul_canonical positive_product)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalNormSquareTransport (value product_value)
open GaussianRationalPowerDifference (bounded_sum_one)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSyntheticDivision (qmul_congr qone)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_one_right)
open RationalArithmetic (add)
open RationalArgmin (rationalLE)
open RationalGaussianEmbedding (embed)
open TwistThetaOrdinaryAmplitudes (plainBody plain_unit_amplitudes)
open TwistThetaOriginalTruncation (thetaSum)
open TwistThetaPoissonGaussWeight (reflectedSample weighted_comparison_of_gauss)
open TwistThetaReciprocalOriginalMajorants (observationError)
open TwistThetaTailIntegrand (theta_bound)
open TwistThetaWeightedNormVariation (weightedNorm)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def lowRadius (P : PTm n) : PTm n := two*((num 16*P)*(num 16*P))

private def highRadius (P : PTm n) : PTm n := two*(P*P)

private def weightDenominator (T H : PTm n) : PTm n := (T*T)*(two*(H*H))

/-- Both complex errors may use the same denominator, which is uniform
in the time address, native clock and appended coefficient counts. -/
def comparisonDenominator (P T H : PTm n) : PTm n :=
  (lowRadius P+(one+lowRadius P)+num 16*(highRadius P*highRadius P))*weightDenominator T H

ipra_subst comparisonDenominator [lowRadius, highRadius, weightDenominator, one, two]

theorem comparison_denominator_positive (P T H : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hT : Γ ⊢[PRAAx] le one T) (hH : Γ ⊢[PRAAx] le one H) :
    Γ ⊢[PRAAx] le one (comparisonDenominator P T H) := by
  ipra_pos with [hP, hT, hH] using [comparisonDenominator, lowRadius, highRadius, weightDenominator]

/-- The unit factor used to orient a signed odd Fourier coefficient
preserves the exact squared norm of its Gauss sum. -/
theorem energy_of_unit_factor (r G : PTm n) (h : Γ ⊢[PRAAx] value r ≐ qone) :
    Γ ⊢[PRAAx] value (qmul r G) ≐ value G := by
  exact (product_value r G).eqTrans ((qmul_congr h (.eqRefl _)).eqTrans
    ((qmul_commutative qone (value G)).eqTrans (qmul_one_right _ (qmul_canonical _ _))))

private theorem uniform_theta_bound (d M N U V p z : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hU : Γ ⊢[PRAAx] le one U) (hV : Γ ⊢[PRAAx] le one V)
    (ratio : Γ ⊢[PRAAx] le V (M*U)) :
    Γ ⊢[PRAAx] bounded (thetaSum plainBody N d U V one p zero z) (two*(M*M)) one := by
  have square := Common.mul_le_mul ratio ratio
  have paid : Γ ⊢[PRAAx] le (two*(V*V)*one) ((two*(M*M))*(U*U)) :=
    le_congr (Common.mul_one_right _).eqSymm (by ipra_ring) (mul_le_mul_left two square)
  exact GaussianCoefficientNameBounds.bounded_radius_mono _ _ _ _ _
    (positive_product U U hU hU) (le_refl one) paid
    (theta_bound plainBody N d U V one p zero z hN hU hV (le_refl one)
      (plain_unit_amplitudes N zero))

/-- The compact time range supplies coefficient norm caps independent
of both finite cutoffs. Hence the complex approximation and the Gauss
energy approximation pay the exact one-sided weighted error. -/
theorem weighted_at (d P N S U V p q z G T H : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hN : Γ ⊢[PRAAx] le one N) (hS : Γ ⊢[PRAAx] le one S)
    (hU : Γ ⊢[PRAAx] le one U) (hV : Γ ⊢[PRAAx] le one V)
    (hT : Γ ⊢[PRAAx] le one T) (hH : Γ ⊢[PRAAx] le one H)
    (time : Γ ⊢[PRAAx] le U V) (reciprocal : Γ ⊢[PRAAx] le V (num 16*(P*U))) :
    let D := comparisonDenominator P T H
    let x := thetaSum plainBody N (succ d) U V one p zero z
    let y := thetaSum plainBody S (succ d) V (P*U) one q zero z
    (Γ ⊢[PRAAx] distanceBounded x (reflectedSample G y P U V) one D) →
    (Γ ⊢[PRAAx] distanceBounded (value G) (embed (fraction P one)) one D) →
    (Γ ⊢[PRAAx] rationalLE (weightedNorm x U V) (add (weightedNorm y V (P*U)) (observationError T H))) := by
  intro D x y close gauss
  let A := lowRadius P
  let B := one+A
  let C := highRadius P
  let R := reflectedSample G y P U V
  let E := weightDenominator T H
  have hD := comparison_denominator_positive P T H hP hT hH
  have hE : Γ ⊢[PRAAx] le one E := by ipra_pos with [hT, hH] using [E, weightDenominator]
  have hPU := positive_product P U hP hU
  have start := le_congr (.eqRefl _) (mul_assoc (num 16) P U).eqSymm reciprocal
  have hx : Γ ⊢[PRAAx] bounded x A one :=
    uniform_theta_bound (succ d) (num 16*P) N U V p z hN hU hV start
  have hy : Γ ⊢[PRAAx] bounded y C one :=
    uniform_theta_bound (succ d) P S V (P*U) q z hS hV hPU (mul_le_mul_left P time)
  have oneError := distance_radius_mono_den (le_refl one) hD close
  have reverse := distance_symmetric x R one one (le_refl _) oneError
  have hR : Γ ⊢[PRAAx] canonical R := qmul_canonical _ _
  have cancel : Γ ⊢[PRAAx] qadd (qsub R x) x ≐ R := by ipra_gauss_eq with [hR]
  have hr : Γ ⊢[PRAAx] bounded R B one :=
    bound_congr cancel (.eqRefl _) (.eqRefl _) (bounded_sum_one reverse hx)
  have paid :
      Γ ⊢[PRAAx] le ((((A+B)*one)*D+(num 16*(C*C)*one)*D)*E) (one*(D*D)) := by
    have same : Γ ⊢[PRAAx] (((A+B)*one)*D+(num 16*(C*C)*one)*D)*E ≐ one*(D*D) := by
      unfold D A B C E comparisonDenominator
      ipra_ring
    exact le_congr same.eqSymm (.eqRefl _) (le_refl _)
  exact weighted_comparison_of_gauss x y G P U V A B C one D one D one E
    hP hU hV hD hD hE time reciprocal hx hy hr close gauss paid

#print axioms energy_of_unit_factor
#print axioms weighted_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryCompactPoisson
