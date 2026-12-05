import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderPrincipalRatioAlignment

/-! Cancel the actual finite principal Dirichlet factor and pass the
Euler operand through the exact pole subtraction. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderPrincipalEulerOperand

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianExponentialReference (unit_monotone)
open GaussianNamedDifference (difference_distance)
open GaussianRationalDistanceOrder
  (distance_congr distance_radius_mono distance_radius_mono_den distance_symmetric distance_triangle_same)
open GaussianRationalHorner (canonical positive_product qmul)
open GaussianRationalInvertibleNorm (qmul_roundtrip)
open GaussianRationalLowerBounds (inverse_bound lower reciprocal_identity_of_lower)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalQuotientPerturbation (quotient)
open GaussianRationalReciprocal (reciprocal)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qmul_congr)
open PrimeRemainderPrincipalLogDerivative (reportStage)
open PrimeRemainderPrincipalPrefixStep (logHead)
open PrimeRemainderPrincipalRatioAlignment (rawFloor report_against_raw_ratio workingPrecision)
open PrimeRemainderPrincipalRealLogDerivative (collarScale logDerivative poleDenominator)
open PrimeRemainderPrincipalSlopeAlignment (bareCutoff phaseFloor stageFloor weightFloor)
open PrincipalTaylorCommonRowError (rawHead)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Cancel the literal denominator at its proved floor and preserve the
original observation denominator. -/
theorem cancel_finite_factor (M W E A D F : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] le one F)
    (hE : Γ ⊢[PRAAx] canonical E) (hW : Γ ⊢[PRAAx] lower W one F)
    (h : Γ ⊢[PRAAx] distanceBounded (qmul E W) M A D) :
    Γ ⊢[PRAAx] distanceBounded (quotient M W) E (F*A) D := by
  let inv := reciprocal W
  have identity : Γ ⊢[PRAAx] qmul inv W ≐ GaussianRationalReciprocal.qone :=
    (qmul_commutative inv W).eqTrans (reciprocal_identity_of_lower W one F (le_refl _) hF hW)
  have remove : Γ ⊢[PRAAx] qmul inv (qmul E W) ≐ E :=
    (qmul_congr (.eqRefl inv) (qmul_commutative E W)).eqTrans (qmul_roundtrip inv W E identity hE)
  exact distance_congr (qmul_commutative inv M) remove (.eqRefl _) (.eqRefl _)
    (distance_mul_left_one hD (inverse_bound W one F (le_refl _) hF hW)
      (distance_symmetric _ _ _ _ hD h))

/-- A finite Euler operand with paid product error yields the original
principal report with its literal simple pole removed. The independently
chosen raw approximation precision can pay larger Euler cutoffs. -/
theorem report_against_euler_operand (r t q J u p K b g E A D : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b) (hg : Γ ⊢[PRAAx] le one g)
    (hNear : Γ ⊢[PRAAx] le (collarScale q J*g) b)
    (ht : Γ ⊢[PRAAx] le (succ r) t)
    (hu : Γ ⊢[PRAAx] le (stageFloor (workingPrecision t q J) q J b g) u)
    (hp : Γ ⊢[PRAAx] le (phaseFloor (workingPrecision t q J) q J b g) p)
    (hK : Γ ⊢[PRAAx] le (weightFloor (workingPrecision t q J) q J b g p) K)
    (hE : Γ ⊢[PRAAx] canonical E) (hD : Γ ⊢[PRAAx] le one D)
    (hPay : Γ ⊢[PRAAx] le ((rawFloor q*A)*unit (succ r)) D) :
    let X := bareCutoff (workingPrecision t q J) q J b
    let W := rawHead X q K p (b+g) b zero zero b
    let M := logHead X q K p (b+g) b zero zero b
    (Γ ⊢[PRAAx] distanceBounded (qmul E W) M A D) →
    (Γ ⊢[PRAAx] distanceBounded (logDerivative q J (reportStage q J u) (b+g) b)
      (qsub (radiusPoint b g) E) one (unit r)) := by
  intro X W M hProduct
  let F := rawFloor q
  let P := radiusPoint b g
  let U := unit (succ r)
  have hF : Γ ⊢[PRAAx] le one F :=
    positive_product _ _ Common.one_le_two (positive_product _ _ (Common.one_le_succ (num 7)) hq)
  have hU : Γ ⊢[PRAAx] le one U := unit_positive (succ r)
  have original := report_against_raw_ratio t q J u p K b g hq hb hg hNear hu hp hK
  have compare := cancel_finite_factor M W E A D F hD hF hE original.andE₁ hProduct
  have cut := distance_radius_mono _ _ _ _ one U hD hU
    (le_congr (.eqRefl _) (one_mul D).eqSymm hPay) compare
  have shift := difference_distance P P (quotient M W) E zero one U hU (distance_refl_zero P U hU) cut
  have endpoints := distance_triangle_same _ _ _ _ _ _ hU
    (distance_radius_mono_den hU (unit_monotone ht) original.andE₂)
    (distance_congr (.eqRefl _) (.eqRefl _) (zero_add one) (.eqRefl _) shift)
  have paid : Γ ⊢[PRAAx] (one+one)*unit r ≐ one*U :=
    (by ipra_ring : Γ ⊢[PRAAx] (one+one)*unit r ≐ unit r*two).eqTrans
      ((pw_succ two r).eqSymm.eqTrans (one_mul U).eqSymm)
  exact distance_radius_mono _ _ _ _ one (unit r) hU (unit_positive r)
    (le_congr paid.eqSymm (.eqRefl _) (le_refl _)) endpoints

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderPrincipalEulerOperand
