import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderCenteredEulerName
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderEulerPoleCharge

/-! Align independently paid principal and retained strict-right Euler
observations with the original named mean and centered first node. -/

set_option autoImplicit false
set_option maxHeartbeats 780000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderIndependentEulerName

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianFastValueCut (exponent)
open GaussianRationalDistanceOrder
  (distance_congr distance_radius_mono distance_symmetric distance_triangle_same)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qsub_congr)
open GaussianRootSchedule (binaryLength)
open PrimeRemainderCenteredName (against_components cube loss nodeNameData observationPrecision)
open PrimeRemainderCenteredTransform (rateAt transform)
open PrimeRemainderEulerMeanAlignment
  (eulerObservation observation_against_euler_mean principalPrecision principalReport)
open PrimeRemainderEulerMeanRows (poleAndConstant strictRightEulerMean)
open PrimeRemainderEulerPoleCharge (chargedMoment charged_moment_at_node)
open PrimeRemainderPrincipalRealLogDerivative (quotientClock)
open PrimeRemainderRealMean (observation rowPrecision)
open PrimeRemainderRealMeanName (source observation_against_name)
open PrincipalRightVaryingMomentName (input nameF subst_input)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- These Euler clocks can come from the original finite grid, independent
of the canonical Euler name's clock choices. -/
theorem observation_against_original_name (r s t p q d J b g : PTm n)
    (hs : Γ ⊢[PRAAx] source q d J b g)
    (hS : Γ ⊢[PRAAx] le (rowPrecision r q) s)
    (hT : Γ ⊢[PRAAx] le (principalPrecision r q b) t)
    (hP : Γ ⊢[PRAAx] le r p) :
    Γ ⊢[PRAAx] distanceBounded (eulerObservation s t q d b g)
      (ap2 PrimeRemainderRealMeanName.nameF p (PrimeRemainderRealMeanName.data q d J b g)) two (unit r) := by
  let u := principalReport r q J b g+quotientClock (rowPrecision r q) q J (b+g) b
  have left := observation_against_euler_mean r s t u q d J b g hs hT (le_add_right _ _)
  have right := observation_against_name r p s u q d J b g hs hP hS (le_add_left _ _)
  have hU : Γ ⊢[PRAAx] le one (unit r) := unit_positive r
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ hU (distance_symmetric _ _ _ _ hU left) right)

private theorem literal_principal_value (t q b : PTm n) :
    Γ ⊢[PRAAx] ap2 nameF t (input q (succ b) b zero zero b zero) ≐
      ap2 nameF t (input q (b+one) b zero zero b zero) :=
  congrAp2 nameF (.eqRefl t)
    (by
      ipra_congr (input (var 0) (var 1) (var 2) zero zero (var 2) zero : PTm 3)
        with [.eqRefl q,succ_eq_add_one b,.eqRefl b] using [subst_input,PTm.subst_zero])

/-- The pole-charged transform of any sufficiently late literal finite
Euler observation agrees with the original named centered first node. -/
theorem first_charged_against_name (r p s t q d J a C : PTm n)
    (ha : Γ ⊢[PRAAx] le one a)
    (hs : Γ ⊢[PRAAx] source q d J (cube a) one)
    (hP : Γ ⊢[PRAAx] le r p)
    (hS : Γ ⊢[PRAAx] le (rowPrecision (succ (observationPrecision r a)) q) s)
    (hT : Γ ⊢[PRAAx] le (principalPrecision (succ (observationPrecision r a)) q (cube a)) t)
    (hC : Γ ⊢[PRAAx] distanceBounded C
      (ap2 PrimeRemainderCenterName.nameF (exponent (loss a) p) (PrimeRemainderCenterName.data q d J))
      one (unit (observationPrecision r a))) :
    let b := cube a
    let R := ap2 nameF t (input q (succ b) b zero zero b zero)
    let E := strictRightEulerMean s q d b one R
    Γ ⊢[PRAAx] distanceBounded (chargedMoment q a one E C)
      (ap2 PrimeRemainderCenteredName.nameF p (nodeNameData q d J a one)) one (unit r) := by
  intro b R E
  let v := observationPrecision r a
  let w := succ v
  let P := exponent (loss a) p
  let T := eulerObservation s t q d b one
  let U := qsub E (poleAndConstant q b one)
  have hvP : Γ ⊢[PRAAx] le w P := by
    have hN : Γ ⊢[PRAAx] le (binaryLength (loss a)+one) (GaussianFastValueCut.normalizer (loss a)) :=
      le_of_eq_add (d := one) (by unfold GaussianFastValueCut.normalizer; ipra_ring)
    exact le_congr (by dsimp only [w,v,observationPrecision]; ipra_ring) (.eqRefl _) (add_le_add₂ hP hN)
  have raw := observation_against_original_name w s t P q d J b one hs hS hT hvP
  have equal : Γ ⊢[PRAAx] U ≐ T := by
    refine qsub_congr ?_ (.eqRefl _)
    exact qmul_congr (qadd_congr (.eqRefl _) (qsub_congr (literal_principal_value t q b) (.eqRefl _))) (.eqRefl _)
  have half : Γ ⊢[PRAAx] two*unit v ≐ one*unit w :=
    (mul_comm _ _).eqTrans ((pw_succ two v).eqSymm.eqTrans (one_mul _).eqSymm)
  have hMean := distance_radius_mono _ _ _ _ one (unit v) (unit_positive w) (unit_positive v)
    (le_congr half.eqSymm (.eqRefl _) (le_refl _))
    (distance_congr equal.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) raw)
  exact distance_congr (charged_moment_at_node q a one E C ha (le_refl _)) (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (against_components r p q d J a one U C ha (le_refl _) hMean hC)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderIndependentEulerName
