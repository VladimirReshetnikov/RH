import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderCenterObservation

/-! Timing comparisons for the two original point-one evaluators. -/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 230000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderCenterClock

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalMetric (distanceBounded)
open GaussianRootSchedule (binaryLength)
open GeneratedExponentTables (count)
open PrimeRemainderCenterObservation (retainedObservation principalObservation baseObservation base_retained
  base_principal)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem retained_clock_mono (p s q o J : PTm n) (h : Γ ⊢[PRAAx] le p s) :
    Γ ⊢[PRAAx] le (PrimeRemainderRetainedLogDerivative.quotientClock p q o J)
      (PrimeRemainderRetainedLogDerivative.quotientClock s q o J) := by
  let C := binaryLength (PrimeRemainderRetainedLogDerivative.quotientCost q J)
  let E := binaryLength (PrimeRemainderRetainedCenterCofinality.meshError q J+
    PrimeRemainderRetainedCenterCofinality.meshError q J)
  have plus := add_le_add_right C h
  have mesh := add_le_add_right E (LeanProofs.IPRA.Order.succ_le_succ plus)
  exact add_le_add_left (RetainedLocalAxisMargin.targetClock q o J)
    (add_le_add_right (num 3) (add_le_add₂ mesh plus))

private theorem principal_clock_pays (s q J : PTm n) :
    Γ ⊢[PRAAx] le s (PrimeRemainderPrincipalLogDerivative.quotientClock s q J) := by
  let C := binaryLength (PrimeRemainderPrincipalLogDerivative.quotientCost q J)
  let v := s+C
  let W := PrincipalTaylorStageAgreement.pairCost q J (zero+zero) (one+(zero+zero))
  let R : PTm n := (zero+zero)+num 10*(one+(zero+zero))
  let u := RetainedLocalComparisonSchedule.scale q J (v+binaryLength W) R
  have h : Γ ⊢[PRAAx] le (v+binaryLength W) u :=
    (RetainedLocalComparisonSchedule.scale_lower q J (v+binaryLength W) R).andE₂.andE₂.andE₂.andE₁
  have e : Γ ⊢[PRAAx] le u (succ (unit u)) :=
    le_trans (le_succ_self u) (le_trans (RationalClosure.succ_le_two_pow u) (le_succ_self (unit u)))
  have hs : Γ ⊢[PRAAx] le s (v+binaryLength W) := le_trans (le_add_right s C) (le_add_right _ _)
  have pay : Γ ⊢[PRAAx] le (PrincipalTaylorStageAgreement.queryStage q J v one zero zero)
      (PrimeRemainderPrincipalLogDerivative.quotientClock s q J) := le_add_left _ _
  exact le_trans (le_trans hs (le_trans h e)) pay

/-- It suffices to pay the principal comparison clock once. The
retained clocks increase with their requested precision. -/
def comparisonClock (p q J : PTm n) : PTm n :=
  p+PrimeRemainderPrincipalLogDerivative.quotientClock p q J

theorem subst_comparison_clock {m : ℕ} (σ : Fin n → PTm m) (p q J : PTm n) :
    Syn.subst σ (comparisonClock p q J) =
      comparisonClock (Syn.subst σ p) (Syn.subst σ q) (Syn.subst σ J) := by
  simp [comparisonClock, PrimeRemainderPrincipalLogDerivative.quotientClock,
    PrimeRemainderPrincipalLogDerivative.quotientCost, PrimeRemainderPrincipalLogDerivative.derivativeStage,
    PrimeRemainderPrincipalLogDerivative.meshExponent, PrimeRemainderPrincipalLogDerivative.valuePrecision,
    PrimeRemainderPrincipalCenterCofinality.meshError, PrimeRemainderPrincipalCenterCofinality.pairStage,
    PrincipalRightUniformDerivative.derivativeCap, PrincipalRightUniformDerivative.outerNumerator,
    PrincipalRightUniformDerivative.innerNumerator, PrincipalTaylorUniformCoefficientBound.sourceCoefficientCap,
    PrincipalTaylorStageAgreement.queryStage, PrincipalTaylorStageAgreement.observationStage,
    PrincipalTaylorStageAgreement.firstStage, PrincipalTaylorStageAgreement.pairCost,
    PrincipalTaylorRawTerminalAgreement.subst_cost, RetainedLocalComparisonSchedule.degreeStage,
    RetainedLocalComparisonSchedule.scale, PTm.subst_num]

theorem retained_later (p q o J s t : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hs : Γ ⊢[PRAAx] le p s) (ht : Γ ⊢[PRAAx] le p t) :
    Γ ⊢[PRAAx] distanceBounded (retainedObservation s q o J) (retainedObservation t q o J) one (unit p) :=
  PrimeRemainderRetainedLogDerivative.logarithmic_derivatives_at_precision p q o J _ _ hq ho
    (retained_clock_mono p s q o J hs) (retained_clock_mono p t q o J ht)

theorem actual_base_later (p q i J s t : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hi : Γ ⊢[PRAAx] lt i (succ (count q))) (hs : Γ ⊢[PRAAx] le (comparisonClock p q J) s)
    (ht : Γ ⊢[PRAAx] le (comparisonClock p q J) t) :
    Γ ⊢[PRAAx] distanceBounded (baseObservation s q i J) (baseObservation t q i J) one (unit p) := by
  refine .orE (LeanProofs.IPRA.Order.lt_succ_cases hi) ?_ ?_
  · have first := base_retained s q i J (show (lt i (count q)) :: Γ ⊢[PRAAx] lt i (count q) from Prf.hyp0)
    have second := base_retained t q i J (show (lt i (count q)) :: Γ ⊢[PRAAx] lt i (count q) from Prf.hyp0)
    exact distance_congr first.eqSymm second.eqSymm (.eqRefl _) (.eqRefl _)
      (retained_later p q i J s t (Common.pos_of_one_le hq.wk) Prf.hyp0
        (le_trans (le_add_right _ _) hs.wk) (le_trans (le_add_right _ _) ht.wk))
  · have first := base_principal s q i J (show (i ≐ count q) :: Γ ⊢[PRAAx] i ≐ count q from Prf.hyp0)
    have second := base_principal t q i J (show (i ≐ count q) :: Γ ⊢[PRAAx] i ≐ count q from Prf.hyp0)
    let Δ := (i ≐ count q) :: Γ
    let P : PTm n → PTm n → PTm n → PTm n := PrimeRemainderPrincipalLogDerivative.quotientClock
    have clockS : Δ ⊢[PRAAx] le (P p q J) (P s q J) :=
      le_trans (le_add_left (P p q J) p) (le_trans hs.wk (principal_clock_pays s q J))
    have clockT : Δ ⊢[PRAAx] le (P p q J) (P t q J) :=
      le_trans (le_add_left (P p q J) p) (le_trans ht.wk (principal_clock_pays t q J))
    exact distance_congr first.eqSymm second.eqSymm (.eqRefl _) (.eqRefl _)
      (PrimeRemainderPrincipalLogDerivative.logarithmic_derivatives_at_precision p q J _ _ hq.wk clockS clockT)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderCenterClock
