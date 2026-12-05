import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderCenterObservation

/-! Read the calibrated chart observations in the original finite center fold. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderCenterRow

open_ipra
open LeanProofs.IPRA.Analysis
open PrimeRemainderCenterObservation (retainedObservation principalObservation baseObservation rowBody)
open GaussianRationalFiniteSum (sum sum_succ)
open GaussianRationalHorner (qadd)
open GaussianRationalSyntheticDivision (qadd_congr)
open GaussianRationalMetric (qsub subst_qsub)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)

variable {n m : ℕ}

@[simp] private theorem subst_real_clock (σ : Fin n → PTm m) (q : PTm n) :
    Syn.subst σ (RetainedRealAxisCenter.centerClock q) =
      RetainedRealAxisCenter.centerClock (Syn.subst σ q) := by
  change Syn.subst σ (GaussianRootSchedule.binaryLength
    ((two+RawCharacterPrunedSampling.stridedComparisonCost q zero (num 16))*(num 16*q))) = _
  simp only [GaussianRootSchedule.subst_binaryLength,PTm.subst_mul,PTm.subst_add,PTm.subst_num,
    RawCharacterPrunedSampling.subst_stridedComparisonCost,two,PTm.subst_succ,PTm.subst_zero]
  rfl

private theorem subst_retained (σ : Fin n → PTm m) (s q o J : PTm n) :
    Syn.subst σ (retainedObservation s q o J) =
      retainedObservation (Syn.subst σ s) (Syn.subst σ q) (Syn.subst σ o) (Syn.subst σ J) := by
  simp [retainedObservation, PrimeRemainderRetainedLogDerivative.logDerivativeAtOne,
    PrimeRemainderRetainedLogDerivative.centerValue, PrimeRemainderRetainedLogDerivative.quotientClock,
    PrimeRemainderRetainedLogDerivative.quotientCost, PrimeRemainderRetainedLogDerivative.floorDenominator,
    PrimeRemainderRetainedCenterCofinality.derivativeAtOne, PrimeRemainderRetainedCenterCofinality.workingPrecision,
    PrimeRemainderRetainedCenterCofinality.meshExponent, PrimeRemainderRetainedCenterCofinality.meshError,
    PrimeRemainderChartCenter.retainedTable, PrimeRemainderChartCenter.centeredTable,
    RetainedTaylorEvaluationName.sample, RetainedTaylorEvaluationName.scheduled,
    RetainedTaylorUniformDerivativeBound.derivativeCap, RetainedLocalAxisMargin.targetClock,
    RetainedLocalAxisMargin.sourceClock, RetainedLocalAxisMargin.denominator,
    RetainedEulerCenterReadback.stepDenFor, RetainedEulerCenterReadback.lipschitz, RetainedEulerCenterReadback.squareCap,
    RetainedTaylorValueLipschitz.cap, RetainedTaylorUniformValueBound.cap, RetainedCenterChartAgreement.shift,
    RetainedNonrealOrdinateCenter.centerClockFor, RetainedNonrealOrdinateCenter.cutoff,
    NonrealEulerDirectShift.denominator, NonrealEulerCenterPayment.requiredDenominator,
    RetainedEulerCenterReadback.observationFloor, RetainedEulerCenterReadback.branchFloor,
    CofinalFactorialEulerProduct.commonFloor, CofinalFactorialEulerProduct.cost, CofinalFactorialEulerProduct.height,
    PrincipalFactorialEulerAccuracy.minimum, PrincipalFactorialEulerAccuracy.shortStage,
    GeneratedCharacterSquare.squareIndex, GeneratedExponentTables.indexOfRaw,
    LeanProofs.IPRA.Foundations.FilteredEnumeration.rank, GaussianBalancedRadiusSyntax.coefficient,
    CountedDiskPrincipalPoleCollar.polePoint,
    RetainedLocalEvaluatorAgreement.subst_centeredQuery, PTm.subst_num]

private theorem subst_principal (σ : Fin n → PTm m) (s q J : PTm n) :
    Syn.subst σ (principalObservation s q J) =
      principalObservation (Syn.subst σ s) (Syn.subst σ q) (Syn.subst σ J) := by
  simp [principalObservation, PrimeRemainderPrincipalLogDerivative.logDerivativeAtOne,
    PrimeRemainderPrincipalLogDerivative.centerValue, PrimeRemainderPrincipalLogDerivative.quotientClock,
    PrimeRemainderPrincipalLogDerivative.quotientCost, PrimeRemainderPrincipalLogDerivative.derivativeStage,
    PrimeRemainderPrincipalLogDerivative.meshExponent, PrimeRemainderPrincipalLogDerivative.valuePrecision,
    PrimeRemainderPrincipalLogDerivative.reportStage, PrimeRemainderPrincipalLogDerivative.reportLength,
    PrimeRemainderPrincipalCenterCofinality.derivativeAtOne, PrimeRemainderPrincipalCenterCofinality.meshError,
    PrimeRemainderPrincipalCenterCofinality.pairStage, PrimeRemainderChartCenter.centeredTable,
    PrincipalTaylorSplit.source, PrincipalRightUniformDerivative.derivativeCap, PrincipalRightUniformDerivative.outerNumerator,
    PrincipalRightUniformDerivative.innerNumerator, PrincipalTaylorUniformCoefficientBound.sourceCoefficientCap,
    PrincipalTaylorStageAgreement.queryStage, PrincipalTaylorStageAgreement.observationStage,
    PrincipalTaylorStageAgreement.firstStage, PrincipalTaylorStageAgreement.pairCost,
    PrincipalTaylorRawTerminalAgreement.subst_cost, RetainedLocalComparisonSchedule.degreeStage, RetainedLocalComparisonSchedule.scale,
    CountedDiskPrincipalSplitChart.reportSplitStage, PrincipalTaylorPrescribedBudget.prescribedStage,
    CountedGridResolutionTerm.resolutionT, CountedGridResolutionTerm.precisionExponentT,
    CountedGridResolutionTerm.majorantT, PrincipalRightGridFormula.samplingPrecisionT, GaussianBalancedRadiusSyntax.coefficient,
    CountedDiskPrincipalPoleCollar.polePoint, RetainedLocalEvaluatorAgreement.subst_centeredQuery, PTm.subst_num]

private theorem subst_base (σ : Fin n → PTm m) (s q o J : PTm n) :
    Syn.subst σ (baseObservation s q o J) =
      baseObservation (Syn.subst σ s) (Syn.subst σ q) (Syn.subst σ o) (Syn.subst σ J) := by
  simp [baseObservation, LeanProofs.IPRA.Foundations.GuardedTotalization.sel, subst_retained, subst_principal, one]

variable {Γ : List (Fm PTm n)}

/-- Read the actual summand after unpacking the precision, both moduli,
the chart and the supplied twist table. -/
theorem row_at (s q d J T i : PTm n) :
    let p := pairT (pairT q d) (pairT (pairT J s) T)
    Γ ⊢[PRAAx] inst2 rowBody i p ≐
      qsub (retainedObservation s (q*d) (entry T i) J) (baseObservation s q i J) := by
  intro p
  have first := fst_pair (Γ := Γ) (pairT q d) (pairT (pairT J s) T)
  have second := snd_pair (Γ := Γ) (pairT q d) (pairT (pairT J s) T)
  have middle := (congrFst second).eqTrans (fst_pair (pairT J s) T)
  have q' := (congrFst first).eqTrans (fst_pair q d)
  have d' := (congrSnd first).eqTrans (snd_pair q d)
  have J' := (congrFst middle).eqTrans (fst_pair J s)
  have s' := (congrSnd middle).eqTrans (snd_pair J s)
  have T' := (congrSnd second).eqTrans (snd_pair (pairT J s) T)
  simp only [rowBody,inst2,subst_qsub,subst_retained,subst_base,subst_entry,subst_sndT,subst_fstT,
    PTm.subst_mul,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (qsub (retainedObservation (var 0) ((var 1)*(var 2)) (entry (var 3) (var 4)) (var 5))
    (baseObservation (var 0) (var 1) (var 4) (var 5)) : PTm 6)
    with [s',q',d',T',.eqRefl i,J'] using [subst_qsub,subst_retained,subst_base,subst_entry]

/-- The next summand of the original prefix is the difference of the
two calibrated point-one observations for the actual ordinal pair. -/
theorem center_prefix_succ (s q d J T i : PTm n) :
    let p := pairT (pairT q d) (pairT (pairT J s) T)
    Γ ⊢[PRAAx] sum rowBody (succ i) p ≐ qadd (sum rowBody i p)
      (qsub (retainedObservation s (q*d) (entry T i) J) (baseObservation s q i J)) :=
  (GaussianRationalFiniteSum.sum_succ rowBody i _).eqTrans (qadd_congr (.eqRefl _) (row_at s q d J T i))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderCenterRow
