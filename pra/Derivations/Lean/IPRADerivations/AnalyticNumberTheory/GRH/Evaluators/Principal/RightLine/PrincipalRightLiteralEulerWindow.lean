import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightLiteralEulerFold
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.OrderTactics

/-! The original weighted principal Taylor window compared with the exact finite Euler window. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightLiteralEulerWindow

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open CountedGridResolutionTerm (resolutionT)
open GaussianCoefficientNameBounds (unit subst_unit)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianReconstructionRoots (distance_triangle)
open GaussianRootSchedule (binaryLength subst_binaryLength)
open PrincipalPoleContourGuards (pole subst_pole)
open PrincipalRightEulerCutoff (rowBudget subst_rowBudget)
open PrincipalRightLiteralEuler (scheduled_corrected_row_against_euler)
open PrincipalRightLiteralEulerFold (scheduled_window_against_euler)
open PrincipalRightLiteralEulerRows (modelValue modelWindow)
open PrincipalRightLiteralPrefix (sourcePhaseClock sourceWeightClock)
open PrincipalRightScheduledFold (principal_right_fold_against_schedule scheduledRightFold)
open PrincipalRightScheduledQuotient (scheduledPrincipalRow)
open PrincipalRightUniformDerivative (derivativeCap outerNumerator)
open PrincipalRightUniformSplitTransfer (splitTransferCost)
open PrincipalRightUnitPrefix (cutoff)
open PrincipalTaylorPrescribedAcceptance (subst_resolutionT)
open PrincipalTaylorSplit (roots subst_source)
open QuarticTaylorCoefficientProgram (anchor subst_anchor)
open RetainedContourAppendPoint (appendPoint)
open RetainedRegularContourColumns (windowWeights)
open RetainedRightContourKernelError (phaseBudget)
open RetainedRightContourPrecision (windowQueries)
open RetainedRightContourRootSum (perRootFold rootContribution)
open RetainedRightContourValueTransfer (weightNumerator weightDenominator weight_denominator_positive window_index)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst PrincipalTaylorOuterAgreement.prefixCost [one]
ipra_subst PrincipalTaylorOuterAgreement.comparisonCost
  [subst_prefixCost,PrincipalTaylorCommonCutoff.subst_cutoffCost,PrincipalTaylorCommonClock.subst_retimingCost,one]
ipra_subst PrincipalTaylorPrescribedAgreement.workingPrecision [subst_comparisonCost,subst_binaryLength,subst_anchor]
ipra_subst PrincipalTaylorPrescribedBudget.prescribedStage
  [PrincipalRightGridFormula.samplingPrecisionT,QuarticTaylorBudgets.subst_strictBinaryLength,subst_resolutionT,two]
ipra_subst CountedDiskPrincipalSplitChart.reportSplitStage [subst_prescribedStage]
ipra_subst PrincipalTaylorPrescribedBudget.activeShell
  [PrincipalTaylorPrescribedBudget.suffixPrecision,QuarticTaylorBudgets.subst_termCountFor,subst_binaryLength]
ipra_subst RawCharacterPrunedSampling.shortCutoff [ComplexQuarticDyadicTail.subst_dyadic]
ipra_subst PrincipalRightUnitPrefix.cutoff
  [subst_shortCutoff,subst_activeShell,subst_workingPrecision,subst_prescribedStage]
ipra_subst PrincipalRightLiteralPrefix.sourcePhaseClock
  [RawCharacterPrunedSampling.inputPrecision,subst_workingPrecision,subst_prescribedStage,subst_cutoff,subst_binaryLength]
ipra_subst PrincipalTaylorOuterRows.samplingClock
  [RawCharacterRealWeightAgreement.rawClock,RawCharacterRealWeightAgreement.comparisonBit,GaussianFastValueCut.subst_exponent,
    RawCharacterCommonTaylorRow.subst_observationClockAtRadius,QuarticTaylorBudgets.subst_termCountFor,subst_anchor]
ipra_subst PrincipalRightLiteralPrefix.sourceWeightClock
  [subst_samplingClock,subst_activeShell,subst_workingPrecision,subst_prescribedStage,subst_binaryLength,subst_sourcePhaseClock,two]

private def reportDen (q J L : PTm n) : PTm n := num 16*resolutionT q L (J+num 8)

private def prefixDen (q J L X : PTm n) : PTm n := (num 64*X)*unit (sourcePhaseClock q J L)

private def eulerDen (S p Y : PTm n) : PTm n := (S*unit p)*((num 256*Y)*(unit p*unit p))

def rowDenominator (q J L S X p Y : PTm n) : PTm n :=
  (S*reportDen q J L)*(prefixDen q J L X*eulerDen S p Y)

def rowNumerator (q J L S X p Y : PTm n) : PTm n :=
  let B := binaryLength X
  let D := reportDen q J L
  let U := unit (sourcePhaseClock q J L)
  let Q := num 64*X
  let C := num 65*U+(X*num 4)*Q
  let prefixError := S*(two*C+(X*num 18)*Q)
  let F := (num 256*Y)*(unit p*unit p)
  let eulerError := (num 6*(B*B)*unit p+num 174*(S*S)*(X*X))*F+
    ((num 867*B)*(unit p*unit p)+(X*rowBudget X B p p)*(num 256*Y))*(S*unit p)
  let modelDen := (Q*U)*eulerDen S p Y
  let modelError := prefixError*eulerDen S p Y+eulerError*(Q*U)
  let sourceError := (num 8*(derivativeCap q J*outerNumerator J))*D+num 288*anchor J*(S*S)
  sourceError*modelDen+((num 16*anchor J)*modelError)*(S*D)

ipra_subst reportDen [subst_resolutionT]
ipra_subst prefixDen [subst_sourcePhaseClock,subst_unit]
ipra_subst eulerDen [subst_unit]
ipra_subst rowDenominator [subst_reportDen,subst_prefixDen,subst_eulerDen]
ipra_subst rowNumerator [subst_reportDen,subst_eulerDen,subst_sourcePhaseClock,subst_unit,subst_binaryLength,
  subst_rowBudget,PrincipalRightUniformDerivative.derivativeCap,PrincipalRightUniformDerivative.outerNumerator,
  PrincipalRightUniformDerivative.innerNumerator,PrincipalTaylorUniformCoefficientBound.subst_sourceCoefficientCap,
  subst_anchor,two,PTm.subst_succ]

theorem row_denominator_positive (q J L S X p Y : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hX : Γ ⊢[PRAAx] le one X) (hY : Γ ⊢[PRAAx] le one Y) :
    Γ ⊢[PRAAx] le one (rowDenominator q J L S X p Y) := by ipra_pos

theorem right_window_against_finite_euler (K y h q J L S H U r p Y : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hS : Γ ⊢[PRAAx] le one S) (hU : Γ ⊢[PRAAx] le U (S*H))
    (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hX : Γ ⊢[PRAAx] le (succ r) (cutoff q J L))
    (hB : Γ ⊢[PRAAx] le (binaryLength (succ r)) S)
    (hClock : Γ ⊢[PRAAx] le (sourceWeightClock q J L S) p)
    (hY : Γ ⊢[PRAAx] le one Y) (hYY : Γ ⊢[PRAAx] le (Y*Y) (succ r)) :
    let X := succ r
    Γ ⊢[PRAAx] distanceBounded (scheduledRightFold K y h q J L S H U)
      (modelWindow K y h q J L S H U X p)
      ((two*U)*(weightNumerator y h*rowNumerator q J L S X p Y))
      (weightDenominator h S*rowDenominator q J L S X p Y) := by
  intro X
  have hD := row_denominator_positive q J L S X p Y hS (by ipra_pos) hY
  refine scheduled_window_against_euler K y h q J L S H U X p _ _ hy hh hS hU hD (.allI (.impI ?_))
  let s (v : PTm n) := Syn.shift v
  let i : PTm (n+1) := var 0
  let j := monus (s S*s H) (s U)+i
  let Δ := lt i (two*s U) :: Γ.map Fm.shift
  have hi : Δ ⊢[PRAAx] lt i (two*s U) := Prf.hyp0
  ipra_wk [hq, hL, hS, hU, hH, hX, hB, hClock, hY, hYY] using [s, Syn.shift, PTm.subst_mul,
    PTm.subst_num, PTm.subst_add, PTm.subst_succ, PTm.subst_zero, subst_cutoff,
    subst_binaryLength, subst_sourceWeightClock]
  have hj : Δ ⊢[PRAAx] le j (two*(s S*s H)) := le_of_lt (window_index _ _ _ _ hU hi)
  have near := scheduled_corrected_row_against_euler (s q) (s J) (s L) (s S) (s H) j (s r) (s p) (s Y)
    hq hL hS hj hH hX hB hClock hY hYY
  simp only [X,Syn.shift,subst_source,subst_reportSplitStage,subst_pole,
    subst_rowNumerator,subst_rowDenominator,PTm.subst_succ]
  simpa only [s,j,i,Syn.shift,scheduledPrincipalRow,modelValue,rowNumerator,rowDenominator,
    reportDen,prefixDen,eulerDen] using near

/-- The original ordered returned roots and the distinguished pole give
the same weighted finite Euler comparison with the split transfer paid. -/
theorem returned_window_against_finite_euler (K y h q J L S H U r p Y : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hS : Γ ⊢[PRAAx] le one S) (hU : Γ ⊢[PRAAx] le U (S*H))
    (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hX : Γ ⊢[PRAAx] le (succ r) (cutoff q J L))
    (hB : Γ ⊢[PRAAx] le (binaryLength (succ r)) S)
    (hClock : Γ ⊢[PRAAx] le (sourceWeightClock q J L S) p)
    (hY : Γ ⊢[PRAAx] le one Y) (hYY : Γ ⊢[PRAAx] le (Y*Y) (succ r)) :
    let X := succ r
    let t := reportSplitStage q J L
    let R := roots q J t
    let Q := appendPoint R (pole J)
    let V := windowQueries J S H U
    let W := windowWeights K y h S H U
    let M := two*U
    let A := (two*H)*((num 3*phaseBudget y h)*splitTransferCost q J)
    let B := num 6*h*unit (succ t)
    let E := M*(weightNumerator y h*rowNumerator q J L S X p Y)
    let D := weightDenominator h S*rowDenominator q J L S X p Y
    Γ ⊢[PRAAx] distanceBounded
      (qsub (perRootFold Q V W M) (qmul (radiusPoint two one) (rootContribution Q V W M (length R))))
      (modelWindow K y h q J L S H U X p) (A*D+E*B) (B*D) := by
  intro X t R Q V W M A B E D
  exact distance_triangle _ _ _ A B E D (by ipra_pos)
    (by ipra_pos with [weight_denominator_positive h S hh hS,
      row_denominator_positive q J L S X p Y hS (by ipra_pos) hY])
    (principal_right_fold_against_schedule K y h q J L S H U hy hh hq hL hS hH hU)
    (right_window_against_finite_euler K y h q J L S H U r p Y hy hh hq hL hS hU hH hX hB hClock hY hYY)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightLiteralEulerWindow
