import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionCorrection

/-! Start the joint observation and clearance induction. The first
disk compares the full absolute-weight sum to the signed model plus
its exact finite correction. The correction bound remains valid at
every later centre. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionQueryRule.Request

open_ipra
open LeanProofs.IPRA.Analysis
open ActualScheduleClock (degreeProgram)
open ActualScheduleFamily (stageGrid)
open ChartRecentringGuard (capAt)
open FinitePolePilotIteration (stageObservation)
open FinitePolePilotTransfer (coefficients_of_disk)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalMetric (distanceBounded)
open OrdinaryInvolutionLogEulerRows (modulus)
open PoleSumChart (polarApart)
open PrimeRemainderDyadicLaplaceQuadrature (argumentBody)
open PrimeRemainderMellinDirichletPrefix (panels)
open RHContourChartPoles (pole)
open RHContourCorrectionPrefix (cap)
open RHContourCorrectionProgram (radius)
open RHContourInitialBudget (cost)
open RHContourInitialShares (tail)
open RHContourRealBound (windows)
open RHContourRealCentre (point direction)
open RHContourRealModelReference (anchor)
open RHContourRealPath (scale)
open RHContourRealWeights (body)
open RationalGaussianEmbedding (axis)
open TubeMarksNodes (factorsApart)
open WeightedContourRH (chartOrigin)
open WeightedContourTables (chartOne)

variable {Γ : List (Fm PTm 1)} (r : Request) (W D c P t m I : PTm 1)

def correctedGuards (A B F M A0 AR : PTm 1) :=
  RHContourCorrectionPath.guards r.K r.w.f (chartOrigin r.w.J)
    (r.realRegular t m) (r.realTwisted t m) (direction W r.w.E D)
    (r.correctionTable W D c P I) (r.initialDegree W D c P) (r.realGrid W D c P) c
    (r.duration W D) P (var 0) A B F M (scale W r.w.E D) A0 AR

def observed (G : PTm 3) (s p : PTm 1) :=
  let g := r.realGrid W D c P
  let h := r.longGrid (r.initialLength W D c P)
  stageObservation (body g (r.majorant h)) (argumentBody (stageGrid g)) (windows g c)
    degreeProgram G s p (var 0)

theorem openCorrected (j U H T B F M A0 AR : PTm 1)
    (tests : Γ ⊢[PRAAx] r.initialTests W D c P t F m U H)
    (paid : Γ ⊢[PRAAx] le (cost modulus r.d r.w.J U H T F*unit (r.initialDigits W D c P+two)) (unit m))
    (hK : Γ ⊢[PRAAx] axis r.K) (hκ : Γ ⊢[PRAAx] axis r.κ)
    (hj : Γ ⊢[PRAAx] le j (r.initialLevel W D c P))
    (budget : Γ ⊢[PRAAx] le (RHContourCorrectionProgram.floor (cap j U H)) P)
    (size : Γ ⊢[PRAAx] radius B (cap j U H) ≐ c) :
    let h := r.longGrid (r.initialLength W D c P)
    let N := RHContourInitialPrime.count (r.realGrid W D c P) (r.initialLevel W D c P) (var 0)
    let R := r.realRegular t m
    let S := r.realTwisted t m
    let r0 := chartOrigin r.w.J
    let rb := pole r.w.J r.w.C r.w.E
    let f := r.w.f
    let a := point r.w.J W r.w.E D zero
    let μ := direction W r.w.E D
    let p := r.initialDigits W D c P
    (Γ ⊢[PRAAx] le I (panels h (unit j) x)) →
    (Γ ⊢[PRAAx] tail h I N x r.p r.w.C r.w.E r.K r.κ f) →
    (Γ ⊢[PRAAx] polarApart rb r0 R S a one F) →
    (Γ ⊢[PRAAx] factorsApart R (chartOne r0) one F) →
    (Γ ⊢[PRAAx] factorsApart S (chartOne r0) one F) →
    (Γ ⊢[PRAAx] distanceBounded r.κ (anchor f r0 R S) T (unit m)) →
    (Γ ⊢[PRAAx] RHContourCorrectionModel.guards r.K f r0 R S μ F M (scale W r.w.E D) A0 AR B P) →
    (Γ ⊢[PRAAx] le (RHContourRealInitialClock.floor R S F M A0 AR B) p) →
    (Γ ⊢[PRAAx] r.observed W D c P (r.correctedProgram W D c P t m I) zero p ⋏
      r.correctedGuards W D c P t m I (cap j U H) B F M A0 AR) := by
  intro h N R S r0 rb f a μ p hI positive far hu hw sample model hp
  have prefixData := r.correction_prefix W D c P t m I F U H j tests hK hκ hj hI positive
  ipra_rcases prefixData as ⟨window,agree,hQ,outer⟩
  refine .andI ?_ ?_
  · simp only [RHContourCorrectionModel.guards] at model
    ipra_rcases model as ⟨hF,_,_,bounds,_,wide,hA0,hAR,hB,_⟩
    have read := r.corrected_at_zero (Γ := Γ) W D c P t m I
    have initial := r.initialAgreement W D c P t F m U H T M A0 AR B I _ tests paid
      hF wide hA0 hB far hu hw sample bounds hAR hp window agree read.andE₂
    exact coefficients_of_disk _ _ _ _ _ _ _ read.andE₁ initial
  · have amount : Γ ⊢[PRAAx] radius B (cap j U H) ≐ capAt c (var 0) := by
      change Γ ⊢[PRAAx] _ ≐ inst1 c (var 0)
      rw [readDatum]
      exact size
    simp only [correctedGuards,RHContourCorrectionPath.guards,readDatum]
    exact .andI model (.andI hQ (.andI outer (.andI budget (.andI amount (.eqRefl _)))))

#print axioms openCorrected

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionQueryRule.Request
