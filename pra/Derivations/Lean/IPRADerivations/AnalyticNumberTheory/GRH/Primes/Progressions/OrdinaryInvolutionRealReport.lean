import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionCorrection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealTerminalGap
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealRegularTerminal

/-! The ordinary prime selector controls the full real interval.
The terminal point is inside the report, below one, and to the
right of the Mellin barrier. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4700

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionQueryRule.Request

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (bounded qsub)
open GaussianRationalRootLogDerivative (rootSum)
open OrdinaryInvolutionLogEulerRows (modulus)
open PoleSumChart (polarApart)
open PrimeRemainderCenterName (source)
open PrincipalTaylorPrescribedAgreement (report_length_paid)
open RHContourChartPoles (pole)
open RHContourRealCentre (centres point)
open RHContourRealReportBand (report)
open RHContourTubeMarks (E)
open TwistThetaFixedMargin (margin_positive)
open TwistThetaOrdinarySelectedRow (phaseClock)
open WeightedContourRH (chartOrigin)
open WeightedContourTables (chartOne)

variable {Γ : List (Fm PTm 1)} (r : Request) (W D t m : PTm 1)

def realPrincipal := reportSplitStage modulus r.w.J (unit (r.realStage t m))

def terminalData (F A B : PTm 1) :=
  let r0 := chartOrigin r.w.J
  let rb := pole r.w.J r.w.C r.w.E
  let R := r.realRegular t m
  let S := r.realTwisted t m
  let z := point r.w.J W r.w.E D (r.duration W D)
  polarApart rb r0 R S z one F ⋏ lower (qsub z (chartOne r0)) one F ⋏
    bounded (rootSum R (length R) z) A one ⋏ bounded (rootSum S (length S) z) B one

private theorem width_positive (hN : Γ ⊢[PRAAx] le (num 100) r.N) :
    Γ ⊢[PRAAx] le one r.frame.T :=
  Common.one_le_mul _ _ (by ipra_pos) (le_trans (by ipra_pos) (report_length_paid _ hN))

theorem reportGeometry (hN : Γ ⊢[PRAAx] le (num 100) r.N) :
    let L := r.frame.r.L
    Γ ⊢[PRAAx] le one r.w.E ⋏ lt r.w.C r.w.E ⋏ le r.w.E (two*r.w.C+one) ⋏
      le ((num 8*L+one)*(two*r.w.E)) ((num 16*L)*(two*r.w.C+one)) := by
  let T := r.frame.T
  let l := two*(two*(two*T))
  have hT : Γ ⊢[PRAAx] le one T := r.width_positive hN
  change Γ ⊢[PRAAx] le one (E T) ⋏ lt (RHContourTubeMarks.C T) (E T) ⋏ le (E T) (two*RHContourTubeMarks.C T+one) ⋏
    le ((num 8*l+one)*(two*E T)) ((num 16*l)*(two*RHContourTubeMarks.C T+one))
  ipra_split! <;> ipra_le! with [hT] using [RHContourTubeMarks.C,E,l]

theorem realReport (hN : Γ ⊢[PRAAx] le (num 100) r.N)
    (late : Γ ⊢[PRAAx] le r.frame.r.split t) :
    let u := r.frame.r
    Γ ⊢[PRAAx] report modulus r.d u.Q r.w.J u.L u.H u.C u.ks (r.realStage t m) := by
  intro u
  have hT := r.width_positive hN
  have ok := OrdinaryInvolutionSelection.select r.frame hT
  have src := r.selected hN
  unfold source at src
  ipra_rcases src as ⟨hm,prime,odd,cop⟩
  have hd := mul_le_mul_left modulus ok.andE₁
  have hQ := le_trans (Common.one_le_mul _ _ hm (le_trans Common.one_le_two prime.andE₁)) hd
  have phase : Γ ⊢[PRAAx] le (phasePrecisionFloor (phaseClock u.C)) (succ u.ks) :=
    le_trans (le_add_left _ _) (le_succ_self _)
  have height : Γ ⊢[PRAAx] le (r.w.J+num 5) (r.w.J+num 12) := by ipra_le!
  unfold report
  ipra_split!
  · exact prime
  · exact odd
  · exact hm
  · exact cop
  · exact hQ
  · exact r.frame.report_positive hT
  · exact hd
  · exact margin_positive modulus u.U u.h
  · exact height
  · exact le_trans late (le_add_right _ _)
  · exact phase
  · exact ok.andE₂.andE₂

#print axioms reportGeometry
#print axioms realReport

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionQueryRule.Request
