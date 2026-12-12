import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionRealReport
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionCorrectedRun
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealEndCorrection

/-! Apply the endpoint root estimates to the corrected ordinary
germ. Only its value at zero enters the final real allowance. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 4600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionQueryRule.Request

open_ipra
open LeanProofs.IPRA.Analysis
open FarRightLinks (natural_reciprocal_bound)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (canonical)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (bounded qsub)
open GaussianRationalReciprocal (reciprocal)
open GaussianRationalRootLogDerivative (rootSum)
open PoleSumChart (polarApart)
open PrimeRemainderDyadicLaplaceQuadrature (Grid)
open OrdinaryInvolutionLogEulerRows (modulus)
open RHContourChartPoles (pole)
open RHContourRealCentre (centres direction point_at position)
open RHContourRealEndValue (allowance corrected)
open RHContourRealPath (scale)
open TubeMarksNodes (factorsApart)
open WeightedContourRH (chartOrigin)
open WeightedContourTables (chartOne)

variable {Γ : List (Fm PTm 1)} (r : Request) (W D c P t m I : PTm 1)

private theorem readValue (K rb f r0 R S μ Q d : PTm 1) (ctr : PTm 2)
    (g : Grid) (c T P A B F M D A0 AR U V z : PTm 1)
    (eq : inst2 ctr T (var 0 : PTm 1) = z)
    (fixed : Γ ⊢[PRAAx] RHContourCorrectionPath.guards K f r0 R S μ Q d g c T P (var 0) A B F M D A0 AR)
    (hf : Γ ⊢[PRAAx] bounded (reciprocal f) one one)
    (hR : Γ ⊢[PRAAx] factorsApart R (chartOne r0) one F)
    (hS : Γ ⊢[PRAAx] factorsApart S (chartOne r0) one F)
    (center : Γ ⊢[PRAAx] canonical z)
    (data : Γ ⊢[PRAAx] polarApart rb r0 R S z one F ⋏ lower (qsub z (chartOne r0)) one F ⋏
      bounded (rootSum R (length R) z) U one ⋏ bounded (rootSum S (length S) z) V one) :
    Γ ⊢[PRAAx] finalValue (RHContourCorrectionPath.program K rb f r0 R S μ Q d ctr) T P
      (allowance F M U V A) := by
  have last := corrected K rb f r0 R S μ Q d ctr g c T P (var 0) A B F M D A0 AR U V fixed
  simp only [eq,readDatum] at last
  ipra_rcases data as ⟨far,h1,hu,hv⟩
  exact last hf hR hS center far h1 hu hv

theorem terminal_value (A B F M A0 AR U V : PTm 1)
    (hN : Γ ⊢[PRAAx] le (num 100) r.N)
    (hw : Γ ⊢[PRAAx] le one W) (hd : Γ ⊢[PRAAx] le one D)
    (fixed : Γ ⊢[PRAAx] r.correctedGuards W D c P t m I A B F M A0 AR)
    (hR : Γ ⊢[PRAAx] factorsApart (r.realRegular t m) (chartOne (chartOrigin r.w.J)) one F)
    (hS : Γ ⊢[PRAAx] factorsApart (r.realTwisted t m) (chartOne (chartOrigin r.w.J)) one F)
    (data : Γ ⊢[PRAAx] r.terminalData W D t m F U V) :
    Γ ⊢[PRAAx] finalValue (r.correctedProgram W D c P t m I) (r.duration W D) P
      (allowance F M U V A) := by
  ipra_rcases r.reportGeometry hN as ⟨hE,left,half,_⟩
  have center := (position r.w.J W r.w.C r.w.E D _ hw hE hd (le_of_lt left) half (le_refl _)).andE₁
  exact readValue r.K (pole r.w.J r.w.C r.w.E) r.w.f (chartOrigin r.w.J)
    (r.realRegular t m) (r.realTwisted t m) (direction W r.w.E D)
    (r.correctionTable W D c P I) (r.initialDegree W D c P) (centres r.w.J W r.w.E D)
    (r.realGrid W D c P) c (r.duration W D) P A B F M (scale W r.w.E D) A0 AR U V
    (RHContourRealCentre.point r.w.J W r.w.E D (r.duration W D)) (by simp only [point_at,readDatum])
    fixed (natural_reciprocal_bound (GeneratedExponentTables.count modulus)) hR hS center data

#print axioms terminal_value

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionQueryRule.Request
