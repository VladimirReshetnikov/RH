import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionCorrected
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionObservedSchedule
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealJointStep

/-! Run the joint induction on the corrected model. In particular
the last clearance can use the last determinant margin produced by
this very induction. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionQueryRule.Request

open_ipra
open LeanProofs.IPRA.Analysis
open FinitePolePilotChain (disk_cap_at)
open GaussianRationalHorner (evaluate qzero)
open GaussianRationalMetric (bounded)
open GaussianPositiveRealArithmetic (positiveTerms)
open MarginStepInduction (marginAt allBelow)
open OrdinaryInvolutionLogEulerRows (modulus)
open PoleSumChart (polarApart)
open RHContourChartPoles (pole)
open RHContourCorrectionProgram (radius)
open RHContourRealBound (unsaturated)
open RHContourRealCentre (centres direction point point_at)
open RHContourRealClocks (largest)
open RHContourRealJointStep (rules run)
open RHContourRealPath (scale)
open RHContourRealShares (signs natural_factor)
open RationalGaussianEmbedding (axis)
open SignedGammaWindowSelection.Grid (scalarAt)
open WeightedContourRH (chartOrigin)

variable {Γ : List (Fm PTm 1)} (r : Request) (W D c P t m I : PTm 1)

theorem runAtCentre (U : PTm 1) (det a b : PTm 2)
    (hN : Γ ⊢[PRAAx] le (num 100) r.N)
    (hK : Γ ⊢[PRAAx] axis r.K) (hκ : Γ ⊢[PRAAx] axis r.κ)
    (hw : Γ ⊢[PRAAx] le one W) (hd : Γ ⊢[PRAAx] le one D)
    (hP : Γ ⊢[PRAAx] le (r.finalFloor W D c) P)
    (hk : Γ ⊢[PRAAx] le (r.kernelFloor W D c P) r.p)
    (base : Γ ⊢[PRAAx] r.observed W D c P (r.correctedProgram W D c P t m I) zero
      (r.initialDigits W D c P))
    (margin : Γ ⊢[PRAAx] marginAt det a b zero (var 0)) :
    let h := r.realGrid W D c P
    let g := r.longGrid (r.initialLength W D c P)
    let T := r.duration W D
    let G := r.correctedProgram W D c P t m I
    (Γ ⊢[PRAAx] rules h (r.majorant g) c G det a b T P (var 0)) →
    ((Γ ⊢[PRAAx] allBelow det a b T (var 0)) →
      (Γ ⊢[PRAAx] finalValue G T P U)) →
    (Γ ⊢[PRAAx] r.terminalTest W D c P g G U) := by
  intro h g T G localStep finish
  let v := scalarAt r.grid.gridClock x
  have bounds := r.rule.geometry r.N r.y hN
  have hE : Γ ⊢[PRAAx] le one r.w.E := bounds.andE₁
  have route := RHContourRealProgram.route W r.w.E D c T P v r.p r.w.C hw hE hd bounds.andE₂.andE₂.andE₁
  have budget := RHContourRealProgram.funded W r.w.E D c T P v r.p hw hE hd hP hk
  have pos : Γ ⊢[PRAAx] positiveTerms (r.majorant g) (largest h c T P (var 0)) (var 0) := by
    rw [majorant,RHContourRealIndex.positive]
    exact signs g _ x r.p r.w.C r.w.E r.K r.κ r.w.f hK hκ
      (natural_factor (GeneratedExponentTables.count modulus))
  have result := run h (r.majorant g) c G det a b T P (var 0) budget
    (unsaturated h _ _ _ _ _ route) pos base margin localStep
  exact .andI (finish result.andE₂) result.andE₁

theorem runCorrected (A B F M A0 AR : PTm 1) (det a b : PTm 2)
    (hN : Γ ⊢[PRAAx] le (num 100) r.N)
    (hK : Γ ⊢[PRAAx] axis r.K) (hκ : Γ ⊢[PRAAx] axis r.κ)
    (hw : Γ ⊢[PRAAx] le one W) (hd : Γ ⊢[PRAAx] le one D)
    (hP : Γ ⊢[PRAAx] le (r.finalFloor W D c) P)
    (hk : Γ ⊢[PRAAx] le (r.kernelFloor W D c P) r.p)
    (base : Γ ⊢[PRAAx] r.observed W D c P (r.correctedProgram W D c P t m I) zero
      (r.initialDigits W D c P))
    (fixed : Γ ⊢[PRAAx] r.correctedGuards W D c P t m I A B F M A0 AR)
    (margin : Γ ⊢[PRAAx] marginAt det a b zero (var 0)) :
    let h := r.realGrid W D c P
    let g := r.longGrid (r.initialLength W D c P)
    let T := r.duration W D
    let G := r.correctedProgram W D c P t m I
    (Γ ⊢[PRAAx] rules h (r.majorant g) c G det a b T P (var 0)) →
    ((Γ ⊢[PRAAx] allBelow det a b T (var 0)) →
      (Γ ⊢[PRAAx] polarApart (pole r.w.J r.w.C r.w.E) (chartOrigin r.w.J)
        (r.realRegular t m) (r.realTwisted t m) (point r.w.J W r.w.E D T) one F)) →
    (Γ ⊢[PRAAx] r.terminalTest W D c P g G (radius B A)) := by
  intro h g T G localStep clearance
  refine r.runAtCentre W D c P t m I (radius B A) det a b hN hK hκ hw hd hP hk base
    margin localStep ?_
  intro paid
  have last := RHContourCorrectionPath.last r.K (pole r.w.J r.w.C r.w.E) r.w.f
    (chartOrigin r.w.J) (r.realRegular t m) (r.realTwisted t m) (direction W r.w.E D)
    (r.correctionTable W D c P I) (r.initialDegree W D c P) (centres r.w.J W r.w.E D)
    h c T P (var 0) A B F M (scale W r.w.E D) A0 AR fixed
    (by simp only [point_at,readDatum]; exact clearance paid)
  ipra_rcases last as ⟨len,can,cap⟩
  exact .andI len (.andI can (disk_cap_at _ _ _ _ _ qzero cap (by ipra_bound_arith)))

#print axioms runAtCentre
#print axioms runCorrected

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionQueryRule.Request
