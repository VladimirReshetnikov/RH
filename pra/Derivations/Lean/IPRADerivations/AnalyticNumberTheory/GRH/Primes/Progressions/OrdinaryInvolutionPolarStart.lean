import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionPolarPath
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionMarginBudget

/-! Apply clearance at the initial centre using just the first
determinant margin. This opens the real polynomial comparison before
the induction has produced any later margins. -/

set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 4000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionQueryRule.Request

open_ipra exports
open MarginStepInduction (all_below_of_sum marginAt violation_of_margin)
open OrdinaryInvolutionLogEulerRows (modulus)
open PoleSumChart (polarApart)
open RHContourChartPoles (pole)
open RHContourRealCentre (centres denominator point point_at)
open RHContourRealCorrectedRules (clearance clearance_at)
open RHContourRealMeshApart (numProgram denProgram)
open WeightedContourRH (chartOrigin)

variable {Γ : List (Fm PTm 1)}

private theorem clearance_zero (rb r R S : PTm 1) (ctr f a b : PTm 2) (T F : PTm 1)
    (far : Γ ⊢[PRAAx] clearance rb r R S ctr f a b T (var 0) F)
    (first : Γ ⊢[PRAAx] marginAt f a b zero (var 0)) :
    Γ ⊢[PRAAx] polarApart rb r R S (inst2 ctr zero (var 0)) one F := by
  have margin := all_below_of_sum f a b zero (var 0)
    ((sum_singleton _ _).eqTrans (violation_of_margin _ _ _ _ _ first))
  have zeroHere := clearance_at rb r R S ctr f a b T (var 0) F zero far (zero_le _) margin
  simpa only [readDatum] using zeroHere

theorem start_polar (r : Request) (W H t m F D₀ Gn B₀ Ek₀ : PTm 1)
    (path : Γ ⊢[PRAAx] r.geometricRules W H t m F one D₀ Gn B₀ Ek₀)
    (first : Γ ⊢[PRAAx] r.marginStart W t m D₀ Gn H B₀ Ek₀) :
    Γ ⊢[PRAAx] polarApart (pole r.w.J r.w.C r.w.E) (chartOrigin r.w.J)
      (r.realRegular t m) (r.realTwisted t m) (point r.w.J W r.w.E H zero) one F := by
  let S := denominator W r.w.E H
  have start := clearance_zero (pole r.w.J r.w.C r.w.E) (chartOrigin r.w.J)
    (r.realRegular t m) (r.realTwisted t m) (centres r.w.J W r.w.E H) (r.realDeterminant W H t m)
    (numProgram modulus r.w.J one D₀ Gn B₀ Ek₀ S) (denProgram D₀ Ek₀ S) (r.duration W H) F
    path.andE₁ first
  simpa only [point_at,readDatum] using start

#print axioms start_polar

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionQueryRule.Request
