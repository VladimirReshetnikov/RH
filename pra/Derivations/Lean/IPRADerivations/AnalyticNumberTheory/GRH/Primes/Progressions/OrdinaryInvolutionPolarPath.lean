import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionTerminalData
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealPolarPath

/-! The ordinary request supplies the local geometric rules for every
real centre. Only determinant margins already available at the centre
are used in establishing the corresponding clearance. -/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 4800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionQueryRule.Request

open_ipra
open LeanProofs.IPRA.Analysis
open OrdinaryInvolutionLogEulerRows (modulus)
open RHContourChartPoles (pole)
open RHContourRealCentre (centres denominator direction)
open RHContourRealCorrectedRules (clearance shifts)
open RHContourRealMeshApart (numProgram denProgram guards)
open RHContourRealPolarPath (ready)
open TwistThetaReportClearance (scale)
open VerticalSchemaApart (sepDen)
open WeightedContourRH (chartOrigin)

variable {Γ : List (Fm PTm 1)} (r : Request) (W D t m : PTm 1)

def geometricRules (F a D₀ Gn B Ek : PTm 1) :=
  let S := denominator W r.w.E D
  let T := r.duration W D
  let ctr := centres r.w.J W r.w.E D
  clearance (pole r.w.J r.w.C r.w.E) (chartOrigin r.w.J)
    (r.realRegular t m) (r.realTwisted t m) ctr (r.realDeterminant W D t m)
    (numProgram modulus r.w.J a D₀ Gn B Ek S) (denProgram D₀ Ek S) T (var 0) F ⋏
  shifts (direction W r.w.E D) ctr T (var 0)

theorem polar_path (F a D₀ Gn B Ek τ U : PTm 1)
    (hN : Γ ⊢[PRAAx] le (num 100) r.N)
    (late : Γ ⊢[PRAAx] le r.frame.r.split t)
    (hW : Γ ⊢[PRAAx] le one W) (hD : Γ ⊢[PRAAx] le one D)
    (room : Γ ⊢[PRAAx] le (two*scale modulus r.d r.w.J r.frame.r.C) W)
    (twist : Γ ⊢[PRAAx] le (two*scale modulus r.d r.w.J r.frame.r.C) F)
    (origin : Γ ⊢[PRAAx] le (two*r.w.E) F)
    (wide : Γ ⊢[PRAAx] le (sepDen modulus r.w.J D₀ Gn U) F)
    (margin : Γ ⊢[PRAAx] guards modulus r.w.J (r.realStage t m) (r.realPrincipal t m)
      a D₀ Gn B Ek (denominator W r.w.E D) (var 0) (r.duration W D) τ U) :
    Γ ⊢[PRAAx] r.geometricRules W D t m F a D₀ Gn B Ek := by
  let u := r.frame.r
  have report := r.realReport t m hN late
  have geom := r.reportGeometry hN
  ipra_rcases geom as ⟨hE,hC,half,cut⟩
  have paid : Γ ⊢[PRAAx] ready r.w.J W r.w.C r.w.E D modulus r.d (r.realStage t m)
      (r.realPrincipal t m) a D₀ Gn B Ek (var 0) u.Q u.L u.H u.C u.ks τ U F := by
    simp only [ready,RHContourRealPolarPath.duration,readDatum]
    exact .andI hW (.andI hE (.andI hD (.andI (le_of_lt hC) (.andI half (.andI cut
      (.andI room (.andI twist (.andI origin (.andI wide (.andI report margin))))))))))
  have far := RHContourRealPolarPath.clearance _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ paid
  have move := RHContourRealPolarPath.shifts (Γ := Γ) r.w.J W r.w.C r.w.E D (var 0)
  simp only [RHContourRealPolarPath.duration,readDatum] at far move
  exact .andI far (move hW hE hD (le_of_lt hC))

#print axioms polar_path

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionQueryRule.Request
