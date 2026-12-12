import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionRealReport

/-! Terminal data from the selected report and the determinant
margins accumulated by the joint induction. The two root sums
have bounds independent of both split stages. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionQueryRule.Request

open_ipra
open LeanProofs.IPRA.Analysis
open MarginStepInduction (allBelow)
open OrdinaryInvolutionLogEulerRows (modulus)
open RHContourRealCentre (centres denominator point_at position)
open RHContourRealMeshApart (det numProgram denProgram guards mesh vertex)
open RHContourRealRegularTerminal (amount)
open RHContourRealReportTerminal (polar)
open TwistThetaReportClearance (scale)
open VerticalSchemaApart (sepDen)

variable {Γ : List (Fm PTm 1)} (r : Request) (W D t m : PTm 1)

def realDeterminant := det modulus r.w.J (r.realStage t m) (r.realPrincipal t m)
  (centres r.w.J W r.w.E D)

theorem terminal_data (F a D₀ Gn B Ek τ U : PTm 1)
    (hN : Γ ⊢[PRAAx] le (num 100) r.N)
    (late : Γ ⊢[PRAAx] le r.frame.r.split t)
    (hW : Γ ⊢[PRAAx] le one W) (hD : Γ ⊢[PRAAx] le one D)
    (room : Γ ⊢[PRAAx] le (two*scale modulus r.d r.w.J r.frame.r.C) W)
    (twist : Γ ⊢[PRAAx] le (two*scale modulus r.d r.w.J r.frame.r.C) F)
    (origin : Γ ⊢[PRAAx] le (two*r.w.E) F)
    (wide : Γ ⊢[PRAAx] le (sepDen modulus r.w.J D₀ Gn U) F) :
    let k := r.realStage t m
    let kp := r.realPrincipal t m
    let S := denominator W r.w.E D
    let T := r.duration W D
    (Γ ⊢[PRAAx] guards modulus r.w.J k kp a D₀ Gn B Ek S (var 0) T τ U) →
    (Γ ⊢[PRAAx] allBelow (r.realDeterminant W D t m)
      (numProgram modulus r.w.J a D₀ Gn B Ek S) (denProgram D₀ Ek S) T (var 0)) →
    (Γ ⊢[PRAAx] r.terminalData W D t m F (amount modulus r.w.J D₀ Gn U) r.frame.r.cap) := by
  intro k kp S T ready below
  let ctr := centres r.w.J W r.w.E D
  have report := r.realReport t m hN late
  have geom := r.reportGeometry hN
  ipra_rcases geom as ⟨hE,hC,half,cut⟩
  have left := le_of_lt hC
  have short : Γ ⊢[PRAAx] le (sepDen (inst1 modulus (var 0)) (inst1 r.w.J (var 0))
      (inst1 D₀ (var 0)) (inst1 Gn (var 0)) U) F := by
    simp only [readDatum]
    exact wide
  have far := mesh modulus r.w.J k kp a D₀ Gn B Ek S ctr (var 0) T τ U F T T ready short
    (le_refl _) (le_refl _) (by
      simp only [ctr,point_at,readDatum]
      exact vertex _ _ _ _ _ _ hW hE hD left half (le_refl _)) below
  have regular := RHContourRealRegularTerminal.terminal modulus r.w.J k kp a D₀ Gn B Ek S ctr
    (var 0) T τ U ready (by
      simp only [ctr,point_at,readDatum]
      exact position _ _ _ _ _ _ hW hE hD left half (le_refl _)) below
  simp only [ctr,point_at,readDatum] at far regular
  have twisted := RHContourRealReportTerminal.terminal _ _ _ _ _ _ _ _ _ W r.w.C r.w.E D
    report hW hE hD left cut
  exact .andI (polar _ _ _ _ _ _ _ _ _ W r.w.C r.w.E D T F _ report hW hE hD left cut
    (le_refl _) room twist origin far)
    (.andI (RHContourRealTerminalGap.terminal _ _ _ _ _ _ hW hE hD hC origin)
      (.andI regular twisted.andE₂))

#print axioms terminal_data

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionQueryRule.Request
