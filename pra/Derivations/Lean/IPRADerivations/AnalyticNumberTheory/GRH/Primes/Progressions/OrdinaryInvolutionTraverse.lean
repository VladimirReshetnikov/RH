import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionActualJoint
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionPathCosts
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionPolarStart
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionRealRules

/-! Run the real continuation with a fixed mesh and the corresponding
determinant margin. The opening only uses separation at the first
centre. Separation at the last centre follows from the induction. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.Path

open_ipra
open LeanProofs.IPRA.Analysis
open OrdinaryInvolutionLogEulerRows (modulus)
open OrdinaryInvolutionQueryRule (Request)
open PoleSumChart (polarApart)
open RationalGaussianEmbedding (axis)
open RHContourChartPoles (pole)
open RHContourRealCentre (point denominator)
open RHContourRealEndValue (allowance)
open RHContourRealMeshApart (numProgram denProgram)
open RHContourRealMeshPayment (Ek)
open RHContourRealRegularTerminal (amount)
open RHContourTailMargin (tailCoefficient)
open TubeMarksNodes (factorsApart)
open WeightedContourRH (chartOrigin)
open WeightedContourTables (chartOne)

variable {Γ : List (Fm PTm 1)} (r : Request)

def regularCap (D₀ Gn : PTm 1) := amount modulus r.w.J D₀ Gn (num 3)

theorem traverse (W h c P t m I C B F M A0 AR D₀ Gn Z : PTm 1) (rest : Fm PTm 1)
    (hN : Γ ⊢[PRAAx] le (num 100) r.N)
    (bar : r.K = tailCoefficient)
    (hK : Γ ⊢[PRAAx] axis r.K) (hκ : Γ ⊢[PRAAx] axis r.κ)
    (paid : Γ ⊢[PRAAx] guards r C W h t F D₀ Gn)
    (size : Γ ⊢[PRAAx] le (allowance F M (regularCap r D₀ Gn) r.frame.r.cap C) Z) :
    let D := h*succ Gn
    let G := r.correctedProgram W D c P t m I
    let R := r.realRegular t m
    let S := r.realTwisted t m
    let o := chartOrigin r.w.J
    let grid := r.longGrid (r.initialLength W D c P)
    (Γ ⊢[PRAAx] le (r.finalFloor W D c) P ⋏ le (r.kernelFloor W D c P) r.p) →
    ((Γ ⊢[PRAAx] polarApart (pole r.w.J r.w.C r.w.E) o R S (point r.w.J W r.w.E D zero) one F) →
      (Γ ⊢[PRAAx] r.observed W D c P G zero (r.initialDigits W D c P) ⋏
        r.correctedGuards W D c P t m I C B F M A0 AR ⋏
        factorsApart R (chartOne o) one F ⋏ factorsApart S (chartOne o) one F ⋏ rest)) →
    (Γ ⊢[PRAAx] r.terminalTest W D c P grid G Z) := by
  intro D G R S o grid clocks start
  let B₀ := RHContourRealMeshPayment.B modulus r.w.J D₀ Gn
  let Ek₀ := Ek modulus r.w.J D₀ Gn
  let τ := W*r.w.E*h
  let den := denominator W r.w.E D
  unfold guards at paid
  ipra_rcases paid as ⟨hW,late,base,fine,meshStage,rightStage,space,twist,origin,wide,hpad,hAnchor,budget⟩
  have w := le_trans Common.one_le_two hW
  ipra_rcases r.margin_budget W t m h D₀ Gn hN w base fine meshStage rightStage as
    ⟨hd,_,mesh,_,first⟩
  have path := r.polar_path W D t m F one D₀ Gn B₀ Ek₀ τ (num 3)
    hN late w hd space twist origin wide mesh
  ipra_rcases start (r.start_polar W D t m F D₀ Gn B₀ Ek₀ path first) as ⟨obs,fixed,hr,hs,_⟩
  have step := r.real_rules W h c P t m I C B F M A0 AR D₀ Gn hN w late base fine
    meshStage rightStage space twist origin wide bar hκ hpad hAnchor budget fixed
  exact Parameters.runWithMargin r W D c P t m I C B F M A0 AR (regularCap r D₀ Gn)
    r.frame.r.cap Z (r.realDeterminant W D t m) (numProgram modulus r.w.J one D₀ Gn B₀ Ek₀ den)
    (denProgram D₀ Ek₀ den) hN hK hκ clocks.andE₁ clocks.andE₂ w hd size first obs fixed hr hs
    step.andE₁ (r.terminal_data W D t m F one D₀ Gn B₀ Ek₀ τ (num 3)
      hN late w hd space twist origin wide mesh)

#print axioms traverse

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.Path
