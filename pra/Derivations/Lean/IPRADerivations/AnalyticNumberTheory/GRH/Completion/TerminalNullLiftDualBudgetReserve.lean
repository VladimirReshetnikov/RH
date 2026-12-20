import IPRADerivations.Foundations.GeneratedModels.Derivations
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ScaleCancellation
import IPRADerivations.Foundations.DivisionBounds
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftDualBudgetRows

/-! Raise the degree-only allowance to the entire unused part of the shift for the given charge table. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open TerminalFillingTraceLabelCounts (traceHeightSum)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

theorem increase_scale (P R U b S V r J e f : PTm 1) (G : PTm 2)
    (hp : prime a.p ∈ theory M x) (h : le e f ∈ theory M x)
    (it : scaledRows a (theory M x) P R U b S V r J (pw a.p e) G) :
    scaledRows a (theory M x) P R U b S V r J (pw a.p f) G := by
  intro i hi live degree l hl
  have ctx := ipra_uses [hp, h, it i hi live degree l hl]
  exact of_derivation ctx
    (RationalPrimeDivisibility.integral_raise a.p e f _ Prf.hyp0 Prf.hyp1 Prf.hyp2)

theorem reserve_degree (P R U b S V r J D I w f : PTm 1) (G : PTm 2)
    (hp : prime a.p ∈ theory M x) (hd : le one D ∈ theory M x) (hf : le f w ∈ theory M x) :
    let d := traceHeightSum V r r
    scaledRows a (theory M x) P R U b S V r J (pw a.p (quo d D)) G →
    scaledRows a (theory M x) P R U b S V r J (pw a.p (monus (a.shift D I d w) f)) G := by
  intro d it
  have ctx := ipra_uses [hp, hd, hf]
  have cap := of_derivation ctx
    (Foundations.DivisionBounds.quo_le_scaled_remainder d D (pw a.p a.J) (I*a.cost) w f
      Prf.hyp1 (pw_one_le (le_trans Common.one_le_two Prf.hyp0.andE₁) a.J) Prf.hyp2)
  exact increase_scale a P R U b S V r J _ _ G hp cap it

#print axioms increase_scale
#print axioms reserve_degree

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual
