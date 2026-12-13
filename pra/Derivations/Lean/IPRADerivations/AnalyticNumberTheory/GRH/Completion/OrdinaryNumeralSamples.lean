import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryModelSamples
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalModelNumerals

/-! Split the sample problem at generators into standard inputs
and nonstandard generators. At a standard input the entire theory
agrees, so every condition on the calibrated sample transfers. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalModelNumerals

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (naturalTerms)
open OrdinaryInvolutionBounded (ordinary)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open RHEndpointUnit (cutoff)
open TerminalLatticeSample (Calibrated)
open TerminalModelGuard (theory)

def numeralSamples (y : PTm 1) : Prop :=
  let r := (ordinary y).actual cutoff y
  ∀ k : ℕ, naturalTerms.Holds (r.cofinalGuard r.tailOrder) ![k] →
    Nonempty (Calibrated r.movingInputs (movingOrder r.tailOrder) (numeralTheory k))

def nonstandardSamples (y : PTm 1) : Prop :=
  let r := (ordinary y).actual cutoff y
  ∀ (M : PRAModel) (x : M.V), Generated M x → M.Nonstandard x →
    M.tm.Holds (r.cofinalGuard r.tailOrder) ![x] →
    Nonempty (Calibrated r.movingInputs (movingOrder r.tailOrder) (theory M x))

def generatedSamples (y : PTm 1) : Prop :=
  let r := (ordinary y).actual cutoff y
  ∀ (M : PRAModel) (x : M.V), Generated M x →
    M.tm.Holds (r.cofinalGuard r.tailOrder) ![x] →
    Nonempty (Calibrated r.movingInputs (movingOrder r.tailOrder) (theory M x))

theorem generated_of_cases (y : PTm 1) (std : numeralSamples y)
    (non : nonstandardSamples y) : generatedSamples y := by
  intro M x gen guard
  rcases M.standard_or_nonstandard x with ⟨k,hk⟩ | hn
  · let r := (ordinary y).actual cutoff y
    have e := theory_of_generated M x k gen hk
    change r.cofinalGuard r.tailOrder ∈ theory M x at guard
    rw [e] at guard ⊢
    exact std k guard
  · exact non M x gen hn guard

#print axioms generated_of_cases

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalModelNumerals
