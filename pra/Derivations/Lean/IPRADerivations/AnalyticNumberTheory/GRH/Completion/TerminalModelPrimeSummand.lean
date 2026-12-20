import IPRADerivations.Foundations.GeneratedModels.Summands
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalModelPrimeExceptions

/-! Nonzero summands in the prime contribution estimates. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalModelPrimes

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory)
export LeanProofs.IPRA.Foundations.GeneratedModels (factors parts read_at)

variable {M : PRAModel} {x : M.V}

-- Keep the generator argument for callers of the original rule.
set_option linter.unusedVariables false in
theorem summand (gen : Generated M x) (f : PTm 2) (N y : PTm 1)
    (h : (ap2 (sumF f) N y ≐ zero) ∉ theory M x) :
    ∃ i : PTm 1, lt i N ∈ theory M x ∧ (inst2 f i y ≐ zero) ∉ theory M x :=
  Foundations.GeneratedModels.summand f N y h

#print axioms summand

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalModelPrimes
