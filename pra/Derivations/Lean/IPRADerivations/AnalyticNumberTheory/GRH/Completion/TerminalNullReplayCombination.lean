import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.ModelCombinations
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullRowEstimate

/-! At prime-power precision, a surviving combination needs one surviving jet. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (Combination zero_residue)
open Primes (prime)

export LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (sum_reduced_zero sum_vanishes)

abbrev JetCombination (Ω : Set (Fm PTm 1)) (p H d cost W : PTm 1) :=
  Combination Ω (pw p (succ H)) (jetExpansion Ω p H d cost W)

namespace JetCombination

variable {M : PRAModel} {x : M.V} {p H d cost W z : PTm 1}

export LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.Combination (origin congr scale add sum)

theorem jet {Ω : Set (Fm PTm 1)} (h : jetExpansion Ω p H d cost W z) :
    JetCombination Ω p H d cost W z := .generator h

private theorem modulus (hp : prime p ∈ theory M x) (H : PTm 1) :
    le one (pw p (succ H)) ∈ theory M x :=
  of_derivation (ipra_uses [hp]) (pw_one_le (le_trans Common.one_le_two Prf.hyp0.andE₁) _)

theorem vanishes (hp : prime p ∈ theory M x)
    (h : JetCombination (theory M x) p H d cost W z)
    (allZero : ∀ a, jetExpansion (theory M x) p H d cost W a → (a ≐ zero) ∈ theory M x) :
    (rem z (pw p (succ H)) ≐ zero) ∈ theory M x :=
  Combination.vanishes h (modulus hp H) fun a ha => zero_residue _ (allZero a ha)

theorem live_jet (hp : prime p ∈ theory M x)
    (h : JetCombination (theory M x) p H d cost W z)
    (live : (rem z (pw p (succ H)) ≐ zero) ∉ theory M x) :
    ∃ a, jetExpansion (theory M x) p H d cost W a ∧ (a ≐ zero) ∉ theory M x := by
  obtain ⟨a, ha, nz⟩ := Combination.live_generator h (modulus hp H) live
  exact ⟨a, ha, fun e => nz (zero_residue _ e)⟩

#print axioms vanishes
#print axioms live_jet

end JetCombination
end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
