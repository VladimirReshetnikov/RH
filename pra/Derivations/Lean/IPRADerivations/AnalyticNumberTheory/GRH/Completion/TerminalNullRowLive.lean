import IPRADerivations.Foundations.GeneratedModels.Derivations
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullRowResidue

/-! A nonzero coordinate of any weighted vector in a generated model has a single live contribution at the same precision. Its index is allowed to depend on the model. -/

set_option autoImplicit false
set_option maxHeartbeats 1720000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (of_derivation)
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open TerminalModelGuard (theory)
open TerminalModelInstances (all_iff)
open TerminalModelNumerals (Generated)
open TerminalRateAccount (item)
open HeckeColengthResidueSums (weightedVector)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V}

theorem live_contribution (g : Generated M x) (w f : PTm 2) (q F N y l : PTm 1)
    (hq : le one q ∈ theory M x) (hl : lt l F ∈ theory M x)
    (live : (entry (weightedVector w f q F N y) l ≐ zero) ∉ theory M x) :
    ∃ j : PTm 1, lt j N ∈ theory M x ∧ (weightedContribution w f q y l j ≐ zero) ∉ theory M x := by
  by_contra! none
  have allZero : Fm.all (lt (var 0) (Syn.shift N) ⟶
      weightedContribution w f (Syn.shift q) (Syn.shift y) (Syn.shift l) (var 0) ≐ zero) ∈ theory M x := by
    rw [all_iff g]
    simp only [Fm.subst_imp,Fm.subst_eq,subst_lt,subst_weightedContribution,PTm.subst_zero,
      Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
    exact none
  have use := ipra_uses [hq, hl, allZero]
  exact live (of_derivation use (weighted_zero w f q F N y l
    (item use 0) (item use 1) (item use 2)))

#print axioms live_contribution

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
