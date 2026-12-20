import IPRADerivations.Foundations.GeneratedModels.TermInduction
import IPRADerivations.Foundations.GeneratedModels.Derivations
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBandScalar
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBandModel

/-! Each local diagonal test may be supplied separately at a model point.
For an off-diagonal row one named witness suffices. The product may
have nonstandard length in both cases. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (bounded)
open LeanProofs.IPRA.Foundations.MaximalContexts (item)

variable {M : PRAModel} {x : M.V}

theorem band_scalar_zero_mem (p J c P T Q : PTm 1)
    (h : ∃ s : PTm 1, lt s Q ∈ theory M x ∧
      (entry (entry T s) (bandAddress p J c P s) ≐ zero) ∈ theory M x) :
    (bandScalar p J c P T Q ≐ zero) ∈ theory M x := by
  obtain ⟨s,hs,hz⟩ := h
  have use := ipra_uses [hs, hz]
  exact of_derivation use (band_scalar_zero p J c P T Q s (item use 0) (item use 1))

theorem band_scalar_one_mem (p J c P T Q : PTm 1)
    (h : ∀ s : PTm 1, lt s Q ∈ theory M x →
      (entry (entry T s) (bandAddress p J c P s) ≐ one) ∈ theory M x) :
    (bandScalar p J c P T Q ≐ one) ∈ theory M x := by
  have hall : bandOnes p J c P T Q ∈ theory M x := by
    unfold bandOnes
    refine bounded M x _ ?_ Q ?_
    · exact trivial
    simp only [Fm.subst_eq,subst_entry,subst_bandAddress,
      Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero,one,PTm.subst_succ,PTm.subst_zero]
    exact h
  exact of_derivation (ipra_uses [hall]) (band_scalar_one p J c P T Q Prf.hyp0)

#print axioms band_scalar_zero_mem
#print axioms band_scalar_one_mem

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
