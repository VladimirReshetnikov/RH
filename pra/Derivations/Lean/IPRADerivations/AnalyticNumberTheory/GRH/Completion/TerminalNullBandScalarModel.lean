import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBandScalar
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBandModel

/-! At a generator each local diagonal test may be supplied separately.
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
open TerminalModelGuard (theory maximal)
open TerminalModelInstances (all_iff)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)

variable {M : PRAModel} {x : M.V}

theorem band_scalar_zero_mem (p J c P T Q : PTm 1)
    (h : ∃ s : PTm 1, lt s Q ∈ theory M x ∧
      (entry (entry T s) (bandAddress p J c P s) ≐ zero) ∈ theory M x) :
    (bandScalar p J c P T Q ≐ zero) ∈ theory M x := by
  obtain ⟨s,hs,hz⟩ := h
  have use := prepend hs (prepend hz (by simp [Uses] : Uses (theory M x) []))
  exact close (maximal M x) use (band_scalar_zero p J c P T Q s (item use 0) (item use 1))

theorem band_scalar_one_mem (g : Generated M x) (p J c P T Q : PTm 1)
    (h : ∀ s : PTm 1, lt s Q ∈ theory M x →
      (entry (entry T s) (bandAddress p J c P s) ≐ one) ∈ theory M x) :
    (bandScalar p J c P T Q ≐ one) ∈ theory M x := by
  have hall : bandOnes p J c P T Q ∈ theory M x := by
    unfold bandOnes
    rw [all_iff g]
    simp only [Fm.subst_imp,Fm.subst_eq,subst_lt,subst_entry,subst_bandAddress,
      Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero,one,PTm.subst_succ,PTm.subst_zero]
    intro s hs
    exact h s hs
  have use := prepend hall (by simp [Uses] : Uses (theory M x) [])
  exact close (maximal M x) use (band_scalar_one p J c P T Q (item use 0))

#print axioms band_scalar_zero_mem
#print axioms band_scalar_one_mem

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
