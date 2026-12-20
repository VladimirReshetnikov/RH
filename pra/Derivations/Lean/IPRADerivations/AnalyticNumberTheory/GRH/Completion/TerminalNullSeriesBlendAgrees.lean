import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesBlendReduce
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesBlendWidth

/-! Only the original slots, up to their own lengths, must agree
with the template. Shorter samples are handled automatically. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation Generated all_iff)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)

namespace FamilyNetwork
variable {M : PRAModel} {x : M.V}

/-- Check the template agreement of a sample matrix one entry at a time. -/
theorem matrix_agrees_of_cells (g : Generated M x) (f : PTm 3) (p R D r H t B : PTm 1)
    (cell : ∀ i j : PTm 1, lt i r ∈ theory M x → lt j H ∈ theory M x →
      agreesWith p R D (inst3 f i j t) (entry B j) ∈ theory M x) :
    matrixAgrees f p R D r H t B ∈ theory M x := by
  unfold matrixAgrees
  rw [all_iff g]
  simp only [Fm.subst_imp,subst_lt,subst_columnAgrees,subst_entry,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
  intro j hj
  change columnAgrees f p R D r t j (entry B j) ∈ theory M x
  unfold columnAgrees
  rw [all_iff g]
  simp only [Fm.subst_imp,subst_lt,subst_agreesWith,subst_inst3,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
  exact fun i hi => cell i j hi hj

theorem sample_agreement (g : Generated M x) (W V T : PTm 2) (p R D r H t B : PTm 1)
    (aligned : ∀ i j : PTm 1, lt i r ∈ theory M x → lt j (inst2 T i t) ∈ theory M x →
      (blendFactor p R D (entry (inst2 V i t) j) ≐ blendFactor p R D (entry B j)) ∈ theory M x) :
    matrixAgrees (sampleMatrix W V T) p R D r H t B ∈ theory M x := by
  refine matrix_agrees_of_cells g _ _ _ _ _ _ _ _ ?_
  intro i j hi _
  rw [sample_matrix_at]
  have h : (lt j (inst2 T i t) ⟶
      blendFactor p R D (entry (inst2 V i t) j) ≐ blendFactor p R D (entry B j)) ∈ theory M x :=
    aligned i j hi
  exact of_derivation (ipra_uses [h])
    (sample_agrees p R D (inst2 W i t) (inst2 V i t) (inst2 T i t) j (entry B j) Prf.hyp0)

#print axioms matrix_agrees_of_cells
#print axioms sample_agreement

end FamilyNetwork

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
