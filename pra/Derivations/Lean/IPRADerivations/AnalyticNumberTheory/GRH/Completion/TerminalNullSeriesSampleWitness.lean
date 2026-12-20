import IPRADerivations.Foundations.GeneratedModels.TermInduction
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesSampleAgreement

/-! A surviving combined scalar must have a source carrying the
specified fraction, even if most of the samples have empty records. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (bounded)
open GaussianRationalFubini (column_entry)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)

namespace FamilyNetwork
variable {M : PRAModel} {x : M.V}

theorem fixed_width (H i : PTm 1) : inst2 (Syn.shift H) i (var 0) = H :=
  sample_read_shift H i

def sharedSamples (Ω : Set (Fm PTm 1)) (V : PTm 2) (L H B : PTm 1) : Prop :=
  ∀ i s : PTm 1, lt i L ∈ Ω → lt s H ∈ Ω →
    sharedOrEmpty (entry (inst2 V i (var 0)) s) (entry B s) ∈ Ω

theorem shared_witness (W V : PTm 2) (L H B s : PTm 1)
    (same : sharedSamples (theory M x) V L H B)
    (hs : lt s H ∈ theory M x)
    (nz : neg (columnScalar (sampleMatrix W V (Syn.shift H)) L (var 0) s ≐ scalarZero) ∈ theory M x) :
    ∃ i : PTm 1, lt i L ∈ theory M x ∧
      (recordKey (entry (inst2 V i (var 0)) s) ≐ entry B s) ∈ theory M x := by
  by_contra none
  let f := sampleMatrix W V (Syn.shift H)
  let u : PTm 1 := var 0
  let F := GaussianRationalFubini.columnBody (scalarMatrix f)
  have h : Fm.all (lt (var 0) (Syn.shift L) ⟶
      inst2 F (var 0) (Syn.shift (pairT s u)) ≐ scalarZero) ∈ theory M x := by
    refine bounded M x _ ?_ L ?_
    · exact trivial
    simp only [Fm.subst_eq,subst_inst2,subst_scalarZero,Syn.subst_inst_shift,
      Syn.subst_var,Syn.inst_zero]
    intro i hi
    have z : (entry (inst2 V i u) s ≐ emptyPack) ∈ theory M x := by
      rcases same i s hi hs with zero|key
      · exact zero
      exact False.elim (none ⟨i,hi,key⟩)
    change (inst2 F i (pairT s u) ≐ scalarZero) ∈ theory M x
    refine of_derivation (ipra_uses [hs, z]) ((column_entry (scalarMatrix f) i s u).eqTrans ?_)
    unfold f u
    rw [scalar_matrix_at,sample_matrix_at,fixed_width]
    exact shared_zero _ _ _ _ Prf.hyp0 Prf.hyp1
  exact nz (of_derivation (ipra_uses [h]) (TerminalJetChain.sum_of_zero F L (pairT s u) Prf.hyp0))

theorem shared_matrix (W V : PTm 2) (p R D L H B : PTm 1)
    (same : sharedSamples (theory M x) V L H B) :
    matrixAgrees (sampleMatrix W V (Syn.shift H)) p R D L H (var 0) B ∈ theory M x := by
  refine matrix_agrees_of_cells _ _ _ _ _ _ _ _ ?_
  intro i s hi hs
  rw [sample_matrix_at,fixed_width]
  exact of_derivation (ipra_uses [hs, same i s hi hs])
    (shared_agrees p R D (inst2 W i (var 0)) (inst2 V i (var 0)) H s (entry B s) Prf.hyp0 Prf.hyp1)

#print axioms shared_matrix
#print axioms fixed_width
#print axioms shared_witness

end FamilyNetwork

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
