import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullVectorGridFold

/-! Choose the evaluated source rows themselves as weights, with no further witness. -/

set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.VectorGrid

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector weighted_vector_at weightedCoordinate coordinateBody
  coordinate_body_at scalarVector scalar_vector_at)
open VectorJet (residue subst_residue fixedColumn fixed_column_at weights weights_at combine)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def readings (A : PTm 3) (J z : PTm 1) : PTm 2 :=
  value (rowB A) (inst1 J (var 1)) (pairT (var 0) (var 1)) (inst1 z (var 1))

theorem readings_at (A : PTm 3) (J z : PTm 1) (i x : PTm n) :
    inst2 (readings A J z) i x = value (rowB A) (inst1 J x) (pairT i x) (inst1 z x) := by
  simp only [readings,inst2,subst_value,subst_inst1,subst_pairT,Syn.subst_var,
    Matrix.cons_val_one,Matrix.cons_val_zero]

theorem sampled_source {Δ : List (Fm PTm 1)} (V : PTm 2) (A : PTm 3) (c l F M J q z : PTm 1)
    (hq : Δ ⊢[PRAAx] le one q) (hl : Δ ⊢[PRAAx] lt l F) :
    Δ ⊢[PRAAx] rem (value (pB (kernel (scaled c l V) A)) J (pairT M (var 0)) z) q ≐
      entry (scalarVector q F c (weightedVector (readings A J z) V q F M (var 0))) l := by
  have hl' : Δ ⊢[PRAAx] lt (inst1 l (var 0)) F := by rw [slot_inst]; exact hl
  have h := source_fold V (readings A J z) A c l F M J q (var 0) z hq hl'
  rw [slot_inst,slot_inst] at h
  refine h ?_
  ipra_enter [_hi]
  rw [readings_at]
  simp only [MinorLift.substitute_slot]
  exact .eqRefl _

#print axioms readings_at
#print axioms sampled_source

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.VectorGrid
