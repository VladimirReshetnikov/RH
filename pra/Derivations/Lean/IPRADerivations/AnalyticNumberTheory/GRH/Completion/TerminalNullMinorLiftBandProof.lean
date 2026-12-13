import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorLiftBand

/-! The table comparison also holds under an arbitrary proof context.
It is a substitution identity and does not need the generated-model assumption. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorLift

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem substitute_slot (z : PTm 1) : inst1 z (var 1 : PTm 2) = Syn.shift z := by
  unfold inst1 Syn.shift
  congr 1
  funext i
  fin_cases i
  rfl

theorem band_identity {Δ : List (Fm PTm 1)} (a : FamilyNetwork 1) (H v : PTm 1) :
    Δ ⊢[PRAAx] bandProduct a.p a.degree a.S H (vectors a H v) a.Q ≐ a.retainedProduct H v := by
  apply HeckeColengthResidueAlgebra.product_fold_congr_bounded bandEntry (a.retainedBody H v)
  unfold vectors
  ipra_enter [hs] using [subst_table]
  simp only [bandEntry,FamilyNetwork.retainedBody,inst2,subst_entry,subst_retainedCell,subst_inst1,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  simp only [substitute_slot,Syn.shift]
  exact table_at _ _ _ _ _ _ _ _ _ _ hs

#print axioms substitute_slot
#print axioms band_identity

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorLift
