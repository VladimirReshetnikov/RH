import IPRADerivations.Core.ShiftInstantiation
import IPRADerivations.Foundations.GeneratedModels.Derivations
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorLiftCoordinate

/-! Read the actual product of retained vectors as a product over the
site table used by the coordinate projection theorem. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorLift

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)

export LeanProofs.IPRA.Instantiation (substitute_slot)

variable (a : FamilyNetwork 1)

def vectors (H v : PTm 1) :=
  table a.p a.degree H a.J a.spacing a.records a.fullBase v a.Q

theorem band_identity {Δ : List (Fm PTm 1)} (H v : PTm 1) :
    Δ ⊢[PRAAx] bandProduct a.p a.degree a.S H (vectors a H v) a.Q ≐ a.retainedProduct H v := by
  apply HeckeColengthResidueAlgebra.product_fold_congr_bounded bandEntry (a.retainedBody H v)
  unfold vectors
  ipra_enter [hs] using [subst_table]
  simp only [bandEntry,FamilyNetwork.retainedBody,inst2,subst_entry,subst_retainedCell,subst_inst1,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  simp only [substitute_slot,Syn.shift]
  exact table_at _ _ _ _ _ _ _ _ _ _ hs

theorem retained_band {M : PRAModel} {x : M.V} (H v : PTm 1) :
    (bandProduct a.p a.degree a.S H (vectors a H v) a.Q ≐ a.retainedProduct H v) ∈ theory M x :=
  of_derivation .nil (band_identity a H v)

#print axioms band_identity
#print axioms retained_band

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorLift
