import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingSourceProduct

/-! Substitution through a source coordinate lets one sum over edge lists and monomials of varying lengths. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open MinorSubst (subst_volume)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem subst_sourceCoordinate {m : ℕ} (σ : Fin n → PTm m) (a : FamilyNetwork n)
    (H b d A J L r l j : PTm n) :
    Syn.subst σ (sourceCoordinate a H b d A J L r l j) =
      sourceCoordinate (mapNetwork σ a) (Syn.subst σ H) (Syn.subst σ b) (Syn.subst σ d)
        (Syn.subst σ A) (Syn.subst σ J) (Syn.subst σ L) (Syn.subst σ r) (Syn.subst σ l)
        (Syn.subst σ j) := by
  simp only [sourceCoordinate,sourceProduct,subst_entry,subst_coeff,subst_product,
    subst_networkBlocks,subst_network_degree,subst_expanded,subst_transpose,subst_slotCount,
    subst_volume,pw,subst_ap2,PTm.subst_succ]
  rfl

#print axioms subst_sourceCoordinate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
