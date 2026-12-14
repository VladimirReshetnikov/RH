import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaJetSum
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaAdd

/-! Read a sum of one already reduced series. -/

set_option autoImplicit false
set_option maxHeartbeats 1110000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
open HeckeColengthResidueAdd (sumVector subst_sumVector sum_congr)
open HeckeColengthResidueVectorSumFold (residueVectorSumFold subst_residueVectorSumFold
  residue_vector_sum_fold_zero residue_vector_sum_fold_succ)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open TerminalRowMultiplicity (digitRows subst_digitRows)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A single summand is unchanged when its entries are already
reduced by scalar multiplication. -/
theorem jet_sum_one (f : PTm 2) (q F N x a A : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] inst2 f zero x ≐ jetScale q F N a A) :
    Γ ⊢[PRAAx] jetSum f q F N one x ≐ jetScale q F N a A := by
  refine sequence_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hi] with [hq,h] using
    [subst_jetSumData,subst_jetScaleData,subst_jetScale,subst_inst2]
  refine (jet_sum_body _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (jet_scale_body _ _ _ _ _).eqSymm)
  refine (residue_vector_sum_fold_succ _ _ _ zero _).eqTrans ?_
  refine (sum_congr _ _ (residue_vector_sum_fold_zero _ _ _ _) ?_).eqTrans (zero_scalar _ _ _ _ hq)
  exact (jet_slice_at _ _ _ _).eqTrans
    ((entry_congr h (.eqRefl _)).eqTrans (jet_scale_at _ _ _ _ _ _ hi))

#print axioms jet_sum_one

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
