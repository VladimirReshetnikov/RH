import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingRouteAddress

/-! Regroup the full coupling by site and row before any modular reduction.
No conditions on the partner table or on empty ranges are required. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem origin_gamma_block (p F S H X Q b m T k l i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (Q*b)) :
    let data := sourceRowsData p F S H X b m T k l
    Γ ⊢[PRAAx] inst2 (BlockSum.blkB originGammaBody) i (pairT m data) ≐
      inst2 sourceRowsBody i data := by
  intro data
  refine (BlockSum.blk_at _ _ _ _).eqTrans (Prf.eqTrans ?_ (source_rows_at _ _ _ _ _ _ _ _ _ _ _).eqSymm)
  unfold sourceRow
  apply sum_congr_bounded
  unfold data
  ipra_enter [ha] with [hi] using [subst_pairT,subst_sourceRowsData,subst_sourcePairData,
    subst_entry,quo,rem,subst_ap2]
  exact origin_gamma_offset _ _ _ _ _ _ _ _ _ _ _ _ _ hi ha

theorem origin_gamma_rows (p F S H X Q b m T k l : PTm n) :
    Γ ⊢[PRAAx] originGamma p F S H X Q b m T k l ≐
      ap2 (sumF sourceRowsBody) (Q*b) (sourceRowsData p F S H X b m T k l) := by
  refine (BlockSum.block_sum _ _ _ _).eqTrans (sum_congr_bounded _ _ _ _ _ ?_)
  ipra_enter [hi] using [subst_pairT,subst_sourceRowsData]
  exact origin_gamma_block _ _ _ _ _ _ _ _ _ _ _ _ hi

#print axioms origin_gamma_block
#print axioms origin_gamma_rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
