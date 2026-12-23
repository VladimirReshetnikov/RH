import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullGradeBudgetRowAgreement
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorBudgetPackedCharge

/-! The sparse table on actual row indices realizes the selected-row
charge on every packed column with labels in range. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorBudget

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.PermutationIncidence (exchangeFamily subst_exchangeFamily)
open GradeBudget (rowAgreement subst_rowAgreement sparseTable subst_sparseTable sparse_at sparse_fee_eq)
open GaussianPolynomialDeterminantTerms (subst_cell)
open TerminalNullChoice (subst_neighborCharge)
open LeanProofs.IPRA.Pigeonhole (cnt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem sparse_column_prices {M A B Q r s J k U : PTm n} (b : PTm n)
    (perm : Γ ⊢[PRAAx] routes A B Q r) (swap : Γ ⊢[PRAAx] exchangeFamily A M U Q r)
    (hr : Γ ⊢[PRAAx] le one r) (hs : Γ ⊢[PRAAx] lt s Q)
    (sel : Γ ⊢[PRAAx] rowAgreement (entry M s) (entry U s) J k) :
    Γ ⊢[PRAAx] columnPrices (entry (sparseTable M A B Q r b) s) (entry M s) (entry U s) J k b := by
  unfold columnPrices
  ipra_enter [hh] with [perm,swap,hr,hs,sel] using [subst_routes,subst_exchangeFamily,subst_rowAgreement,
    subst_entry,subst_sparseTable,subst_pricesAtHeight]
  unfold pricesAtHeight
  ipra_enter [hi] with [perm,swap,hr,hs,sel,hh] using [subst_routes,subst_exchangeFamily,subst_rowAgreement,
    subst_entry,subst_sparseTable,subst_cell,subst_neighborCharge,cnt,subst_ap3]
  exact (sparse_at _ _ _ _ _ _ _ _ _ hs hh hi).eqTrans (sparse_fee_eq _ _ perm swap hr hs sel)

#print axioms sparse_column_prices

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorBudget
