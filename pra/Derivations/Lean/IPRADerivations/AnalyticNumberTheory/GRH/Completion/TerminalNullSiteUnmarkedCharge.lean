import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorBudgetSparsePrice
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSiteCanonicalBounds
import IPRADerivations.Foundations.PermutationConstantExchange
import IPRADerivations.Core.InductTactics

/-! # Zero charge on all bounded fillings of an unmarked table

Every permutation reads zero at both ends of every edge. Thus the
column prices vanish before summing them. Repeated labels are allowed
and no condition on the multiplicity of each height is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead

open_ipra
open LeanProofs.IPRA.Foundations.PermutationIncidence
  (constantOn subst_constantOn constant_at constant_exchange subst_exchangeFamily)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GradeBudget (rowAgreement sparseTable subst_sparseTable)
open MinorBudget (columnPrices subst_columnPrices box_charge_column sparse_column_prices
  chargeBody total localSum subst_localSum site_at)
open TerminalNullChoice (chargeColumn charge_column_at neighborCharge neighborTerm marked)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem absent_row {M : PTm n} (off : Γ ⊢[PRAAx] M ≐ zero) :
    Γ ⊢[PRAAx] rowAgreement M M zero zero :=
  .andI (.orI₁ off) (.andI (.orI₁ off)
    (mul_eq_zero_of_left (Common.eqb_compl_zero_of_eq off)))

private theorem absent_column (F J r h : PTm n) {M : PTm n} (off : Γ ⊢[PRAAx] M ≐ zero) :
    Γ ⊢[PRAAx] chargeColumn M M F J r h ≐ zero := by
  unfold chargeColumn
  ipra_sum_zero [_hi] with [off]
  ipra_rw [charge_column_at]
  unfold neighborCharge neighborTerm marked
  ipra_rw [eqb_of_eq off,monus_self]
  ipra_ring

theorem unmarked_row {M W J r V t b : PTm n}
    (off : Γ ⊢[PRAAx] M ≐ zero)
    (prices : Γ ⊢[PRAAx] columnPrices W M M J r b)
    (bounds : Γ ⊢[PRAAx] columnBounds V t b) :
    Γ ⊢[PRAAx] localSum chargeBody W V (length V) ≐ zero := by
  unfold localSum
  ipra_sum_zero [hc] with [off,prices,bounds] using [subst_length,subst_columnPrices,subst_columnBounds]
  have fit := (column_bounds_at _ _ _ _ bounds hc).andE₂
  exact (MinorBudget.charge_at _ _ _).eqTrans ((box_charge_column prices fit.andE₁ fit.andE₂).eqTrans
    (absent_column _ _ _ _ off))

theorem unmarked_total {A B M Q d V t b : PTm n}
    (perm : Γ ⊢[PRAAx] routes A B Q d) (pos : Γ ⊢[PRAAx] le one d)
    (off : Γ ⊢[PRAAx] constantOn M Q zero)
    (bounds : Γ ⊢[PRAAx] tableBounds V t Q b) :
    Γ ⊢[PRAAx] total chargeBody (fullRecords V t Q b) (sparseTable M A B Q d b) V Q ≐ zero := by
  have swap := constant_exchange perm off
  unfold total
  ipra_sum_zero [hs] with [perm,pos,off,bounds,swap] using [subst_routes,subst_constantOn,
    subst_tableBounds,subst_exchangeFamily,subst_fullRecords,subst_sparseTable]
  ipra_rw [site_at,full_count _ _ _ _ _ hs] using [subst_localSum]
  have z := constant_at off hs
  exact unmarked_row z (sparse_column_prices _ perm swap pos hs (absent_row z))
    (table_bounds_at _ _ _ _ _ bounds hs)

#print axioms unmarked_row
#print axioms unmarked_total

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead
