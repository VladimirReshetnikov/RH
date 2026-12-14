import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingFoldCount
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingProducts

/-! All selected series have the same sparse size, so the product length depends only on the number of occurrences. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem count_selected_product (p F S H M d N Q b m E U A L J P : PTm n) :
    Γ ⊢[PRAAx] count (blockExpansion p F S H P J (selectedSeries p F S H M d N Q b m E U A L) L) ≐
      count P * pw (Q*b*pw (succ d) N) (repeatedCount p J L) := by
  apply block_count
  ipra_enter [hi] using [subst_count,subst_entry,subst_selectedSeries]
  ipra_rw [selected_series_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hi] using [subst_count]
  exact coupled_count _ _ _ _ _ _ _ _ _ _ _ _

#print axioms count_selected_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
