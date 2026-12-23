import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorBudgetPackedTotal
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSiteHistogram
import IPRADerivations.Foundations.RuntimePermutationNoRep

/-! The first h indices in a column are distinct. Thus the canonical
selectors pay the estimated fee for any row set J. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (identity_tuple distinct_no_rep)
open LeanProofs.IPRA.Foundations.HistogramExpansion (expand)
open LeanProofs.IPRA.Pigeonhole (noRep subst_noRep)
open MinorBudget
  (columnPrices usableColumns coversHeights packedRows localSum chargeBody subst_usableColumn
   subst_multiplicity packed_total_signed)
open TerminalNullChoice (marked singletons lowColumns)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem selector_distinct (K N i : PTm n) (hi : Γ ⊢[PRAAx] lt i (length (selectorList K N))) :
    let v := entry (selectorList K N) i
    Γ ⊢[PRAAx] noRep weightBody (sndT v) (fstT v) := by
  dsimp only
  have fit := lt_congr (.eqRefl i) (selector_length K N) hi
  ipra_rw [selector_at K N i fit,snd_pair,fst_pair] using [subst_noRep]
  exact distinct_no_rep (identity_tuple (entry (expand K N) i)).andE₂.andE₂

theorem selector_usable (M K N : PTm n) :
    Γ ⊢[PRAAx] usableColumns M N (selectorList K N) (length (selectorList K N)) := by
  unfold usableColumns
  ipra_enter [hi] using [subst_selectorList,subst_length,subst_entry,subst_usableColumn]
  ipra_scope i sh Δ shifting [K,N]
  have ok := (column_bounds_at _ _ _ _ (selector_bounds K' N') hi).andE₂
  exact .andI ok.andE₁ (.andI ok.andE₂ (.impI (.impI (selector_distinct K' N' i hi).wk.wk)))

theorem selector_covers (K N : PTm n) :
    Γ ⊢[PRAAx] coversHeights (selectorList K N) (length (selectorList K N)) K N := by
  unfold coversHeights
  ipra_enter [hh] using [subst_selectorList,subst_length,subst_multiplicity,subst_entry]
  exact le_congr (selector_count _ _ _ hh).eqSymm (.eqRefl _) (le_refl _)

theorem selector_charge {W M H J r N : PTm n} (K : PTm n)
    (prices : Γ ⊢[PRAAx] columnPrices W M H J r N) :
    let V := selectorList K N
    let rows := packedRows V J r (length V)
    Γ ⊢[PRAAx] zle (ZT.ofNat (localSum chargeBody W V (length V)))
      (ZT.ofNat (marked H * rows) - ZT.ofNat (marked M * rows) +
        ZT.ofNat (marked M * (singletons zero K N + r * lowColumns K N))) :=
  packed_total_signed prices (selector_usable M K N) (selector_covers K N)

#print axioms selector_distinct
#print axioms selector_usable
#print axioms selector_covers
#print axioms selector_charge

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead
