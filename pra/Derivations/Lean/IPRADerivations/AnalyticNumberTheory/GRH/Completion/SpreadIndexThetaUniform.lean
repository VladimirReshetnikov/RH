import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexThetaBands
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexThetaList

/-! # A uniform local bound independent of the packet addresses

Use the same denominator for every stored polynomial. This suffices
for arbitrary selected and auxiliary tables, even when their addresses
coincide or repeat. The sharper per-table tests remain available. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianPolynomialDeterminantTerms (subst_cell)
open TerminalThetaPolynomial (subst_response)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p a L m : PTm n}

theorem uniform_primary (P c N G X r : PTm n) (hL : Γ ⊢[PRAAx] le one (length L))
    (src : Γ ⊢[PRAAx] listBounds p a L m) :
    Γ ⊢[PRAAx] primaryBand p a a a L m P c N G X r := by
  unfold primaryBand primaryRow
  ipra_enter [_ht,_hj] with [hL,src] using [subst_length,subst_listBounds,subst_cell,subst_primaryBounds]
  refine .andI (table_bounds _ _ _ hL src) (.andI (table_bounds _ _ _ hL src) ?_)
  ipra_enter [_hu] with [hL,src] using [subst_length,subst_listBounds,subst_tableBounds,
    subst_response,subst_cell]
  exact table_bounds _ _ _ hL src

theorem uniform_auxiliary (P c N k G r : PTm n) (hL : Γ ⊢[PRAAx] le one (length L))
    (src : Γ ⊢[PRAAx] listBounds p a L m) :
    Γ ⊢[PRAAx] auxiliaryBand p a a L m P c N k G r := by
  unfold auxiliaryBand auxiliaryRow
  ipra_enter [_ht,_hj,_low] with [hL,src] using [subst_length,subst_listBounds,subst_cell,
    subst_auxiliaryBounds]
  exact .andI (table_bounds _ _ _ hL src) (table_bounds _ _ _ hL src)

#print axioms uniform_primary
#print axioms uniform_auxiliary

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
