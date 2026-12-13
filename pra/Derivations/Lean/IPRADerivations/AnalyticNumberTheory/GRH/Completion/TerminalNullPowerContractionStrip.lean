import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPowerCoeffLast
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayStripTable

/-! Every column of a restricted table is the normalized source row
at its address. The conclusion holds also for unused direction slots. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open MinorSubst (address subst_address)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table_lookup)
open HeckeColengthResidueSums (subst_scalarVector)
open ReplayLinear (strip stripBody subst_strip)

theorem strip_row (q F M Q b m s r a : PTm n) (ha : Γ ⊢[PRAAx] lt a m) :
    Γ ⊢[PRAAx] normalizedRow q F M (address b m s r a)
      (strip q F M Q b m s r) a (slotCount Q b) := by
  unfold normalizedRow
  ipra_enter [hv] with [ha] using [subst_slotCount,subst_strip,subst_address]
  refine (table_lookup stripBody _ _ _ _ _ hv ha).eqTrans ?_
  ipra_eval [stripBody,subst_scalarVector,subst_address,subst_cell]

#print axioms strip_row

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
