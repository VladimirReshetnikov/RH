import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayStripRow
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSiteReadSample
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullGradeBudgetPair

/-! Read the very transpose in the determinant estimate on every live source row. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open MinorSubst (linearIndex subst_linearIndex linear_index_lt volume subst_volume address subst_address
  slotSite slotHeight slotOrdinal slotRow slot_indices subst_slotSite subst_slotHeight subst_slotOrdinal subst_slotRow)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open HeckeColengthResidueSums (scalarVector subst_scalarVector scalar_vector_at)
open TerminalJetResidueProducts (scaledCoordinates subst_scaledCoordinates)
open Primes (prime)
open Fermat (subst_prime)
open LiftDual (flipMatrix subst_flipMatrix)
open GaussianRationalRowIndependence (transpose_lookup)
open GradeBudget (index partner)
open SiteRead (unitInput)
open HeckeColengthPrimePrecision (rem_of_multiple_precision)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable (a : FamilyNetwork n)

def directionsAt (H s h : PTm n) :=
  replayRows a.p a.degree a.S H a.m a.J a.directions a.marks a.counts a.forward a.inverse
    a.edges a.N a.r s (succ h)

def transposeInput (H W b : PTm n) :=
  flipMatrix (network a H W b (unitInput a b)) (slotCount a.Q b) (volume a.Q b a.m)

def restricted (H W b s r : PTm n) :=
  strip (pw a.p (succ H)) a.degree (transposeInput a H W b) a.Q b a.m s r

def fee (W s h r : PTm n) := cell (entry W s) (succ h) r
ipra_subst fee

theorem network_row (H W b s r h i : PTm n)
    (hp : Γ ⊢[PRAAx] prime a.p) (hb : Γ ⊢[PRAAx] le b a.N) (hs : Γ ⊢[PRAAx] lt s a.Q)
    (hr : Γ ⊢[PRAAx] lt r b) (hh : Γ ⊢[PRAAx] lt (succ h) b) (hi : Γ ⊢[PRAAx] lt i (succ h)) :
    Γ ⊢[PRAAx] rowScale (pw a.p (succ H)) a.degree (pw a.p (fee W s h r))
      (directionsAt a H s h) (restricted a H W b s r) i (index b s h i r) a.m := by
  have cellAt : Γ ⊢[PRAAx] cell (ReplaySource.replayTables a H) s (succ h) ≐ directionsAt a H s h :=
    replay_cell _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs (le_trans (le_of_lt hh) hb)
  have row := sliced_slot a.p a.degree a.S H (ReplaySource.replayTables a H) W a.Q b a.m s r
    (succ h) i hp (a.positive hp) hs hr hh hi
  ipra_rw [cellAt] at row using [subst_rowScale]
  exact row

#print axioms network_row

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear
