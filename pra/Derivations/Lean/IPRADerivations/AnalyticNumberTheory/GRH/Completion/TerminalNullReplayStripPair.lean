import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayStripNetwork
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayStripCharge

/-! Contract the two actual transposed rows of a routed edge at the common source index. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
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
open GradeBudget (labels tariffs opposite expense item fits both_ends)
open TerminalFillingKronecker (totalDegree)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable (a : FamilyNetwork n)

def pairCell (H W b e s r u v l : PTm n) :=
  entry (liftPairing a.p a.degree a.S H (entry a.edges e)
    (restricted a H W b s r) (restricted a H W b (partner a e s) r) u v a.m) l

def contracted (H W b e w : PTm n) :=
  let r := dirRow w
  let s := dirSite w
  pairCell a H W b e s r (index b s (dirHeight w) (dirIndex w) r)
    (index b (partner a e s) (partnerHeight w) (partnerIndex w) r) (dirCoordinate w)

def uncharged (H e w : PTm n) :=
  indexedPairing a.p a.degree a.S H a.m a.J a.N a.directions a.marks a.counts a.forward
    a.inverse a.edges a.r e w

def paid (W e w : PTm n) :=
  pw a.p (entry a.edges e) * fee W (dirSite w) (dirHeight w) (dirRow w) +
    fee W (partner a e (dirSite w)) (partnerHeight w) (dirRow w)

theorem contracted_pair (H W b e w : PTm n)
    (hp : Γ ⊢[PRAAx] prime a.p) (hb : Γ ⊢[PRAAx] le b a.N)
    (perm : Γ ⊢[PRAAx] a.permutation) (he : Γ ⊢[PRAAx] lt e a.r)
    (hw : Γ ⊢[PRAAx] indicesAdmissible a.Q a.N a.degree w) (fit : Γ ⊢[PRAAx] GradeBudget.fits b w) :
    Γ ⊢[PRAAx] contracted a H W b e w ≐
      rem (pw a.p (paid a W e w) * uncharged a H e w) (pw a.p (succ H)) := by
  have hs := hw.andE₁
  have ht := (both_ends a _ e perm hs he).andE₁
  have hx := network_row a H W b _ _ _ _ hp hb hs fit.andE₂.andE₂ fit.andE₁ hw.andE₂.andE₂.andE₁
  have hy := network_row a H W b _ _ _ _ hp hb ht fit.andE₂.andE₂ fit.andE₂.andE₁
    hw.andE₂.andE₂.andE₂.andE₂.andE₁
  exact charged_pair a.p a.degree a.S H (entry a.edges e) _ _ _ _ _ _ _ _ _ _ a.m (dirCoordinate w)
    hp (a.positive hp) hx hy hw.andE₂.andE₂.andE₂.andE₂.andE₂

#print axioms contracted_pair

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear
