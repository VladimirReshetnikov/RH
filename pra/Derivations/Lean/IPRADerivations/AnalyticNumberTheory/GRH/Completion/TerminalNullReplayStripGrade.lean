import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayStripPair
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayGradeIndex
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayGradePaid
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayGradeDiscount

/-! After the prime payments in the actual transpose only the frame component of the grade remains. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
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

def tariffsAt (b : PTm n) := tariffs a (opposite a) b
def residual (b I : PTm n) := labels a b (tariffsAt a b) zero I

theorem contracted_grade (H b D I e w : PTm n)
    (hp : Γ ⊢[PRAAx] prime a.p) (hI : Γ ⊢[PRAAx] le I D) (hb : Γ ⊢[PRAAx] le b a.N)
    (perm : Γ ⊢[PRAAx] a.permutation) (lim : Γ ⊢[PRAAx] a.limited) (he : Γ ⊢[PRAAx] lt e a.r)
    (hw : Γ ⊢[PRAAx] indicesAdmissible a.Q a.N a.degree w) (fit : Γ ⊢[PRAAx] GradeBudget.fits b w) :
    Γ ⊢[PRAAx] gradedEquations a.p (pw a.p a.J) D I
      (expense (residual a b I) (item a b e w)) (contracted a H (tariffsAt a b) b e w) := by
  let W := tariffsAt a b
  have pair := contracted_pair a H W b e w hp hb perm he hw fit
  have law := indexed_grade a.p a.degree a.S H a.m a.J a.N a.directions a.marks a.counts
    a.forward a.inverse a.edges a.r a.Q e w D I hp (a.positive hp) hI perm lim he hw
  exact paid_grade a.p (pw a.p a.J) D I (GradeBudget.earned a D I e w) (uncharged a H e w) _ _
    (paid a W e w) hp hI (discount a b D I e w hb perm he hw fit)
    (reduce_prime a.p H _ _ hp pair) law

#print axioms contracted_grade

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear
