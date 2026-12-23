import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullGradeBudgetSparsePair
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
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry subst_sequence)
open GaussianPolynomialDeterminantTerms (subst_cell)
open MinorSubst
  (subst_linearIndex subst_volume subst_address subst_slotSite subst_slotHeight subst_slotOrdinal
   subst_slotRow)
open GaussianRationalFiberVandermonde (subst_table)
open HeckeColengthResidueSums (subst_scalarVector)
open TerminalJetResidueProducts (subst_scaledCoordinates)
open Primes (prime)
open Fermat (subst_prime)
open LiftDual (subst_flipMatrix)
open GradeBudget (labels expense item)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable (a : FamilyNetwork n)

def tariffsAt (b : PTm n) := GradeBudget.rowTariffs a b
def residual (b I : PTm n) := labels a b (tariffsAt a b) zero I

/-- A flag prices the pairing while the original row selects the two
entries of W. A bound on the expense at these entries suffices. -/
theorem contracted_grade_of_bound (H b D I e w X W : PTm n)
    (hp : Γ ⊢[PRAAx] prime a.p) (hI : Γ ⊢[PRAAx] le I D) (hb : Γ ⊢[PRAAx] le b a.N)
    (perm : Γ ⊢[PRAAx] a.permutation) (lim : Γ ⊢[PRAAx] a.limited) (he : Γ ⊢[PRAAx] lt e a.r)
    (hw : Γ ⊢[PRAAx] indicesAdmissible a.Q a.N a.degree w) (fit : Γ ⊢[PRAAx] GradeBudget.fits b w)
    (bound : Γ ⊢[PRAAx] le
      (pairingGrade a.p a.degree a.S a.m a.J a.N a.directions a.marks a.counts
        a.forward a.inverse a.edges a.r (dirSite w) e (dirHeight w) (dirIndex w)
        (partnerHeight w) (partnerIndex w) X D I)
      (expense (labels a b W D I) (item a b e w))) :
    Γ ⊢[PRAAx] gradedEquations a.p (pw a.p a.J) D I
      (expense (labels a b W zero I) (item a b e w)) (contracted a H W b e w) := by
  have pair := contracted_pair a H W b e w hp hb perm he hw fit
  have law := flag_grade a.p a.degree a.S H a.m a.J a.N a.directions a.marks a.counts
    a.forward a.inverse a.edges a.r a.Q e w D I X hp (a.positive hp) hI perm lim he hw
  exact paid_grade a.p (pw a.p a.J) D I _ (uncharged a H e w) _ _
    (paid a W e w) hp hI (flag_discount a b D I e w W _ perm he hw fit bound)
    (reduce_prime a.p H _ _ hp pair) law

theorem contracted_grade (H b D I e w : PTm n)
    (hp : Γ ⊢[PRAAx] prime a.p) (hI : Γ ⊢[PRAAx] le I D) (hb : Γ ⊢[PRAAx] le b a.N)
    (perm : Γ ⊢[PRAAx] a.permutation) (lim : Γ ⊢[PRAAx] a.limited) (he : Γ ⊢[PRAAx] lt e a.r)
    (hw : Γ ⊢[PRAAx] indicesAdmissible a.Q a.N a.degree w) (fit : Γ ⊢[PRAAx] GradeBudget.fits b w) :
    Γ ⊢[PRAAx] gradedEquations a.p (pw a.p a.J) D I
      (expense (residual a b I) (item a b e w)) (contracted a H (tariffsAt a b) b e w) :=
  contracted_grade_of_bound a H b D I e w (GradeBudget.pairFlag a e w) (tariffsAt a b)
    hp hI hb perm lim he hw fit (GradeBudget.sparse_item_bound a b D I e w hb perm he hw fit)

#print axioms contracted_grade_of_bound
#print axioms contracted_grade

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear
