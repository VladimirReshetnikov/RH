import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayStripActive
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayStripPad

/-! Grade every coordinate of the entire rectangular contraction without assuming active slots or matching addresses. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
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

def gradesAt (a : FamilyNetwork n) (b I : PTm n) :=
  padded a.Q b (pw a.p a.J * I) (residual a b I)

variable (a : FamilyNetwork n)

theorem every_test (H b D I e s r i j l : PTm n)
    (hp : Γ ⊢[PRAAx] prime a.p) (hI : Γ ⊢[PRAAx] le I D) (hb : Γ ⊢[PRAAx] le b a.N)
    (perm : Γ ⊢[PRAAx] a.permutation) (lim : Γ ⊢[PRAAx] a.limited) (he : Γ ⊢[PRAAx] lt e a.r)
    (hs : Γ ⊢[PRAAx] lt s a.Q) (hr : Γ ⊢[PRAAx] lt r b)
    (hi : Γ ⊢[PRAAx] lt i (slotCount a.Q b)) (hj : Γ ⊢[PRAAx] lt j (slotCount a.Q b))
    (hl : Γ ⊢[PRAAx] lt l a.degree) :
    Γ ⊢[PRAAx] tests a H b D I e (gradesAt a b I) s r i j l := by
  refine padded_test a.p (pw a.p a.J) D I (pw a.p (entry a.edges e)) a.Q b (residual a b I)
    i j (pairCell a H (tariffsAt a b) b e s r i j l) hp hI
    (pw_one_le (le_trans Common.one_le_two hp.andE₁) _) hi hj ?_
  ipra_enter [left,right,live] with [hp,hI,hb,perm,lim,he,hs,hr,hi,hj,hl]
  exact active_test a H b D I e s r i j l hp hI hb perm lim he hs hr hi hj hl left right live

#print axioms every_test

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear
