import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayStripWhole

/-! Prove the graded divisibility equations for each full multinomial coefficient of a substituted coupling. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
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

def couplingAt (H b e s r A j l : PTm n) :=
  entry (couplingCoefficient a.p a.degree a.S H A (sourceRows a H b s r)
    (sourceRows a H b (partner a e s) r) (slotCount a.Q b) j a.m) l

def couplingPriceAt (b I A j : PTm n) :=
  let C := gradesAt a b I
  TerminalJetChain.charge C A (slotCount a.Q b) + entry C j

/-- The same slot prices work for every site, edge, row and lift coordinate. -/
theorem coupling_grade (H b D I e s r A j l : PTm n)
    (hp : Γ ⊢[PRAAx] prime a.p) (hI : Γ ⊢[PRAAx] le I D) (hb : Γ ⊢[PRAAx] le b a.N)
    (perm : Γ ⊢[PRAAx] a.permutation) (lim : Γ ⊢[PRAAx] a.limited) (he : Γ ⊢[PRAAx] lt e a.r)
    (hs : Γ ⊢[PRAAx] lt s a.Q) (hr : Γ ⊢[PRAAx] lt r b)
    (hj : Γ ⊢[PRAAx] lt j (slotCount a.Q b))
    (hl : Γ ⊢[PRAAx] lt l a.degree)
    (degree : Γ ⊢[PRAAx] totalDegree A (slotCount a.Q b) ≐ pw a.p (entry a.edges e)) :
    Γ ⊢[PRAAx] gradedEquations a.p (pw a.p a.J) D I (couplingPriceAt a b I A j)
      (couplingAt a H b e s r A j l) :=
  weighted_coupling a.p a.degree a.S H (entry a.edges e) A (sourceRows a H b s r)
    (sourceRows a H b (partner a e s) r) (slotCount a.Q b) j a.m l (pw a.p a.J) D I
    (gradesAt a b I) hp hI hl degree (all_pairs a H b D I e s r j l hp hI hb perm lim he hs hr hj hl)

#print axioms coupling_grade

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear
