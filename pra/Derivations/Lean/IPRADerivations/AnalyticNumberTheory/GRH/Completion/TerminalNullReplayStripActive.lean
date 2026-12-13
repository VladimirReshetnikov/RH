import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayStripDecode
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayStripAddresses

/-! Recover both live determinant slots from an arbitrary nonzero active contraction. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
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

def tests (H b D I e C s r i j l : PTm n) :=
  pairLaw a.p a.degree a.S H a.m a.Q b (entry a.edges e) (pw a.p a.J) D I
    (transposeInput a H (tariffsAt a b) b) (entry a.forward e) C s r i j l

theorem active_test (H b D I e s r i j l : PTm n)
    (hp : Γ ⊢[PRAAx] prime a.p) (hI : Γ ⊢[PRAAx] le I D) (hb : Γ ⊢[PRAAx] le b a.N)
    (perm : Γ ⊢[PRAAx] a.permutation) (lim : Γ ⊢[PRAAx] a.limited) (he : Γ ⊢[PRAAx] lt e a.r)
    (hs : Γ ⊢[PRAAx] lt s a.Q) (hr : Γ ⊢[PRAAx] lt r b)
    (hi : Γ ⊢[PRAAx] lt i (slotCount a.Q b)) (hj : Γ ⊢[PRAAx] lt j (slotCount a.Q b))
    (hl : Γ ⊢[PRAAx] lt l a.degree)
    (left : Γ ⊢[PRAAx] lt (slotOrdinal b i) (slotHeight b i))
    (right : Γ ⊢[PRAAx] lt (slotOrdinal b j) (slotHeight b j))
    (live : Γ ⊢[PRAAx] neg (pairCell a H (tariffsAt a b) b e s r i j l ≐ zero)) :
    Γ ⊢[PRAAx] tests a H b D I e (residual a b I) s r i j l := by
  have m := pair_addresses a H (tariffsAt a b) b e s r i j l hp perm he hs hr hi hj hl live
  have x := active_slot _ _ _ _ _ hi left m.andE₁.andE₁ m.andE₁.andE₂
  have y := active_slot _ _ _ _ _ hj right m.andE₂.andE₁ m.andE₂.andE₂
  have h := route_admissible _ _ _ _ _ _ _ _ _ _ _ hb hs hr x.andE₁ x.andE₂.andE₁
    y.andE₁ y.andE₂.andE₁ hl
  have c := contracted_grade a H b D I e _ hp hI hb perm lim he h.andE₁ h.andE₂
  unfold tests
  ipra_rw [x.andE₂.andE₂,y.andE₂.andE₂] using [subst_pairLaw]
  exact read_route a.p a.degree a.S H a.m a.Q b (entry a.edges e) (pw a.p a.J) D I
    (transposeInput a H (tariffsAt a b) b) (entry a.forward e) (residual a b I)
    s r (pred (slotHeight b i)) (slotOrdinal b i) (pred (slotHeight b j)) (slotOrdinal b j) l c

#print axioms active_test

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear
