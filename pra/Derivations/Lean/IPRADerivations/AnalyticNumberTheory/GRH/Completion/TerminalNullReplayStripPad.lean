import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayResidualPad
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullGradedCoupling

/-! Give inactive slots the threshold grade. Only a nonzero coordinate at two active slots needs a test. -/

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem covered (p V D I g z : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hI : Γ ⊢[PRAAx] le I D)
    (paid : Γ ⊢[PRAAx] dvd p z ⋎ le (V*I) g) :
    Γ ⊢[PRAAx] gradedEquations p V D I g z :=
  .andI (graded_shift _ _ _ _ hI) (graded_scalar _ _ _ _ _ hp paid)

theorem padded_test (p V D I q Q b C i j z : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hI : Γ ⊢[PRAAx] le I D) (hq : Γ ⊢[PRAAx] le one q)
    (hi : Γ ⊢[PRAAx] lt i (slotCount Q b)) (hj : Γ ⊢[PRAAx] lt j (slotCount Q b))
    (h : Γ ⊢[PRAAx] lt (slotOrdinal b i) (slotHeight b i) ⟶ lt (slotOrdinal b j) (slotHeight b j) ⟶
      neg (z ≐ zero) ⟶ gradedEquations p V D I (q * entry C i + entry C j) z) :
    let R := padded Q b (V*I) C
    Γ ⊢[PRAAx] gradedEquations p V D I (q * entry R i + entry R j) z := by
  intro R
  ipra_cases (lt_or_le (slotOrdinal b i) (slotHeight b i)) as [left,off] with [hp,hI,hq,hi,hj,h]
  · ipra_cases (lt_or_le (slotOrdinal b j) (slotHeight b j)) as [right,off] with [hp,hI,hi,hj,h,left]
    · ipra_cases (eq_or_ne z zero) as [hz,nz] with [hp,hI,hi,hj,h,left,right]
      · exact covered _ _ _ _ _ _ hp hI (.orI₁ ((congrAp2 remF hz (.eqRefl p)).eqTrans (rem_zero _)))
      dsimp only [R]
      ipra_rw [padded_live Q b (V*I) C i hi left,padded_live Q b (V*I) C j hj right] using [subst_gradedEquations]
      exact ((h.impE left).impE right).impE nz
    · have high := padded_dead Q b (V*I) C j hj off
      exact covered _ _ _ _ _ _ hp hI (.orI₂ (le_congr high (.eqRefl _) (le_add_left _ _)))
  · have high := padded_dead Q b (V*I) C i hi off
    have pay := le_congr ((one_mul _).eqTrans high) (.eqRefl _) (mul_le_mul_right (entry R i) hq)
    exact covered _ _ _ _ _ _ hp hI (.orI₂ (le_trans pay (le_add_right _ _)))

#print axioms covered
#print axioms padded_test

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear
