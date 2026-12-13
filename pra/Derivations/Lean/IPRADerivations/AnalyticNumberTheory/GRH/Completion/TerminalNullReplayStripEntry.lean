import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayStripTable
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayStripUnit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayLookupHit

/-! The transposed network at any source row is the replay vector times two address tests and the slot charge. -/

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

def sliced (p F S H Y C Q b m s r : PTm n) :=
  let U := volume Q b m
  let R := coefficients p F S H Y C (unitTable F U) Q b m
  strip (pw p (succ H)) F (flipMatrix R (slotCount Q b) U) Q b m s r
ipra_subst sliced

def selector (C b s r i : PTm n) :=
  eqb (slotSite b i) s * eqb (MinorSubst.slotRow b i) r * ReplaySource.charge C b i
ipra_subst selector [ReplaySource.subst_charge,subst_eqb]

theorem sliced_entry (p F S H Y C Q b m s r i k l : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (hs : Γ ⊢[PRAAx] lt s Q) (hr : Γ ⊢[PRAAx] lt r b)
    (hi : Γ ⊢[PRAAx] lt i (slotCount Q b)) (hk : Γ ⊢[PRAAx] lt k m)
    (hl : Γ ⊢[PRAAx] lt l F) :
    Γ ⊢[PRAAx] entry (cell (sliced p F S H Y C Q b m s r) i k) l ≐
      rem (selector C b s r i * entry (cell (block Y b i) (slotOrdinal b i) k) l) (pw p (succ H)) := by
  let X := unitTable F (volume Q b m)
  let L := rows p F S H Y C X Q b m
  have pos := Common.pos_pw (Common.pos_of_two_le hp.andE₁) (succ H)
  have eq := (matrix_address Q b m F L i s r k l hi hs hr hk hl).eqTrans
    ((congrMul (.eqRefl _) (rows_at p F S H Y C X Q b m i k l hi hk hl)).eqTrans (mul_assoc _ _ _).eqSymm)
  refine (strip_flip _ _ (matrix Q b m F L) _ _ _ _ _ _ _ _ hs hr hi hk hl).eqTrans ?_
  exact (congrAp2 remF eq (.eqRefl _)).eqTrans (rem_mul_congr pos (.eqRefl _)
    (rem_eq_of_eq_rem pos (slope_unit p F S H Y Q b m i k l hp hF hi hk hl)))

#print axioms sliced_entry

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear
