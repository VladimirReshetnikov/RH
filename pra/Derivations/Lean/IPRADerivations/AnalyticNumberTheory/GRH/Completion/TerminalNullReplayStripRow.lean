import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayStripEntry
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayStripSlot
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayScalePairing

/-! The complete row of a live slot scales the original direction, with all contracted columns retained. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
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

theorem sliced_scale (p F S H Y C Q b m s r i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (hs : Γ ⊢[PRAAx] lt s Q) (hr : Γ ⊢[PRAAx] lt r b)
    (hi : Γ ⊢[PRAAx] lt i (slotCount Q b)) :
    Γ ⊢[PRAAx] rowScale (pw p (succ H)) F (selector C b s r i)
      (block Y b i) (sliced p F S H Y C Q b m s r) (slotOrdinal b i) i m := by
  unfold rowScale scaledCoordinates
  ipra_enter [hk,hl] with [hp,hF,hs,hr,hi] using [subst_cell,subst_entry,subst_prime,
    subst_slotCount,subst_selector,subst_block,subst_sliced,subst_slotOrdinal]
  exact sliced_entry _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hF hs hr hi hk hl

theorem sliced_slot (p F S H Y W Q b m s r h i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (hs : Γ ⊢[PRAAx] lt s Q) (hr : Γ ⊢[PRAAx] lt r b)
    (hh : Γ ⊢[PRAAx] lt h b) (hi : Γ ⊢[PRAAx] lt i h) :
    let C := ReplaySource.powers p W Q b
    Γ ⊢[PRAAx] rowScale (pw p (succ H)) F (pw p (cell (entry W s) h r))
      (cell Y s h) (sliced p F S H Y C Q b m s r) i (columnSlot b s h i r) m := by
  intro C
  have v := slot_indices b s h i r hh hi hr
  have u := sliced_scale p F S H Y C Q b m s r _ hp hF hs hr (column_slot_lt _ _ _ _ _ _ hs hh hi hr)
  unfold selector at u
  ipra_rw [eqb_of_eq v.andE₁,eqb_of_eq v.andE₂.andE₂.andE₂,one_mul,one_mul,
    slot_source Y b s h i r hh hi hr,v.andE₂.andE₂.andE₁,slot_charge p W Q b s h i r hs hh hi hr]
    at u using [subst_rowScale]
  exact u

#print axioms sliced_scale
#print axioms sliced_slot

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear
