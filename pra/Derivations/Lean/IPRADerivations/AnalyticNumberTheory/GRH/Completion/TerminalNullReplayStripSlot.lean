import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayLinearNetwork

/-! Read the direction and row charge attached to a live determinant slot before contraction. -/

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

theorem replay_cell (p F S H m J U M K A B E N r Q s h : PTm n)
    (hs : Γ ⊢[PRAAx] lt s Q) (hh : Γ ⊢[PRAAx] le h N) :
    Γ ⊢[PRAAx] cell (ReplaySource.tables p F S H m J U M K A B E N r Q) s h ≐
      replayRows p F S H m J U M K A B E N r s h :=
  (entry_congr (ReplaySource.tables_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs) (.eqRefl h)).eqTrans
    (replay_table_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hh)

theorem slot_charge (p W Q b s h i r : PTm n)
    (hs : Γ ⊢[PRAAx] lt s Q) (hh : Γ ⊢[PRAAx] lt h b)
    (hi : Γ ⊢[PRAAx] lt i h) (hr : Γ ⊢[PRAAx] lt r b) :
    Γ ⊢[PRAAx] ReplaySource.charge (ReplaySource.powers p W Q b) b (columnSlot b s h i r) ≐
      pw p (cell (entry W s) h r) := by
  have v := slot_indices b s h i r hh hi hr
  unfold ReplaySource.charge
  ipra_rw [v.andE₁,v.andE₂.andE₁,v.andE₂.andE₂.andE₂] using [subst_cell,subst_entry]
  exact ReplaySource.power_at _ _ _ _ _ _ _ hs hh hr

theorem slot_source (Y b s h i r : PTm n)
    (hh : Γ ⊢[PRAAx] lt h b) (hi : Γ ⊢[PRAAx] lt i h) (hr : Γ ⊢[PRAAx] lt r b) :
    Γ ⊢[PRAAx] block Y b (columnSlot b s h i r) ≐ cell Y s h := by
  have v := slot_indices b s h i r hh hi hr
  unfold block
  ipra_rw [v.andE₁,v.andE₂.andE₁] using [subst_cell]

#print axioms replay_cell
#print axioms slot_charge
#print axioms slot_source

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear
