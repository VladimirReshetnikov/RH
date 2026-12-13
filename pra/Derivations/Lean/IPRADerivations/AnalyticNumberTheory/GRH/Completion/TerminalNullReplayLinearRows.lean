import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayLinearDirections

/-! Read a charged entry of the compact direction table at its original source address. -/

set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open MinorSubst (linearIndex subst_linearIndex linear_index_lt volume subst_volume)
open VectorGrid (read_row read_column)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open LiftSubst (pointTerm point_term assignment assignment_coordinate)
open MinorSubst (slotSite slotHeight slotOrdinal subst_slotSite subst_slotHeight subst_slotOrdinal)
open HeckeColengthResidueSums (scalarVector subst_scalarVector scalar_vector_at)
open Primes (prime)
open Fermat (subst_prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rowBody : PTm 2 :=
  let u := fstT (var 1)
  let v := sndT (var 1)
  table direction (sndT (sndT (sndT v))) (sndT (fstT u)) (pairT (var 0) (var 1))

def rows (p F S H Y C X Q b m : PTm n) :=
  sequence rowBody (slotCount Q b) (packed p F S H Y C X b m)
ipra_subst rows

theorem rows_at (p F S H Y C X Q b m i a l : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (slotCount Q b)) (ha : Γ ⊢[PRAAx] lt a m)
    (hl : Γ ⊢[PRAAx] lt l F) :
    Γ ⊢[PRAAx] cell (entry (rows p F S H Y C X Q b m) i) a l ≐
      ReplaySource.charge C b i * entry (slope p F S H Y X b m i a) l := by
  have read : Γ ⊢[PRAAx] entry (rows p F S H Y C X Q b m) i ≐
      table direction m F (pairT i (packed p F S H Y C X b m)) := by
    refine (sequence_decode rowBody hi).eqTrans ?_
    ipra_eval [rowBody,packed,subst_table]
  ipra_rw [read] using [subst_cell]
  exact (table_lookup direction _ _ _ _ _ ha hl).eqTrans (direction_at _ _ _ _ _ _ _ _ _ _ _ _)

#print axioms rows_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear
