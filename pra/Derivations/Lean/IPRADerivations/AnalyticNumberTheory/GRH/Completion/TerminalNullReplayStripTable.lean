import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftDualTableFlip

/-! Restrict a linear substitution to the source cells at one place and row. Reduce each coefficient in the lift before taking powers. -/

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

def stripBody : PTm 3 :=
  let x := fstT (var 2)
  let y := sndT (var 2)
  let j := address (fstT (sndT x)) (sndT (sndT x)) (fstT (fstT y)) (sndT (fstT y)) (var 1)
  scalarVector (fstT (fstT x)) (sndT (fstT x)) one (cell (sndT y) j (var 0))

def strip (q F A Q b m s r : PTm n) :=
  table stripBody (slotCount Q b) m
    (pairT (pairT (pairT q F) (pairT b m)) (pairT (pairT s r) A))
ipra_subst strip

theorem strip_at (q F A Q b m s r i k l : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (slotCount Q b)) (hk : Γ ⊢[PRAAx] lt k m)
    (hl : Γ ⊢[PRAAx] lt l F) :
    Γ ⊢[PRAAx] entry (cell (strip q F A Q b m s r) i k) l ≐
      rem (entry (cell A (address b m s r k) i) l) q := by
  have v : Γ ⊢[PRAAx] cell (strip q F A Q b m s r) i k ≐
      scalarVector q F one (cell A (address b m s r k) i) := by
    refine (table_lookup stripBody _ _ _ _ _ hi hk).eqTrans ?_
    ipra_eval [stripBody,subst_scalarVector,subst_address,subst_cell]
  refine (entry_congr v (.eqRefl _)).eqTrans ((scalar_vector_at _ _ _ _ _ hl).eqTrans ?_)
  ipra_rw [one_mul]

theorem strip_flip (q F R Q b m s r i k l : PTm n)
    (hs : Γ ⊢[PRAAx] lt s Q) (hr : Γ ⊢[PRAAx] lt r b)
    (hi : Γ ⊢[PRAAx] lt i (slotCount Q b)) (hk : Γ ⊢[PRAAx] lt k m)
    (hl : Γ ⊢[PRAAx] lt l F) :
    let A := flipMatrix R (slotCount Q b) (volume Q b m)
    Γ ⊢[PRAAx] entry (cell (strip q F A Q b m s r) i k) l ≐
      rem (entry (cell R i (address b m s r k)) l) q := by
  intro A
  refine (strip_at _ _ _ _ _ _ _ _ _ _ _ hi hk hl).eqTrans ?_
  exact congrAp2 remF (entry_congr (transpose_lookup _ _ _ _ _
    (MinorSubst.address_lt _ _ _ _ _ _ hs hr hk) hi) (.eqRefl l)) (.eqRefl q)

#print axioms strip_at
#print axioms strip_flip

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear
