import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayLinearIncidence

/-! Evaluate the original variables at the same Kronecker point, each with its own lifted factor. -/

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
open MinorSubst (slotSite slotHeight slotOrdinal subst_slotSite subst_slotHeight subst_slotOrdinal)
open HeckeColengthResidueSums (scalarVector subst_scalarVector scalar_vector_at)
open Primes (prime)
open Fermat (subst_prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def inputBody : PTm 2 :=
  let u := fstT (var 1)
  let v := sndT (var 1)
  scalarVector (fstT (fstT u)) (sndT (fstT u)) (pw (sndT v) (pw (succ (fstT v)) (var 0)))
    (entry (sndT u) (var 0))

def input (q F X U d z : PTm n) :=
  sequence inputBody U (pairT (pairT (pairT q F) X) (pairT d z))
ipra_subst input

theorem input_at (q F X U d z j : PTm n) (hj : Γ ⊢[PRAAx] lt j U) :
    Γ ⊢[PRAAx] entry (input q F X U d z) j ≐
      scalarVector q F (pw z (pw (succ d) j)) (entry X j) := by
  refine (sequence_decode inputBody hj).eqTrans ?_
  ipra_eval [inputBody,subst_scalarVector,subst_entry]

theorem input_cell (q F X Q b m d z i a : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (slotCount Q b)) (ha : Γ ⊢[PRAAx] lt a m) :
    Γ ⊢[PRAAx] cell (ReplaySource.vector (input q F X (volume Q b m) d z) b m
      (slotSite b i) (MinorSubst.slotRow b i)) a zero ≐
      scalarVector q F (pw z (pw (succ d) (linearIndex b m i a))) (entry X (linearIndex b m i a)) :=
  (ReplaySource.vector_at _ _ _ _ _ _ ha).eqTrans (input_at _ _ _ _ _ _ _
    (linear_index_lt _ _ _ _ _ hi ha))

#print axioms input_at
#print axioms input_cell

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear
