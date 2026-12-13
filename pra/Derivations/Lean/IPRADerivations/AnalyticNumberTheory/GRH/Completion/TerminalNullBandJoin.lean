import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBandSeparation

/-! Pack an internally finite collection of copies of the low prefix, weighted by the high coefficients. -/

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at weighted_coordinate_single)
open HeckeColengthResidueUnitSearch (coordinateVector coordinate_vector_at subst_coordinateVector)
open HeckeColengthResidueAlgebra (product_congr packed_vectors_eq_of_entries)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def joinData (q F W A x : PTm n) := pairT x (pairT (pairT q F) (pairT W A))
ipra_subst joinData

def joinWeight (w : PTm 2) : PTm 2 := inst2 w (var 0) (fstT (var 1))

def joinBand : PTm 2 :=
  let y := sndT (var 1)
  band (fstT (fstT y)) (sndT (fstT y)) (fstT (sndT y)) (sndT (sndT y)) (fstT (sndT y)*var 0)

def joinBands (w : PTm 2) (q F W L A x : PTm n) :=
  weightedVector (joinWeight w) joinBand q F L (joinData q F W A x)
ipra_subst joinBands

theorem join_weight (w : PTm 2) (q F W A x j : PTm n) :
    Γ ⊢[PRAAx] inst2 (joinWeight w) j (joinData q F W A x) ≐ inst2 w j x := by
  ipra_eval [joinWeight,joinData]
  exact congrInst2 w (.eqRefl j) (fst_pair _ _)

theorem join_band (q F W A x j : PTm n) :
    Γ ⊢[PRAAx] inst2 joinBand j (joinData q F W A x) ≐ band q F W A (W*j) := by
  ipra_eval [joinBand,joinData,subst_band]

theorem join_above (w : PTm 2) (q F W L A x l : PTm n) (hl : Γ ⊢[PRAAx] lt l F)
    (high : Γ ⊢[PRAAx] le (W*L) l) :
    Γ ⊢[PRAAx] entry (joinBands w q F W L A x) l ≐ zero := by
  refine weighted_miss _ _ _ _ _ _ _ hl ?_
  ipra_enter [hj] with [hl,high] using [subst_joinData]
  ipra_scope j sh Δ shifting [q,F,W,L,A,x,l]
  exact (entry_congr (join_band _ _ _ _ _ _) (.eqRefl _)).eqTrans
    (band_above q' F' W' A' j l' hl (le_trans (mul_le_mul_left W' hj) high))

#print axioms join_weight
#print axioms join_band
#print axioms join_above

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
