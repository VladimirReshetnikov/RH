import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSparseOrigin

/-! The convolution is a weighted sum of translated copies of the second polynomial. Keep the first coefficient as a signed integer weight until the final reduction. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianRationalLowCoefficientConvolution
  (exponentCoefficient subst_exponentCoefficient exponent_outside)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at
  weightedCoordinate coordinateBody coordinate_body_at weighted_coordinate_single)
open HeckeColengthResidueUnitSearch (coordinateVector coordinate_vector_at subst_coordinateVector)
open HeckeColengthResidueAlgebra (product_congr packed_vectors_eq_of_entries)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def sparseData (q F W A B d e : PTm n) :=
  pairT (shiftData q F W A d zero) (pairT B e)
ipra_subst sparseData

def sparseWeight : PTm 2 :=
  inst2 shiftWeight (var 0) (fstT (var 1))

def sparseRow : PTm 2 :=
  let h := fstT (var 1)
  let r := fstT (sndT h)
  let s := sndT (var 1)
  shiftSum (fstT (fstT h)) (fstT r) (sndT r) (fstT s) (sndT s) (var 0)

def sparseRows (q F W A B d e : PTm n) :=
  weightedVector sparseWeight sparseRow q F (succ d) (sparseData q F W A B d e)
ipra_subst sparseRows

theorem sparse_weight (q F W A B d e i : PTm n) :
    Γ ⊢[PRAAx] inst2 sparseWeight i (sparseData q F W A B d e) ≐
      integerLift q (exponentCoefficient A d i) := by
  ipra_eval [sparseWeight,sparseData,shiftWeight,shiftData,subst_integerLift,subst_exponentCoefficient]

theorem sparse_row (q F W A B d e i : PTm n) :
    Γ ⊢[PRAAx] inst2 sparseRow i (sparseData q F W A B d e) ≐ shiftSum q F W B e i := by
  ipra_eval [sparseRow,sparseData,shiftData,subst_shiftSum]

theorem sparse_gap (q F W A B d e l : PTm n) (hw : Γ ⊢[PRAAx] le one W)
    (hl : Γ ⊢[PRAAx] lt l F) (miss : Γ ⊢[PRAAx] neg (rem l W ≐ zero)) :
    Γ ⊢[PRAAx] entry (sparseRows q F W A B d e) l ≐ zero := by
  refine weighted_miss _ _ _ _ _ _ _ hl ?_
  ipra_enter [_hi] with [hw,hl,miss] using [subst_sparseData]
  exact (entry_congr (sparse_row _ _ _ _ _ _ _ _) (.eqRefl _)).eqTrans
    (shift_gap _ _ _ _ _ _ _ hw hl miss)

#print axioms sparse_weight
#print axioms sparse_row
#print axioms sparse_gap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
