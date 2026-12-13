import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPivotVector

/-! Represent a polynomial by its monomial sum with an offset of u steps. A coordinate missed by every exponent receives zero. -/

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

def shiftData (q F W A d u : PTm n) :=
  pairT (pairT q (pairT A d)) (pairT (pairT F W) u)
ipra_subst shiftData

def shiftWeight : PTm 2 :=
  let r := fstT (var 1)
  integerLift (fstT r) (exponentCoefficient (fstT (sndT r)) (sndT (sndT r)) (var 0))

def shiftCell : PTm 2 :=
  let r := sndT (var 1)
  coordinateVector (fstT (fstT r)) (sndT (fstT r) * (sndT r + var 0))

def shiftSum (q F W A d u : PTm n) :=
  weightedVector shiftWeight shiftCell q F (succ d) (shiftData q F W A d u)
ipra_subst shiftSum

theorem shift_weight (q F W A d u i : PTm n) :
    Γ ⊢[PRAAx] inst2 shiftWeight i (shiftData q F W A d u) ≐
      integerLift q (exponentCoefficient A d i) := by
  ipra_eval [shiftWeight,shiftData,subst_integerLift,subst_exponentCoefficient]

theorem shift_cell (q F W A d u i : PTm n) :
    Γ ⊢[PRAAx] inst2 shiftCell i (shiftData q F W A d u) ≐ coordinateVector F (W*(u+i)) := by
  ipra_eval [shiftCell,shiftData,subst_coordinateVector]

theorem shift_entry (q F W A d u i l : PTm n) (hl : Γ ⊢[PRAAx] lt l F) :
    Γ ⊢[PRAAx] entry (inst2 shiftCell i (shiftData q F W A d u)) l ≐ eqb l (W*(u+i)) :=
  (entry_congr (shift_cell _ _ _ _ _ _ _) (.eqRefl _)).eqTrans (coordinate_vector_at _ _ _ hl)

theorem weighted_miss (w t : PTm 2) (q F N x l : PTm n) (hl : Γ ⊢[PRAAx] lt l F)
    (miss : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      entry (inst2 t (var 0) (Syn.shift x)) (Syn.shift l) ≐ zero)) :
    Γ ⊢[PRAAx] entry (weightedVector w t q F N x) l ≐ zero := by
  refine (weighted_vector_at _ _ _ _ _ _ _ hl).eqTrans ?_
  unfold weightedCoordinate
  refine (congrAp2 remF (sum_zero_of_bounded _ _ _ ?_) (.eqRefl _)).eqTrans (rem_zero _)
  ipra_enter [hi]
  exact (coordinate_body_at w t _ _ _).eqTrans (mul_eq_zero_of_right (miss.allOpen.wk.impE hi))

#print axioms shift_weight
#print axioms shift_cell
#print axioms shift_entry
#print axioms weighted_miss

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
