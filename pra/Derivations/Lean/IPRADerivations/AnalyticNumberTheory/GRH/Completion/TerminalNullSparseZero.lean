import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSparseShift

/-! Every coordinate below the offset or between two multiples of the spacing vanishes. -/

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

theorem shift_before (q F W A d u k : PTm n) (hw : Γ ⊢[PRAAx] le one W)
    (hl : Γ ⊢[PRAAx] lt (W*k) F) (hk : Γ ⊢[PRAAx] lt k u) :
    Γ ⊢[PRAAx] entry (shiftSum q F W A d u) (W*k) ≐ zero := by
  refine weighted_miss _ _ _ _ _ _ _ hl ?_
  ipra_enter [_hi] with [hw,hl,hk] using [subst_shiftData]
  refine (shift_entry _ _ _ _ _ _ _ _ hl).eqTrans (eqb_of_ne ?_)
  exact Common.ne_of_lt (Order.mul_lt_mul_left hw (lt_of_lt_of_le hk (le_add_right _ _)))

theorem shift_gap (q F W A d u l : PTm n) (hw : Γ ⊢[PRAAx] le one W)
    (hl : Γ ⊢[PRAAx] lt l F) (miss : Γ ⊢[PRAAx] neg (rem l W ≐ zero)) :
    Γ ⊢[PRAAx] entry (shiftSum q F W A d u) l ≐ zero := by
  refine weighted_miss _ _ _ _ _ _ _ hl ?_
  ipra_enter [_hi] with [hw,hl,miss] using [subst_shiftData]
  refine (shift_entry _ _ _ _ _ _ _ _ hl).eqTrans (eqb_of_ne (.impI (miss.wk.impE ?_)))
  refine (congrAp2 remF (Prf.hyp0.eqTrans (zero_add _).eqSymm) (.eqRefl _)).eqTrans ?_
  exact (Division.div_mod_add_mul (Common.pos_of_one_le hw.wk)).andE₂.eqTrans (rem_zero _)

#print axioms shift_before
#print axioms shift_gap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
