import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSparseShift

/-! The shifted sum reads the integer coefficient at each translated exponent, even above the stored degree. The positive spacing makes the contributing index unique. -/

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

private theorem shift_injective {W u i j : PTm n} (hw : Γ ⊢[PRAAx] le one W)
    (eq : Γ ⊢[PRAAx] W*(u+i) ≐ W*(u+j)) : Γ ⊢[PRAAx] j ≐ i := by
  have h := Common.mul_cancel_eq (Common.pos_of_one_le hw) eq
  exact (add_monus' j u).eqSymm.eqTrans
    ((congrMonus h.eqSymm (.eqRefl u)).eqTrans (add_monus' i u))

theorem shift_read (q F W A d u i : PTm n) (hw : Γ ⊢[PRAAx] le one W)
    (hl : Γ ⊢[PRAAx] lt (W*(u+i)) F) :
    Γ ⊢[PRAAx] entry (shiftSum q F W A d u) (W*(u+i)) ≐
      rem (integerLift q (exponentCoefficient A d i)) q := by
  ipra_cases (lt_or_le d i) as [high,inside] with [hw,hl]
  · ipra_rw [exponent_outside _ _ _ high,integer_lift_zero,rem_zero] using [subst_integerLift]
    refine weighted_miss _ _ _ _ _ _ _ hl ?_
    ipra_enter [hj] with [hw,hl,high] using [subst_shiftData]
    refine (shift_entry _ _ _ _ _ _ _ _ hl).eqTrans (eqb_of_ne (.impI ?_))
    exact (Common.ne_of_lt (lt_of_le_of_lt (Common.le_of_lt_succ hj) high)).wk.impE
      (shift_injective hw.wk Prf.hyp0)
  · have tip := (shift_entry (Γ := _ ) q F W A d u i _ hl).eqTrans (eqb_of_eq (.eqRefl _))
    refine (weighted_vector_at _ _ _ _ _ _ _ hl).eqTrans ?_
    refine (weighted_coordinate_single _ _ _ _ _ _ i (Order.lt_succ_of_le inside) ?_).eqTrans ?_
    · ipra_enter [_hj,ne] with [hw,hl] using [subst_shiftData]
      refine (shift_entry _ _ _ _ _ _ _ _ hl).eqTrans (eqb_of_ne (.impI ?_))
      exact ne.wk.impE (shift_injective hw.wk Prf.hyp0)
    · exact congrAp2 remF ((congrMul (shift_weight _ _ _ _ _ _ _) tip).eqTrans
        (Common.mul_one_right _)) (.eqRefl _)

#print axioms shift_read

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
