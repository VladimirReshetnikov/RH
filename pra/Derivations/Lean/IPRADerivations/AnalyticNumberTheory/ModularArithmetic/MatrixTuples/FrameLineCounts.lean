import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.FrameFiberCount
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedBasisColumn
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedTranspose

/-! # Linear forms with prescribed values

A frame of k columns in dimension t imposes k independent conditions.
For a coordinate vector the transposed vector is a left inverse. More
generally any row taking value one there is a left inverse, so its
transpose also supplies a frame of length one. -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p t k X Y L b i : PTm n}

theorem frame_value_count (hp : Γ ⊢[PRAAx] le two p) (ht : Γ ⊢[PRAAx] le k t)
    (hL : Γ ⊢[PRAAx] mul p k t k L X ≐ unit p k) (hb : Γ ⊢[PRAAx] lt b (pw p k)) :
    Γ ⊢[PRAAx] frameFiberCount p one t k X b ≐ pw p (monus t k) := by
  refine Common.mul_cancel_eq (Common.pos_of_one_le (pw_one_le (le_trans Common.one_le_two hp) k)) ?_
  refine (IPRA.mul_comm _ _).eqTrans ((frame_fiber_count hp hL hb).eqTrans ?_)
  exact (congrAp2 powF (eq_add_of_le ht) (.eqRefl p)).eqTrans (pw_add _ _ _)

theorem line_value_count (hp : Γ ⊢[PRAAx] le two p) (ht : Γ ⊢[PRAAx] le one t)
    (hL : Γ ⊢[PRAAx] mul p one t one L X ≐ unit p one) (hb : Γ ⊢[PRAAx] lt b p) :
    Γ ⊢[PRAAx] frameFiberCount p one t one X b ≐ pw p (pred t) :=
  (frame_value_count hp ht hL (lt_congr (.eqRefl _) (Common.pw_one p).eqSymm hb)).eqTrans
    (congrAp2 powF ((monus_succ t zero).eqTrans (congrPred (monus_zero t))) (.eqRefl p))

theorem pair_value_count (hp : Γ ⊢[PRAAx] le two p) (ht : Γ ⊢[PRAAx] le two t)
    (hL : Γ ⊢[PRAAx] mul p two t two L X ≐ unit p two) (hb : Γ ⊢[PRAAx] lt b (pw p two)) :
    Γ ⊢[PRAAx] frameFiberCount p one t two X b ≐ pw p (monus t two) :=
  frame_value_count hp ht hL hb

theorem ext_one (hp : Γ ⊢[PRAAx] le one p)
    (hx : Γ ⊢[PRAAx] lt X (size p one one)) (hy : Γ ⊢[PRAAx] lt Y (size p one one))
    (h : Γ ⊢[PRAAx] entry p one X zero zero ≐ entry p one Y zero zero) :
    Γ ⊢[PRAAx] X ≐ Y := by
  refine ext hp hx hy ?_
  unfold agree sameColumn
  ipra_enter [hj,hi] with [h] using [subst_entry]
  ipra_rw [le_antisymm (Order.le_of_lt_succ hi) (zero_le _),
    le_antisymm (Order.le_of_lt_succ hj) (zero_le _)] using [subst_entry]
  exact h

theorem unit_one_of_entry (hp : Γ ⊢[PRAAx] le two p)
    (hx : Γ ⊢[PRAAx] lt X (size p one one)) (h : Γ ⊢[PRAAx] entry p one X zero zero ≐ one) :
    Γ ⊢[PRAAx] X ≐ unit p one := by
  have u := le_trans Common.one_le_two hp
  refine ext_one u hx (unit_lt _ u) (h.eqTrans ?_)
  exact ((unit_at hp (le_refl one) (le_refl one)).eqTrans (eqb_of_eq (.eqRefl zero))).eqSymm

theorem zero_one_of_entry (hp : Γ ⊢[PRAAx] le two p)
    (hx : Γ ⊢[PRAAx] lt X (size p one one)) (h : Γ ⊢[PRAAx] entry p one X zero zero ≐ zero) :
    Γ ⊢[PRAAx] X ≐ zero := by
  have u := le_trans Common.one_le_two hp
  exact ext_one u hx (zero_lt _ _ u) (h.eqTrans (GRH.coef_zero_word u _).eqSymm)

theorem basisColumn_retraction_of_entry (hp : Γ ⊢[PRAAx] le two p) (hi : Γ ⊢[PRAAx] lt i t)
    (hL : Γ ⊢[PRAAx] entry p one L zero i ≐ one) :
    Γ ⊢[PRAAx] mul p one t one L (basisColumn p t i one) ≐ unit p one :=
  unit_one_of_entry hp (mul_lt _ _ _ _ _ (le_trans Common.one_le_two hp))
    ((mul_basis_one L hp (le_refl one) hi).eqTrans hL)

theorem basisColumn_zero_of_entry (hp : Γ ⊢[PRAAx] le two p) (hi : Γ ⊢[PRAAx] lt i t)
    (hL : Γ ⊢[PRAAx] entry p one L zero i ≐ zero) :
    Γ ⊢[PRAAx] mul p one t one L (basisColumn p t i one) ≐ zero :=
  zero_one_of_entry hp (mul_lt _ _ _ _ _ (le_trans Common.one_le_two hp))
    ((mul_basis_one L hp (le_refl one) hi).eqTrans hL)

theorem basisColumn_retraction (hp : Γ ⊢[PRAAx] le two p) (hi : Γ ⊢[PRAAx] lt i t) :
    let X := basisColumn p t i one
    Γ ⊢[PRAAx] mul p one t one (transpose p t one X) X ≐ unit p one := by
  have u := le_trans Common.one_le_two hp
  exact basisColumn_retraction_of_entry hp hi
    ((transpose_at _ u (le_refl one) hi).eqTrans (basisColumn_self u hp hi))

theorem basisColumn_value_count (hp : Γ ⊢[PRAAx] le two p) (hi : Γ ⊢[PRAAx] lt i t)
    (hb : Γ ⊢[PRAAx] lt b p) :
    Γ ⊢[PRAAx] frameFiberCount p one t one (basisColumn p t i one) b ≐ pw p (pred t) :=
  line_value_count hp (le_trans (Common.one_le_succ _) hi) (basisColumn_retraction hp hi) hb

theorem row_value_count (hp : Γ ⊢[PRAAx] le two p) (hi : Γ ⊢[PRAAx] lt i t)
    (hL : Γ ⊢[PRAAx] entry p one L zero i ≐ one) (hb : Γ ⊢[PRAAx] lt b p) :
    Γ ⊢[PRAAx] frameFiberCount p one t one (transpose p one t L) b ≐ pw p (pred t) := by
  have h := basisColumn_retraction_of_entry hp hi hL
  have r := (transpose_mul one t one L (basisColumn p t i one) (le_trans Common.one_le_two hp)).eqSymm
  exact line_value_count hp (le_trans (Common.one_le_succ _) hi)
    (r.eqTrans ((transpose_eq p one one h).eqTrans (transpose_unit one hp))) hb

#print axioms frame_value_count
#print axioms line_value_count
#print axioms pair_value_count
#print axioms basisColumn_zero_of_entry
#print axioms basisColumn_retraction
#print axioms basisColumn_value_count
#print axioms row_value_count

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
