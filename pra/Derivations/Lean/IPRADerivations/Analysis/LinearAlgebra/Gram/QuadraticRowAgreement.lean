import IPRADerivations.Algebra.QuadraticIntertwiningEquality
import IPRADerivations.Analysis.LinearAlgebra.Gram.QuadraticRowVector
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMatrixAlgebra
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalRepresentationOrder
import IPRADerivations.Foundations.BackwardViability
import IPRADerivations.Foundations.BlockCoordinates

/-! # Equality of quadratic rows and their rational columns

Interleaving the coefficients preserves and reflects equality of rows.
Both tests compare values and allow different signed presentations. -/

set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.QBody

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations
open BackwardViability (bit_of_lt_two)
open RationalArgmin (rationalEq subst_rationalEq rationalEq_congr)
open RationalDivision (rationalEq_of_eq)
open RationalIntegerNormalization (normalize normalize_preserves_value)
open RationalMatrixAlgebra (matEq matEqRow subst_matEq matEq_at)
open RationalRepresentationOrder (zt_eq_of_rationalEq_repr)
open RationalSignedInteger (normalize_one_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem same_entry (A B : QBody) (f x y k r : PTm n)
    (h : Γ ⊢[PRAAx] agreesRow A B f x y k) (hr : Γ ⊢[PRAAx] lt r (two*f)) :
    Γ ⊢[PRAAx] Table.cell (rowVector A f x k) r zero ≐ Table.cell (rowVector B f y k) r zero := by
  have bound := Division.quo_lt_of_lt_mul Common.two_pos hr
  have pair : Γ ⊢[PRAAx] agreesEntry A B x y k (quo r two) := by
    ipra_elim h at (quo r two) with [bound] using [agreesRow,subst_agreesEntry]
  have a := row_vector_at A f x k (quo r two) bound
  have b := row_vector_at B f y k (quo r two) bound
  ipra_rw [BlockCoordinates.coordinate r two Common.one_le_two]
    using [Table.subst_cell]
  ipra_rcases bit_of_lt_two (div_mod_at (x := r) Common.two_pos).andE₂ as lo | hi with [a,b,pair]
  · ipra_rw [lo,add_zero] using [Table.subst_cell]
    exact a.andE₁.eqTrans ((normalize_one_congr pair.andE₁).eqTrans b.andE₁.eqSymm)
  · ipra_rw [hi] using [Table.subst_cell]
    exact a.andE₂.eqTrans ((normalize_one_congr pair.andE₂).eqTrans b.andE₂.eqSymm)

theorem row_vector_of_agrees_row (A B : QBody) (f x y k : PTm n)
    (h : Γ ⊢[PRAAx] agreesRow A B f x y k) :
    Γ ⊢[PRAAx] matEq (rowVector A f x k) (rowVector B f y k) (two*f) one := by
  unfold matEq matEqRow
  ipra_enter [hr,hc] with [h] using [subst_agreesRow,subst_rowVector,subst_rationalEq,Table.subst_cell]
  ipra_rw [Order.eq_zero_of_lt_one hc] using [subst_rationalEq,Table.subst_cell]
  exact rationalEq_of_eq (same_entry A B _ _ _ _ _ h hr)

theorem row_vector_agrees (A B : QBody) (M f x y k : PTm n)
    (h : Γ ⊢[PRAAx] agrees A B M f x y) (hk : Γ ⊢[PRAAx] lt k M) :
    Γ ⊢[PRAAx] matEq (rowVector A f x k) (rowVector B f y k) (two*f) one := by
  apply row_vector_of_agrees_row
  ipra_elim h at k with [hk] using [agrees,subst_agreesRow]

private theorem eq_of_normalized {a b : ZT n}
    (e : Γ ⊢[PRAAx] rationalEq (normalize a one) (normalize b one)) :
    Γ ⊢[PRAAx] ZT.eq a b := by
  have h := zt_eq_of_rationalEq_repr (normalize_preserves_value a one (le_refl one))
    (normalize_preserves_value b one (le_refl one)) e
  ipra_zlc h

theorem agrees_row_of_vector (A B : QBody) (f x y k : PTm n)
    (e : Γ ⊢[PRAAx] matEq (rowVector A f x k) (rowVector B f y k) (two*f) one) :
    Γ ⊢[PRAAx] agreesRow A B f x y k := by
  unfold agreesRow
  ipra_enter [hj] with [e] using [subst_agreesEntry,subst_matEq,subst_rowVector]
  ipra_scope j sh Δ shifting [f,x,y,k]
  have a := row_vector_at A f' x' k' j hj
  have b := row_vector_at B f' y' k' j hj
  have lo := lt_congr (.eqRefl _) (mul_comm f' two) (Order.mul_lt_mul_right Common.one_le_two hj)
  have hi := lt_congr (.eqRefl _) (mul_comm f' two) (Order.mul_add_lt_mul hj (le_refl two))
  have pos : Δ ⊢[PRAAx] lt zero one := le_refl one
  exact .andI (eq_of_normalized (rationalEq_congr a.andE₁ b.andE₁ (matEq_at e lo pos)))
    (eq_of_normalized (rationalEq_congr a.andE₂ b.andE₂ (matEq_at e hi pos)))

#print axioms row_vector_of_agrees_row
#print axioms row_vector_agrees
#print axioms agrees_row_of_vector

end LeanProofs.IPRA.QBody
