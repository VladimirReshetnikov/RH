import IPRADerivations.Algebra.QuadraticRows
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalIntegerNormalization
import IPRADerivations.Core.BlockSum
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Foundations.GuardedTotalization
import IPRADerivations.Foundations.Table

/-! # A quadratic coefficient row as a rational column

The quadratic basis index varies fastest. Each pair of consecutive
entries stores the two signed coefficients at denominator one. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.QBody

open_ipra
open LeanProofs.IPRA.Analysis.RationalIntegerNormalization (normalize subst_normalize)
open LeanProofs.IPRA.Foundations
open GuardedTotalization (sel sel_zero sel_one)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def coordinate (A : QBody) (j k z : PTm n) :=
  sel k (normalize (A.im.val j z) one) (normalize (A.re.val j z) one)

ipra_subst coordinate [sel,subst_normalize,ZB.subst_val]

private def vectorBody (A : QBody) : PTm 3 :=
  coordinate A (quo (var 0) two) (rem (var 0) two) (var 2)

def rowVector (A : QBody) (f x i : PTm n) :=
  Table.table (vectorBody A) (two*f) one (pairT i x)

ipra_subst rowVector [Table.subst_table,subst_pairT]

theorem row_vector_shape (A : QBody) (f x i : PTm n) :
    Γ ⊢[PRAAx] Table.scalarShape (rowVector A f x i) (two*f) one :=
  Table.table_scalar_shape _ _ _ _

private theorem vector_entry (A : QBody) (f x i j k : PTm n)
    (hj : Γ ⊢[PRAAx] lt j f) (hk : Γ ⊢[PRAAx] lt k two) :
    Γ ⊢[PRAAx] Table.cell (rowVector A f x i) (j*two+k) zero ≐ coordinate A j k (pairT i x) := by
  have h := lt_congr (.eqRefl _) (mul_comm f two) (Order.mul_add_lt_mul hj hk)
  refine (Table.table_lookup (vectorBody A) _ one (pairT i x) _ zero h (le_refl one)).eqTrans ?_
  simp only [vectorBody,subst_coordinate,quo,rem,subst_ap2,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,two,one,
    PTm.subst_succ,PTm.subst_zero]
  have d := BlockSum.qr_block (i := j) Common.two_pos hk
  change Γ ⊢[PRAAx] coordinate A (quo (j*two+k) two) (rem (j*two+k) two) (pairT i x) ≐ _
  ipra_rw [d.andE₁,d.andE₂] using [subst_coordinate]

theorem row_vector_at (A : QBody) (f x i j : PTm n) (hj : Γ ⊢[PRAAx] lt j f) :
    Γ ⊢[PRAAx] (Table.cell (rowVector A f x i) (j*two) zero ≐ normalize (A.cell i j x).re one) ⋏
      (Table.cell (rowVector A f x i) (j*two+one) zero ≐ normalize (A.cell i j x).im one) := by
  have r := vector_entry A f x i j zero hj Common.one_le_two
  ipra_rw [add_zero] at r using [Table.subst_cell]
  exact .andI (r.eqTrans (sel_zero (.eqRefl _)))
    ((vector_entry A f x i j one hj (le_refl two)).eqTrans (sel_one (.eqRefl _)))

#print axioms subst_rowVector
#print axioms row_vector_shape
#print axioms row_vector_at

end LeanProofs.IPRA.QBody
