import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceOrderTables
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceTensorUnit

/-! # The first standard column of a tensor order

The tensor of two first standard columns is again the first standard
column. A row under comparison already certifies a positive dimension. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph.TraceOrder

open_ipra
open GaussianPolynomialDeterminantTerms (subst_cell)
open RationalArgmin (subst_rationalEq)
open RationalKroneckerProduct (subst_matKron)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (stdCol subst_stdCol)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem unit_vector {a b h k : PTm n}
    (ha : Γ ⊢[PRAAx] matEq a (stdCol h zero) h one)
    (hb : Γ ⊢[PRAAx] matEq b (stdCol k zero) k one)
    (pos : Γ ⊢[PRAAx] lt zero (h*k)) :
    Γ ⊢[PRAAx] matEq (simpleTensor a b h k) (stdCol (h*k) zero) (h*k) one := by
  have e := tensor_standard pos
  ipra_rw [quo_zero k,rem_zero k] at e using [subst_matEq,subst_matKron,subst_stdCol]
  exact matEq_trans (simple_vector a b pos) (matEq_trans (tensor_vectors ha hb) e)

theorem tensor_unit_column (A B : TraceOrder n)
    (ha : Γ ⊢[PRAAx] matEq A.a (stdCol A.dim zero) A.dim one)
    (hb : Γ ⊢[PRAAx] matEq B.a (stdCol B.dim zero) B.dim one) :
    Γ ⊢[PRAAx] matEq (A.tensor B).a (stdCol (A.tensor B).dim zero) (A.tensor B).dim one := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [ha,hb] using [tensor,subst_matEq,subst_simpleTensor,
    subst_stdCol,subst_cell,subst_rationalEq]
  exact matEq_at (unit_vector ha hb (lt_of_le_of_lt (zero_le _) hi)) hi hj

#print axioms tensor_unit_column

end LeanProofs.IPRA.Analysis.RationalMetricGraph.TraceOrder
