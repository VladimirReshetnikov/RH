import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeAxisColumns
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceOrderTables

/-! # Integrality of the tensor unit

The unit of a tensor product is stored as the first column of a
square Kronecker product. Only the first columns of the two inputs
are known to be integral. -/

set_option autoImplicit false
set_option maxHeartbeats 590000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalDeterminantPrimeIntegral (integerRow)
open RationalIntegralBlocks (integerRect subst_integerRect integer_identity integer_at integer_kron)
open RationalLatticeBox (integer_column)
open RationalStarAlgebraTraceForm (stdCol)
open RationalSupMetric (denominatorOf subst_denominatorOf)
open private den_congr from IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralBlocks

variable {n : ℕ} {Γ : List (Fm PTm n)} {x y h k i : PTm n}

private theorem tensor_unit_cell (pos : Γ ⊢[PRAAx] le one (h*k))
    (ix : Γ ⊢[PRAAx] integerRect x h one) (iy : Γ ⊢[PRAAx] integerRect y k one)
    (hi : Γ ⊢[PRAAx] lt i (h*k)) :
    Γ ⊢[PRAAx] denominatorOf (cell (simpleTensor x y h k) i zero) ≐ one := by
  have hx : Γ ⊢[PRAAx] lt (quo zero k) one := lt_congr (quo_zero k).eqSymm (.eqRefl one) (le_refl one)
  have hy : Γ ⊢[PRAAx] lt (rem zero k) one := lt_congr (rem_zero k).eqSymm (.eqRefl one) (le_refl one)
  have col := integer_kron (integer_column ix hx) (integer_column iy hy)
  exact den_congr (tensor_column_at x y (i := zero) pos hi)
    (integer_at col hi (Common.one_le_mul _ _ (le_refl one) (le_refl one)))

theorem integer_tensor (pos : Γ ⊢[PRAAx] le one (h*k))
    (ix : Γ ⊢[PRAAx] integerRect x h one) (iy : Γ ⊢[PRAAx] integerRect y k one) :
    Γ ⊢[PRAAx] integerRect (simpleTensor x y h k) (h*k) one := by
  unfold integerRect integerRow
  ipra_enter [hi,hj] with [pos,ix,iy] using
    [subst_denominatorOf,subst_cell,subst_simpleTensor,subst_integerRect]
  ipra_rw [Order.eq_zero_of_lt_one hj] using [subst_denominatorOf,subst_cell]
  exact tensor_unit_cell pos ix iy hi

namespace TraceOrder

variable {A B : TraceOrder n}

theorem standard_unit (hm : Γ ⊢[PRAAx] le one A.dim) (unit : A.a = stdCol A.dim zero) :
    Γ ⊢[PRAAx] integerRect A.a A.dim one := by
  rw [unit]
  exact integer_column (integer_identity _) hm

theorem tensor_unit (a : Γ ⊢[PRAAx] A.valid) (b : Γ ⊢[PRAAx] B.valid)
    (ix : Γ ⊢[PRAAx] integerRect A.a A.dim one) (iy : Γ ⊢[PRAAx] integerRect B.a B.dim one) :
    Γ ⊢[PRAAx] integerRect (A.tensor B).a (A.tensor B).dim one :=
  integer_tensor (Common.one_le_mul _ _ a.andE₁ b.andE₁) ix iy

#print axioms integer_tensor
#print axioms standard_unit
#print axioms tensor_unit

end TraceOrder
end LeanProofs.IPRA.Analysis.RationalMetricGraph
