import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalColumnDifference
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTriangularDeterminant
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.FactorOperations.RationalProductPadding

/-! # The determinant of the column difference transformation

The leading entry u is the only diagonal factor that can differ from
one. There is no assumption that the transformation is invertible. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.Analysis.RationalColumnDifference

open_ipra
open GaussianPolynomialDeterminantTerms (subst_cell)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalEq)
open RationalDivision (rationalEq_of_eq rationalEq_trans rationalEq_multiply_one_left)
open RationalFiniteProduct (product_zero product_succ)
open RationalProductLaws (ratProd_cut_at_code)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalTriangularDeterminant
  (upperTriangular upperTriangularRow upper_triangular_determinant diagCellBody)

variable {n : ℕ} {Γ : List (Fm PTm n)} {r : PTm n}

theorem triangular (r u : PTm n) : Γ ⊢[PRAAx] upperTriangular (difference r u) r := by
  unfold upperTriangular upperTriangularRow
  ipra_enter [hi,hj,hji] using [subst_difference]
  exact rationalEq_of_eq (below _ hi hj hji)

theorem determinant_difference (u : PTm n) (hr : Γ ⊢[PRAAx] le one r) :
    Γ ⊢[PRAAx] rationalEq (determinant (difference r u) r) u := by
  let A := difference r u
  have cut := ratProd_cut_at_code diagCellBody A hr (by
    unfold A
    ipra_enter [hj,pos] using [subst_difference,one,PTm.subst_succ,PTm.subst_zero]
    simp only [diagCellBody,inst2,subst_cell,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
    exact rationalEq_of_eq (diagonal _ hj pos))
  have read : Γ ⊢[PRAAx] inst2 diagCellBody zero A ≐ u := by
    simp only [diagCellBody,inst2,subst_cell,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
    exact corner u hr
  refine rationalEq_trans (upper_triangular_determinant A r (triangular _ _)) ?_
  refine rationalEq_trans (rationalEq_of_eq ?_) (rationalEq_multiply_one_left u)
  exact cut.eqTrans ((product_succ diagCellBody zero A).eqTrans
    (multiply_congr (product_zero diagCellBody A) read))

#print axioms triangular
#print axioms determinant_difference

end LeanProofs.IPRA.Analysis.RationalColumnDifference
