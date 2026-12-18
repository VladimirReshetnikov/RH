import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalFlagRows
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSingleRaw

/-! # The lower triangle of a product of upper triangular matrices

For j ≤ i the only possible contribution to the (i,j) entry of A B
is A(i,i) B(i,j). This works for arbitrary rational codes. -/

set_option autoImplicit false
set_option maxHeartbeats 470000

namespace LeanProofs.IPRA.Analysis.RationalLocalFlag

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRowSpan (columnData subst_columnData)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalDivision (multiply_rationalEq_congr multiply_zero_left multiply_zero_right
  rationalEq_of_eq rationalEq_refl rationalEq_trans)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalMatrixAlgebra
open RationalRowSpanGaussianEmbedding (columnBody column_body_at combinationAt)
open RationalSumSingle (supportedAt sum_single_raw)
open RationalTriangularDeterminant (upperTriangular)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B m i j k : PTm n}

private theorem vanishes (a : Γ ⊢[PRAAx] reduced A m m) (b : Γ ⊢[PRAAx] reduced B m m)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] le j i)
    (hk : Γ ⊢[PRAAx] lt k m) (ne : Γ ⊢[PRAAx] neg (k ≐ i)) :
    Γ ⊢[PRAAx] multiply (cell A i k) (cell B k j) ≐ scalarZero := by
  ipra_cases lt_or_le k i as [left,right] with [a,b,hi,hj,hk,ne]
  · exact (multiply_rationalEq_congr (reduced_at a hi hk left)
      (rationalEq_refl _)).eqTrans (multiply_zero_left _)
  ipra_cases lt_or_eq_of_le right as [larger,eq] with [b,hj,hk,ne]
  · have h := lt_of_le_of_lt hj larger
    exact (multiply_rationalEq_congr (rationalEq_refl _)
      (reduced_at b hk (lt_of_lt_of_le h (le_of_lt hk)) h)).eqTrans (multiply_zero_right _)
  exact .botE _ (ne.impE eq.eqSymm)

theorem lower_product (a : Γ ⊢[PRAAx] upperTriangular A m)
    (b : Γ ⊢[PRAAx] upperTriangular B m)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] le j i) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul A B m m m) i j)
      (multiply (cell A i i) (cell B i j)) := by
  refine rationalEq_trans (rationalEq_of_eq (matMul_cell _ _ _ _ _ _ _ hi
    (lt_of_le_of_lt hj hi))) ?_
  unfold combinationAt
  refine rationalEq_trans (sum_single_raw _ _ _ _ hi ?_)
    (rationalEq_of_eq (column_body_at _ _ _ _))
  change Γ ⊢[PRAAx] reduced A m m at a
  change Γ ⊢[PRAAx] reduced B m m at b
  unfold supportedAt
  ipra_enter [hk,ne] with [a,b,hi,hj] using [subst_reduced,subst_inst2,subst_entry,
    subst_scalarZero,subst_columnData]
  exact (column_body_at _ _ _ _).eqTrans (vanishes a b hi hj hk ne)

#print axioms lower_product

end LeanProofs.IPRA.Analysis.RationalLocalFlag
