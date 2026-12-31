import IPRADerivations.Analysis.LinearAlgebra.Gram.QuadraticRowEnergy
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalHadamardCap
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockAlgebraLiftExchange
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPositiveDefiniteEquivalence

/-! # Diagonal bounds for a repeated metric

The inverse of a block metric repeats the inverse of one block.
Each diagonal comparison thus reduces to the index within that block. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalStarAlgebraTraceForm

open_ipra
open LeanProofs.IPRA.QBody (unitDual)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalEq subst_rationalLE)
open RationalBlockAlgebraLiftExchange (ratInv_blockMetric)
open RationalDeterminantOrder (diagLe subst_diagLe diagLe_at diagLe_congr)
open RationalDivision (rationalEq_of_eq rationalEq_symm rationalEq_trans rationalEq_multiply_one_left)
open RationalKroneckerProduct (matKron_at matKron_id symmetric_matKron kron_quo_lt lt_factor_right)
open RationalMatrixAlgebra (identityMat identityMat_diag matEq_symm)
open RationalOrderLaws (rationalLE_of_rationalEq)
open RationalPositiveDefiniteEquivalence (positivePivots_blockMetric symmetric_identityMat)
open RationalSymmetricFactorization (symmetric_positive_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B H U h i : PTm n}

theorem block_metric_diagonal (A : PTm n) (hi : Γ ⊢[PRAAx] lt i (U*h)) :
    Γ ⊢[PRAAx] rationalEq (cell (blockMetric A U h) i i) (cell A (rem i h) (rem i h)) := by
  have q := kron_quo_lt hi
  have e := (matKron_at (identityMat U) A U U h h i i hi hi).eqTrans
    (multiply_congr (identityMat_diag U _ _ q q (.eqRefl _)) (.eqRefl _))
  exact rationalEq_trans (rationalEq_of_eq e) (rationalEq_multiply_one_left _)

theorem block_diag_le (U : PTm n) (d : Γ ⊢[PRAAx] diagLe A B h) :
    Γ ⊢[PRAAx] diagLe (blockMetric A U h) (blockMetric B U h) (U*h) := by
  unfold diagLe
  ipra_enter [hi] with [d] using [subst_diagLe,subst_blockMetric,subst_cell,subst_rationalLE]
  exact rationalLE_of_rationalEq (rationalEq_symm (block_metric_diagonal _ hi))
    (rationalEq_symm (block_metric_diagonal _ hi))
    (diagLe_at d (div_mod_at (x := var 0) (lt_factor_right hi)).andE₂)

theorem block_unit_dual (U : PTm n) (d : Γ ⊢[PRAAx] unitDual H h) :
    Γ ⊢[PRAAx] unitDual (blockMetric H U h) (U*h) := by
  have nz := symmetric_positive_nonzero H h d.andE₁ d.andE₂.andE₁
  exact .andI (symmetric_matKron _ _ _ _ (symmetric_identityMat U) d.andE₁)
    (.andI (positivePivots_blockMetric H U h d.andE₁ d.andE₂.andE₁)
      (diagLe_congr (matEq_symm (ratInv_blockMetric H U h nz)) (matKron_id U h)
        (block_diag_le U d.andE₂.andE₂)))

#print axioms block_metric_diagonal
#print axioms block_diag_le
#print axioms block_unit_dual

end LeanProofs.IPRA.Analysis.RationalStarAlgebraTraceForm
