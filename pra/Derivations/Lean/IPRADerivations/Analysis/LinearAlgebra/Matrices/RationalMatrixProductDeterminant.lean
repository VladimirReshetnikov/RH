import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalProductTable
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTableExt
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalScalarDeterminantGaussianEmbedding
import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarDeterminantMultiplication

/-!
# Rational matrix multiplication and its actual determinant

Use the established rational row-combination program on each row of the
left matrix. The entrywise Gaussian embedding carries this producer to
the existing Gaussian matrix product and transfers multiplicativity.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.Analysis.RationalMatrixProductDeterminant

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.Table (cell)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalMatrixFiniteSums (matrixProduct subst_matrixProduct product_lookup)
open RationalRowSpanGaussianEmbedding (matrix matrix_lookup subst_matrix)
open RationalGaussianEmbedding (embed embed_eq_iff embed_multiply)
open GaussianScalarDeterminant (scalarDet subst_scalarDet)
open RationalRectangularProduct (rect subst_rect embedded_dot)
open RationalScalarDeterminantGaussianEmbedding (determinant determinant_embedding)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def product (A B m : PTm n) : PTm n := rect A B m m m
ipra_subst product [subst_rect]

theorem product_cell (A B m i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (product A B m) i j ≐ RationalRowSpanGaussianEmbedding.combinationAt B m (entry A i) j :=
  RationalRectangularProduct.lookup A B m m m i j hi hj

theorem product_cell_embedding (A B m i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m)
    (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] embed (cell (product A B m) i j) ≐
      cell (matrixProduct (matrix A m m) (matrix B m m) m) i j :=
  (embedded_dot A B m m m i j hi hj).eqTrans (product_lookup _ _ _ _ _ hi hj).eqSymm

theorem matrix_product (A B m : PTm n) : Γ ⊢[PRAAx]
    matrix (product A B m) m m ≐ matrixProduct (matrix A m m) (matrix B m m) m := by
  ipra_table_ext [hi,hj] using [subst_product, subst_matrix, subst_matrixProduct]
  exact (matrix_lookup _ _ _ _ _ hi hj).eqTrans (product_cell_embedding _ _ _ _ _ hi hj)

theorem determinant_product (A B m : PTm n) :
    Γ ⊢[PRAAx] RationalArgmin.rationalEq (determinant (product A B m) m)
      (RationalArithmetic.multiply (determinant A m) (determinant B m)) := by
  have h : Γ ⊢[PRAAx] scalarDet (matrix (product A B m) m m) m ≐
      scalarDet (matrixProduct (matrix A m m) (matrix B m m) m) m := by
    ipra_congr (scalarDet (var 0) (var 1) : PTm 2) with [matrix_product A B m, .eqRefl m]
      using [subst_scalarDet]
  have hprod := h.eqTrans
    (GaussianScalarDeterminantMultiplication.scalar_det_multiply (matrix A m m) (matrix B m m) m)
  have eq := (determinant_embedding (product A B m) m).eqTrans (hprod.eqTrans
    ((qmul_congr (determinant_embedding A m).eqSymm (determinant_embedding B m).eqSymm).eqTrans
      (embed_multiply (determinant A m) (determinant B m)).eqSymm))
  exact (embed_eq_iff _ _).iffMp eq

end LeanProofs.IPRA.Analysis.RationalMatrixProductDeterminant
