import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMatrixOperations
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianSourceCode

/-! # Unit source normalization fixes every canonical Gaussian table

Normalization rebuilds the rectangular table and normalizes both
coordinates of each Gaussian entry. For a canonical table, including
every embedded rational matrix, even the resulting code is unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular.Span

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCodedMatrixAlgebra
  (canonicalCells canonicalRow canonical_at subst_canonicalCells)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalHorner (canonical_congr)
open RationalDivision (multiply_one_left)
open RationalGaussianEmbedding (scalarOne subst_scalarOne embed_canonical)
open RationalNormalForm (normalize_fixed_point)
open RationalRowSpanGaussianEmbedding (matrix subst_matrix matrix_lookup)
open RationalTableExt (sameCells sameList table_ext)

variable {n : ℕ} {Γ : List (Fm PTm n)} {W N s i j : PTm n}

theorem normalized_one_at (h : Γ ⊢[PRAAx] canonicalCells W N s)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j s) :
    Γ ⊢[PRAAx] cell (normalizedSource scalarOne W N s) i j ≐ cell W i j := by
  have c := canonical_at h hi hj
  exact (normalized_at scalarOne W hi hj).eqTrans
    ((Common.congrPairT
      ((multiply_one_left _).eqTrans (normalize_fixed_point _ c.andE₂.andE₁))
      ((multiply_one_left _).eqTrans (normalize_fixed_point _ c.andE₂.andE₂))).eqTrans c.andE₁.eqSymm)

theorem normalized_one_table (F : PTm 3) (x N s : PTm n)
    (h : Γ ⊢[PRAAx] canonicalCells (GaussianRationalFiberVandermonde.table F N s x) N s) :
    Γ ⊢[PRAAx] normalizedSource scalarOne (GaussianRationalFiberVandermonde.table F N s x) N s ≐ GaussianRationalFiberVandermonde.table F N s x := by
  have e : Γ ⊢[PRAAx] sameCells (normalizedSource scalarOne (GaussianRationalFiberVandermonde.table F N s x) N s)
      (GaussianRationalFiberVandermonde.table F N s x) N s := by
    unfold sameCells sameList
    ipra_enter [hi,hj] with [h] using [subst_normalizedSource,subst_scalarOne,subst_canonicalCells,GaussianRationalFiberVandermonde.subst_table]
    exact normalized_one_at h hi hj
  exact table_ext _ _ _ _ _ _ e

theorem matrix_canonical (A N s : PTm n) :
    Γ ⊢[PRAAx] canonicalCells (matrix A N s) N s := by
  unfold canonicalCells canonicalRow
  ipra_enter [hi,hj] using [subst_matrix]
  exact canonical_congr (matrix_lookup _ _ _ _ _ hi hj) (embed_canonical _)

theorem normalized_one_real (A N s : PTm n) :
    Γ ⊢[PRAAx] normalizedSource scalarOne (matrix A N s) N s ≐ matrix A N s :=
  normalized_one_table RationalRowSpanGaussianEmbedding.matrixBody A N s (matrix_canonical A N s)

#print axioms normalized_one_table
#print axioms normalized_one_real

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular.Span
