import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRowScales
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantGramMatrix

/-! # A determinant bound from successive row and column minima

First scale the rows using their least prime orders. Scan the columns
of the resulting matrix to recover any additional common factors.
Both costs are signed sums computed from entries. -/

set_option autoImplicit false
set_option maxHeartbeats 980000
set_option maxRecDepth 23500

namespace LeanProofs.IPRA.Analysis.RationalDiagonalMatrix

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianRationalRowIndependence (transpose)
open RationalDeterminantGramMatrix (determinant_transpose)
open RationalDeterminantPrimeFloor (product_value product_nonnegative)
open RationalDiagonalDeterminant (diagonalValuation)
open RationalMatrixProductDeterminant (product)
open RationalPrimeValuation (nonzero value congr_value)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} (p A m : PTm n)

def rowCost : ZT n := diagonalValuation p (rowScales p A m) m

def rowColumnCost : ZT n :=
  let D := diagonal (rowScales p A m) m
  rowCost p A m + rowCost p (transpose (product D A m) m m) m

theorem row_floor (hp : Γ ⊢[PRAAx] prime p) (ha : Γ ⊢[PRAAx] nonzero (determinant A m)) :
    Γ ⊢[PRAAx] zle (ZT.ofNat zero) (rowCost p A m + value p (determinant A m)) := by
  have scan := rowScales_spec p A m hp
  ipra_rcases scan as ⟨nz,eq,integral⟩
  have h := product_nonnegative p _ A m hp nz ha integral
  unfold rowCost
  ipra_zle zsl h with -ZT.toZ_eq eq

theorem row_column_floor (hp : Γ ⊢[PRAAx] prime p) (ha : Γ ⊢[PRAAx] nonzero (determinant A m)) :
    Γ ⊢[PRAAx] zle (ZT.ofNat zero) (rowColumnCost p A m + value p (determinant A m)) := by
  let D := diagonal (rowScales p A m) m
  have scan := rowScales_spec p A m hp
  have scaled := product_value p D A m hp scan.andE₁ ha
  have tr := congr_value p _ _ hp scaled.andE₁ (determinant_transpose _ _)
  have h := row_floor p (transpose (product D A m) m m) m hp tr.andE₁
  unfold rowColumnCost rowCost
  unfold rowCost at h
  ipra_zle zsl h with -ZT.toZ_eq tr.andE₂ - ZT.toZ_eq scaled.andE₂ -
    ZT.toZ_eq scan.andE₂.andE₁

#print axioms row_floor
#print axioms row_column_floor

end LeanProofs.IPRA.Analysis.RationalDiagonalMatrix
