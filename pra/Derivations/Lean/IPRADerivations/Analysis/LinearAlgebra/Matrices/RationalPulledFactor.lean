import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRowSection

/-! # Pulling a factorization back along two coordinate maps

Rows and columns may repeat independently. A factorization of the
original table retains its inner dimension on the larger grid. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalCoordinateProjection

open_ipra

open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalRowIndependence (transpose transpose_lookup)
open RationalArgmin (rationalEq)
open RationalDivision (rationalEq_of_eq rationalEq_trans rationalEq_symm)
open RationalMatrixAlgebra
open RationalMatrixTranspose (transpose_matMul transpose_transpose)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q r : PTm 2}
  {M N m k i j s u v T B C : PTm n}

theorem pullback_column_at (A : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j N)
    (b : Γ ⊢[PRAAx] lt (inst2 r j v) k) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul A (columns r N k v) m k N) i j)
      (cell A i (inst2 r j v)) := by
  have back := matEq_trans (Γ := Γ) (transpose_matMul A (columns r N k v) m k N)
    (matMul_congr_left (transpose A m k) N k m (transpose_transpose (rows r N k v) N k))
  refine rationalEq_trans (rationalEq_of_eq (transpose_lookup _ _ _ _ _ hj hi).eqSymm)
    (rationalEq_trans (matEq_at back hj hi) ?_)
  exact rationalEq_trans (pullback_at _ hj hi b) (rationalEq_of_eq (transpose_lookup _ _ _ _ _ b hi))

theorem pullback_factor_at (factor : Γ ⊢[PRAAx] matEq (matMul B C m s k) T m k)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N)
    (a : Γ ⊢[PRAAx] lt (inst2 q i u) m) (b : Γ ⊢[PRAAx] lt (inst2 r j v) k) :
    let X := matMul (rows q M m u) B M m s
    let Y := matMul C (columns r N k v) s k N
    Γ ⊢[PRAAx] rationalEq (cell (matMul X Y M s N) i j) (cell T (inst2 q i u) (inst2 r j v)) := by
  intro X Y
  have left := matMul_assoc (Γ := Γ) (rows q M m u) B Y M m s N
  have right := matMul_assoc (Γ := Γ) B C (columns r N k v) m s k N
  refine rationalEq_trans (matEq_at left hi hj) (rationalEq_trans (pullback_at _ hi hj a) ?_)
  refine rationalEq_trans (rationalEq_symm (matEq_at right a hj)) ?_
  exact rationalEq_trans (pullback_column_at _ a hj b) (matEq_at factor a b)

#print axioms pullback_column_at
#print axioms pullback_factor_at

end LeanProofs.IPRA.Analysis.RationalCoordinateProjection
