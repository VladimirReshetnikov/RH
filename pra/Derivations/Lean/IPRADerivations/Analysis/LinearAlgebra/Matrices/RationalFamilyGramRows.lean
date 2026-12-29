import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFamilyCombinations
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalHilbertSchmidtZero
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSectionRows

/-! # Solving the Gram equations for a family of operators

Any relation annihilated by the Gram matrix gives a combination of
squared norm zero. Testing it against arbitrary operators gives the
same relation on every cross Gram matrix. This yields a simultaneous
solution even for a dependent family. -/

set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies

open_ipra
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalRowIndependence (transpose)
open RationalArgmin (subst_rationalEq eq_le)
open RationalBlockTriangular (zeroMat zeroMat_at subst_zeroMat matMul_zero_right)
open RationalDivision (rationalEq_of_eq rationalEq_trans)
open RationalInnerInverse (inRows factor_zero kernel_zero correction)
open RationalMatrixAlgebra
open RationalMatrixTranspose (transpose_transpose)
open RationalMetricTraceInequalities (hsInner_zero_of_norm)
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G H s N y z D : PTm n} {Y Z : PTm 2}

theorem cross_zero_of_gram (X : PTm 2) (x : PTm n)
    (gs : Γ ⊢[PRAAx] symmetric G s) (gp : Γ ⊢[PRAAx] positivePivots G s)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (v : Γ ⊢[PRAAx] matEq (cross Z Z G H s N z z) (zeroMat N N) N N) :
    Γ ⊢[PRAAx] matEq (cross X Z G H s N x z) (zeroMat N N) N N := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [gs,gp,hs,hp,v] using [subst_symmetric,subst_positivePivots,subst_matEq,
    subst_cell,subst_rationalEq,subst_cross,subst_zeroMat]
  have dj := rationalEq_trans (rationalEq_of_eq (cross_at _ _ _ _ _ _ _ hj hj).eqSymm)
    (rationalEq_trans (matEq_at v hj hj) (rationalEq_of_eq (zeroMat_at _ _ _ _ hj hj)))
  refine rationalEq_trans (rationalEq_of_eq (cross_at _ _ _ _ _ _ _ hi hj)) ?_
  exact rationalEq_trans (hsInner_zero_of_norm _ gs gp hs hp (eq_le dj))
    (rationalEq_of_eq (zeroMat_at _ _ _ _ hi hj).eqSymm)

private theorem cross_combination (X : PTm 2) (x : PTm n)
    (gs : Γ ⊢[PRAAx] symmetric G s) (hs : Γ ⊢[PRAAx] symmetric H s)
    (hp : Γ ⊢[PRAAx] positivePivots H s)
    (v : Γ ⊢[PRAAx] mixes Y Z (transpose D N N) s N y z) :
    Γ ⊢[PRAAx] matEq (cross X Z G H s N x z) (matMul (cross X Y G H s N x y) D N N N) N N :=
  matEq_trans (right_combination X x gs hs hp v)
    (matMul_congr_right _ _ _ _ (transpose_transpose _ _ _))

theorem cross_kill (X : PTm 2) (x : PTm n)
    (gs : Γ ⊢[PRAAx] symmetric G s) (gp : Γ ⊢[PRAAx] positivePivots G s)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (v : Γ ⊢[PRAAx] matEq (matMul (cross Y Y G H s N y y) D N N N) (zeroMat N N) N N) :
    Γ ⊢[PRAAx] matEq (matMul (cross X Y G H s N x y) D N N N) (zeroMat N N) N N := by
  let M := transpose D N N
  have h := combination_mixes (Γ := Γ) Y M s N y
  have yz := matEq_trans (cross_combination Y y gs hs hp h) v
  have zz := matEq_trans (left_action (combination Y) (combinationData M s N y) gs hs hp h)
    (matEq_trans (matMul_congr_right M N N N yz) (matMul_zero_right _ _ _ _))
  exact matEq_trans (matEq_symm (cross_combination X x gs hs hp h))
    (cross_zero_of_gram X x gs gp hs hp zz)

theorem cross_rows (X Y : PTm 2) (N x y : PTm n)
    (gs : Γ ⊢[PRAAx] symmetric G s) (gp : Γ ⊢[PRAAx] positivePivots G s)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s) :
    Γ ⊢[PRAAx] inRows (cross Y Y G H s N y y) (cross X Y G H s N x y) N N N :=
  factor_zero (cross_kill X x gs gp hs hp (kernel_zero _ _ _))

def fit (X Y : PTm 2) (G H s N x y : PTm n) :=
  correction (cross X Y G H s N x y) (cross Y Y G H s N y y) N N N

ipra_subst fit [RationalInnerInverse.subst_correction,subst_cross]

theorem fit_cross (X Y : PTm 2) (N x y : PTm n)
    (gs : Γ ⊢[PRAAx] symmetric G s) (gp : Γ ⊢[PRAAx] positivePivots G s)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s) :
    Γ ⊢[PRAAx] matEq (cross (combination Y) Y G H s N (combinationData (fit X Y G H s N x y) s N y) y)
      (cross X Y G H s N x y) N N :=
  matEq_trans (left_action Y y gs hs hp (combination_mixes Y _ s N y))
    (matEq_symm (cross_rows X Y N x y gs gp hs hp))

#print axioms cross_zero_of_gram
#print axioms cross_kill
#print axioms cross_rows
#print axioms fit_cross

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies
