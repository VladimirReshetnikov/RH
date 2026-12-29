import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFamilyGramLeft
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixTranspose

/-! # Change of either family in a cross Gram matrix

An arbitrary matrix of coefficients acts on the second index by
right multiplication by its transpose. All entries are computed
in the given metrics. -/

set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies

open_ipra
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalRowIndependence (transpose subst_transpose transpose_lookup)
open RationalArgmin (subst_rationalEq)
open RationalDivision (rationalEq_of_eq)
open RationalMatrixAlgebra
open RationalMatrixTranspose (transpose_congr_matEq transpose_matMul)
open RationalMetricTraceInequalities (hsInner_symm)
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots
  symmetric_positive_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G H M s N x y z : PTm n} {X Y Z : PTm 2}

def combinationData (M s N x : PTm n) := pairT (pairT M s) (pairT N x)

def combination (X : PTm 2) : PTm 2 :=
  mix X (fstT (fstT (var 1))) (sndT (fstT (var 1))) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)

ipra_subst combinationData [subst_pairT]

theorem combination_at (X : PTm 2) (M s N x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (combination X) i (combinationData M s N x) ≐ mix X M s N x i := by
  unfold combinationData
  ipra_eval! [combination,subst_mix]

theorem combination_mixes (X : PTm 2) (M s N x : PTm n) :
    Γ ⊢[PRAAx] mixes X (combination X) M s N x (combinationData M s N x) := by
  unfold mixes
  ipra_enter [_hi] using [subst_matEq,subst_inst2,subst_mix,subst_combinationData]
  exact matEq_of_eq (combination_at _ _ _ _ _ _)

theorem transpose_cross (X Y : PTm 2) (N x y : PTm n)
    (gs : Γ ⊢[PRAAx] symmetric G s) (hs : Γ ⊢[PRAAx] symmetric H s)
    (hp : Γ ⊢[PRAAx] positivePivots H s) :
    Γ ⊢[PRAAx] matEq (transpose (cross X Y G H s N x y) N N) (cross Y X G H s N y x) N N := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [gs,hs,hp] using [subst_symmetric,subst_positivePivots,subst_cell,
    subst_rationalEq,subst_transpose,subst_cross]
  apply rationalEq_of_eq
  exact ipra_chain [transpose_lookup _ _ _ _ _ hi hj, cross_at _ _ _ _ _ _ _ hj hi,
    hsInner_symm _ _ _ _ _ _ gs hs (symmetric_positive_nonzero _ _ hs hp),
    ← cross_at _ _ _ _ _ _ _ hi hj]

theorem right_combination (X : PTm 2) (x : PTm n)
    (gs : Γ ⊢[PRAAx] symmetric G s) (hs : Γ ⊢[PRAAx] symmetric H s)
    (hp : Γ ⊢[PRAAx] positivePivots H s)
    (h : Γ ⊢[PRAAx] mixes Y Z M s N y z) :
    Γ ⊢[PRAAx] matEq (cross X Z G H s N x z)
      (matMul (cross X Y G H s N x y) (transpose M N N) N N N) N N :=
  ipra_chain matEq_trans [matEq_symm (transpose_cross _ _ _ _ _ gs hs hp),
    transpose_congr_matEq (left_action X x gs hs hp h), transpose_matMul _ _ _ _ _,
    matMul_congr_left _ _ _ _ (transpose_cross _ _ _ _ _ gs hs hp)]

#print axioms combination_at
#print axioms combination_mixes
#print axioms transpose_cross
#print axioms right_combination

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies
