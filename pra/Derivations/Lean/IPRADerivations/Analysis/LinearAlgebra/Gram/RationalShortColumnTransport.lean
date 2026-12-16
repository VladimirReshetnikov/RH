import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalShortDifference
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelTail

/-! # Applying the lattice separation bound to a column -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.Analysis.RationalLatticeBox

open_ipra
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalSyntheticBounds (natCode)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalEq_congr subst_rationalEq rationalLE)
open RationalBlockTriangular (zeroMat)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalDivision (subtract_congr)
open RationalIntegralBlocks (integerRect)
open RationalKernelTail (integer_submatrix)
open RationalLocalInversion (scaleMat scaleMat_at subst_scaleMat)
open RationalMatrixAlgebra (matEq matEqRow matEq_at subst_matEq)
open RationalMatrixTraceAndProjectors (matSub matSub_at subst_matSub)
open RationalOrthogonalBasis (colVec colVec_at subst_colVec)
open RationalPositiveDefiniteInverse (quadForm)
open RationalSymmetricFactorization (symmetric positivePivots)
open private lt_one_eq_zero from IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis

variable {n : ℕ} {Γ : List (Fm PTm n)} {G X Y Z m r M T i : PTm n}

theorem scaled_difference_column {s : PTm n} (hi : Γ ⊢[PRAAx] lt i r)
    (eq : Γ ⊢[PRAAx] matEq (matSub X Y m r) (scaleMat s Z m r) m r) :
    Γ ⊢[PRAAx] matEq (matSub (colVec X m i) (colVec Y m i) m one) (scaleMat s (colVec Z m i) m one)
      m one := by
  unfold matEq matEqRow
  ipra_enter [hj,hk] with [hi,eq] using
    [subst_matEq,subst_cell,subst_rationalEq,subst_colVec,subst_matSub,subst_scaleMat]
  ipra_rw [lt_one_eq_zero hk] using [subst_cell,subst_rationalEq]
  refine rationalEq_congr ((matSub_at _ _ _ _ _ _ hj hi).eqTrans ?_)
    ((scaleMat_at _ _ _ _ _ _ hj hi).eqTrans ?_) (matEq_at eq hj hi)
  · exact ((matSub_at _ _ _ _ _ _ hj (le_refl one)).eqTrans
      (subtract_congr (colVec_at _ _ _ _ hj) (colVec_at _ _ _ _ hj))).eqSymm
  exact ((scaleMat_at _ _ _ _ _ _ hj (le_refl one)).eqTrans
    (multiply_congr (.eqRefl _) (colVec_at _ _ _ _ hj))).eqSymm

theorem short_column (sg : Γ ⊢[PRAAx] symmetric G m) (pg : Γ ⊢[PRAAx] positivePivots G m)
    (ig : Γ ⊢[PRAAx] integerMatrix G m) (iz : Γ ⊢[PRAAx] integerRect Z m r)
    (small : Γ ⊢[PRAAx] lt (num 4*T) (M*M)) (hi : Γ ⊢[PRAAx] lt i r)
    (hx : Γ ⊢[PRAAx] rationalLE (quadForm G (colVec X m i) m) (natCode T))
    (hy : Γ ⊢[PRAAx] rationalLE (quadForm G (colVec Y m i) m) (natCode T))
    (eq : Γ ⊢[PRAAx] matEq (matSub X Y m r) (scaleMat (natCode M) Z m r) m r) :
    Γ ⊢[PRAAx] matEq (colVec Z m i) (zeroMat m one) m one := by
  have last : Γ ⊢[PRAAx] le (i+one) r := by ipra_le! with [hi]
  have rows := le_congr (zero_add m).eqSymm (.eqRefl m) (le_refl (Γ := Γ) m)
  exact short_difference sg pg ig (integer_submatrix rows last iz) small hx hy
    (scaled_difference_column hi eq)

#print axioms scaled_difference_column
#print axioms short_column

end LeanProofs.IPRA.Analysis.RationalLatticeBox
