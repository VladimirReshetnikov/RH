import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalHadamardCap
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelCoordinates

/-! # Diagonal control from a scaled inverse

A bound for the diagonal of W with T W = N I gives the unit
bound for the diagonal of the inverse of T whenever N is positive. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalDeterminantOrder

open_ipra
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalArgmin (rationalLE_congr subst_rationalLE)
open RationalBorderScale (border)
open RationalDivision (rationalEq_refl)
open RationalKernelProduct (cancel_left)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_at scaleMat_mul_left scaleMat_congr_matEq)
open RationalMatrixAlgebra
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_right)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open private cancel_positive_rationalLE positive_natCode_of_pos from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMetricTraceInequalities

variable {n : ℕ} {Γ : List (Fm PTm n)} {N T W A B h : PTm n}

theorem cancel_diagonal_scale (hn : Γ ⊢[PRAAx] le one N)
    (cap : Γ ⊢[PRAAx] diagLe (scaleMat (natCode N) A h h) (scaleMat (natCode N) B h h) h) :
    Γ ⊢[PRAAx] diagLe A B h := by
  unfold diagLe
  ipra_enter [hi] with [hn,cap] using [subst_diagLe,subst_scaleMat,subst_natCode,subst_rationalLE,subst_cell]
  exact cancel_positive_rationalLE (positive_natCode_of_pos _ hn)
    (rationalLE_congr (scaleMat_at _ _ _ _ _ _ hi hi) (scaleMat_at _ _ _ _ _ _ hi hi) (diagLe_at cap hi))

theorem dual_diagonal (hn : Γ ⊢[PRAAx] le one N) (nz : Γ ⊢[PRAAx] nonzero (determinant T h))
    (eq : Γ ⊢[PRAAx] matEq (matMul T W h h h) (border N h) h h)
    (cap : Γ ⊢[PRAAx] diagLe W (border N h) h) :
    Γ ⊢[PRAAx] diagLe (ratInv T h) (identityMat h) h := by
  have image := matEq_trans (scaleMat_mul_left (natCode N) T (ratInv T h) h h h)
    (scaleMat_congr_matEq (rationalEq_refl _) (ratInv_mul_right T h nz))
  have scaled := cancel_left nz (matEq_trans eq (matEq_symm image))
  exact cancel_diagonal_scale hn (diagLe_congr scaled (matEq_refl _ h h) cap)

#print axioms cancel_diagonal_scale
#print axioms dual_diagonal

end LeanProofs.IPRA.Analysis.RationalDeterminantOrder
