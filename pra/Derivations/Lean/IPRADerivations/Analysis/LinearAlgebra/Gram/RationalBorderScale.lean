import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalScaledIntegerDeterminant
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixTraceAndProjectors
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalAbsoluteProduct

/-! # The determinant of a scalar border and the matching square factor

A block of size 2r scaled by N accounts for the power of N in
the square of a factor of absolute value N^r d. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalBorderScale

open_ipra
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_ofNat)
open GaussianRationalL1 (scalarAbs scalar_abs_represents)
open GaussianRationalSyntheticBounds (natCode natCode_congr natCode_multiply natCode_represents subst_natCode)
open RationalAbsoluteProduct (abs_congr abs_mul)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalBlockTriangular (transpose_identityMat)
open RationalDeterminantPrimeIntegral (power_natCode)
open RationalDivision (rationalEq_refl rationalEq_trans rationalEq_of_eq rationalEq_multiply_congr)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_congr_matEq determinant_scaleMat)
open RationalMatrixAlgebra (identityMat subst_identityMat determinant_identityMat matEq_trans)
open RationalMatrixTraceAndProjectors (transpose_scaleMat)
open RationalPositiveDefiniteInverse (symmetric_of_matEq_transpose)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSymmetricFactorization (symmetric)
open private same_fraction from
  IPRADerivations.Analysis.RationalArithmetic.Representations.RationalAbsoluteProduct

variable {n : ℕ} {Γ : List (Fm PTm n)}

def border (N q : PTm n) := scaleMat (natCode N) (identityMat q) q q

ipra_subst border [subst_scaleMat,subst_natCode,subst_identityMat]

theorem border_symmetric (N q : PTm n) : Γ ⊢[PRAAx] symmetric (border N q) q :=
  symmetric_of_matEq_transpose (matEq_trans (transpose_scaleMat _ _ q q)
    (scaleMat_congr_matEq (rationalEq_refl _) (transpose_identityMat q)))

theorem abs_natCode (x : PTm n) : Γ ⊢[PRAAx] rationalEq (scalarAbs (natCode x)) (natCode x) :=
  rationalEq_trans (same_fraction (le_refl one)
    (scalar_abs_represents _ _ _ (natCode_represents x))
    (natCode_represents (zabs (ZT.ofNat x)))) (rationalEq_of_eq (natCode_congr (zabs_ofNat x)))

theorem border_det (N q : PTm n) :
    Γ ⊢[PRAAx] rationalEq (determinant (border N q) q) (natCode (pw N q)) := by
  refine rationalEq_trans (determinant_scaleMat (natCode N) (identityMat q) q) ?_
  have factors := rationalEq_multiply_congr (rationalEq_of_eq (power_natCode (Γ := Γ) N q))
    (determinant_identityMat q)
  exact rationalEq_trans factors (rationalEq_of_eq ((natCode_multiply (pw N q) one).eqTrans
    (natCode_congr (Common.mul_one_right _))))

theorem border_abs (N q : PTm n) :
    Γ ⊢[PRAAx] rationalEq (scalarAbs (determinant (border N q) q)) (natCode (pw N q)) :=
  rationalEq_trans (abs_congr (border_det N q)) (abs_natCode _)

theorem square_abs (g s N r d q : PTm n)
    (sq : Γ ⊢[PRAAx] rationalEq g (multiply s s))
    (size : Γ ⊢[PRAAx] rationalEq (scalarAbs s) (natCode (pw N r*d)))
    (dim : Γ ⊢[PRAAx] q ≐ two*r) :
    Γ ⊢[PRAAx] rationalEq (scalarAbs g) (natCode (pw d two*pw N q)) := by
  refine rationalEq_trans (abs_congr sq) (rationalEq_trans (abs_mul s s) ?_)
  refine rationalEq_trans (rationalEq_multiply_congr size size)
    (rationalEq_of_eq ((natCode_multiply _ _).eqTrans (natCode_congr ?_)))
  ipra_rw [dim,Common.pw_two d,Common.pw_double N r]
  ipra_ring

#print axioms border_symmetric
#print axioms border_abs
#print axioms square_abs

end LeanProofs.IPRA.Analysis.RationalBorderScale
