import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeBall

/-! # Short differences have zero integral quotient

The endpoints may be rational. Only the quotient of their difference
by the modulus needs to lie in the integral lattice. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalLatticeBox

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalArgmin (rationalLE)
open RationalBlockTriangular (zeroMat)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalIntegralBlocks (integerRect)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra (matEq)
open RationalMatrixTraceAndProjectors (matSub)
open RationalPositiveDefiniteInverse (quadForm)
open RationalSymmetricFactorization (symmetric positivePivots)
open private matEq_zeroMat_of_vecZero from IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem short_difference {G X Y Z m M T : PTm n}
    (sg : Γ ⊢[PRAAx] symmetric G m) (pg : Γ ⊢[PRAAx] positivePivots G m)
    (ig : Γ ⊢[PRAAx] integerMatrix G m) (iz : Γ ⊢[PRAAx] integerRect Z m one)
    (small : Γ ⊢[PRAAx] lt (num 4*T) (M*M))
    (hx : Γ ⊢[PRAAx] rationalLE (quadForm G X m) (natCode T))
    (hy : Γ ⊢[PRAAx] rationalLE (quadForm G Y m) (natCode T))
    (eq : Γ ⊢[PRAAx] matEq (matSub X Y m one) (scaleMat (natCode M) Z m one) m one) :
    Γ ⊢[PRAAx] matEq Z (zeroMat m one) m one := by
  have gap := integral_gap sg pg ig iz
  have cap := difference_cap sg pg hx hy
  ipra_rcases gap as vanish | large with [eq,cap,small]
  · exact matEq_zeroMat_of_vecZero vanish
  exact lt_irrefl (num 4*T) _ (le_trans small (scaled_lower eq large cap))

#print axioms short_difference

end LeanProofs.IPRA.Analysis.RationalLatticeBox
