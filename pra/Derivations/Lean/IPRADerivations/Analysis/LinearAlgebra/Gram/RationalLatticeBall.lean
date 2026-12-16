import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalQuadraticRadius
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalQuadraticIntegralGap
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalQuadraticScaling

/-! # Residue separation in a positive definite integral lattice

For two points of squared length at most T the difference has
squared length at most 4T. A nonzero q-fold multiple of an integral
point has squared length at least q². -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 11500

namespace LeanProofs.IPRA.Analysis.RationalLatticeBox

open_ipra
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalArgmin (rationalLE subst_rationalLE)
open RationalMatrixAlgebra (matEq subst_matEq)
open RationalPositiveDefiniteInverse (quadForm subst_quadForm)
open RationalIntegralBlocks (integerRect subst_integerRect)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G X Y Z m T q i : PTm n}

open RationalMatrixTraceAndProjectors (matSub)
open RationalLocalInversion (scaleMat)

def ball (G X m T : PTm n) :=
  integerRect X m one ⋏ rationalLE (quadForm G X m) (natCode T)

ipra_subst ball [subst_integerRect,subst_quadForm,subst_rationalLE,subst_natCode]

theorem congruent (sg : Γ ⊢[PRAAx] symmetric G m) (pg : Γ ⊢[PRAAx] positivePivots G m)
    (ig : Γ ⊢[PRAAx] integerMatrix G m) (small : Γ ⊢[PRAAx] lt (num 4*T) (q*q))
    (hx : Γ ⊢[PRAAx] ball G X m T) (hy : Γ ⊢[PRAAx] ball G Y m T)
    (iz : Γ ⊢[PRAAx] integerRect Z m one)
    (e : Γ ⊢[PRAAx] matEq (matSub X Y m one) (scaleMat (natCode q) Z m one) m one) :
    Γ ⊢[PRAAx] matEq X Y m one :=
  small_multiple e (integral_gap sg pg ig iz) (difference_cap sg pg hx.andE₂ hy.andE₂) small

#print axioms congruent

end LeanProofs.IPRA.Analysis.RationalLatticeBox
