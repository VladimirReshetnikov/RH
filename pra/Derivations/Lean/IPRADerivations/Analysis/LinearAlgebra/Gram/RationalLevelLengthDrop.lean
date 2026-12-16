import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLevelContraction

/-! # Decrease the natural bound by one at each nonterminal step -/

set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 10600

namespace LeanProofs.IPRA.Analysis.RationalLatticeBox

open_ipra
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalArgmin (rationalEq rationalLE subst_rationalEq subst_rationalLE)
open RationalBlockTriangular (zeroMat subst_zeroMat)
open RationalDeterminantPrimeIntegral (integerMatrix subst_integerMatrix)
open RationalIntegralBlocks (integerRect subst_integerRect integer_mul)
open RationalLocalInversion (scaleMat subst_scaleMat)
open RationalMatrixAlgebra
open RationalPositiveDefiniteInverse (quadForm subst_quadForm)
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G U A M m X Y Z k T : PTm n}

theorem length_drop {u v : PTm n} (hm : Γ ⊢[PRAAx] lt two M)
    (scale : Γ ⊢[PRAAx] le (M*M*v) (num 4*u))
    (bound : Γ ⊢[PRAAx] le (k+u) T) (step : Γ ⊢[PRAAx] lt k T) :
    Γ ⊢[PRAAx] le (succ k+v) T := by
  have three : Γ ⊢[PRAAx] le (num 3) M := by ipra_le! with [hm]
  have big : Γ ⊢[PRAAx] lt (num 4) (M*M) :=
    lt_of_lt_of_le (by ipra_le!) (Common.mul_le_mul three three)
  ipra_rcases lt_or_le zero v as pos | z with [scale,bound,step,big]
  · have drop := Order.lt_of_mul_lt_mul_left (lt_of_lt_of_le (Order.mul_lt_mul_right pos big) scale)
    ipra_le! with [bound,drop]
  ipra_le! with [z,step]

#print axioms length_drop

end LeanProofs.IPRA.Analysis.RationalLatticeBox
