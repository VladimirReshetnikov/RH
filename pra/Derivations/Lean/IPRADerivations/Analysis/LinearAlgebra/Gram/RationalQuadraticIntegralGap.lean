import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDualRetraction

/-! # The unit gap of an integral positive definite quadratic form

The scalar entry of XᵀGX has denominator one. Strict positivity of
its numerator therefore puts it at least one unit above zero. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.Analysis.RationalLatticeBox

open_ipra
open GaussianRationalSyntheticBounds (natCode natCode_represents)
open RationalArgmin (rationalLE denominator_positive)
open RationalArithmetic (order_of_representations)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalDivision (positive)
open RationalDualRetraction (integer_transpose)
open RationalIntegralBlocks (integerRect integer_at integer_mul)
open RationalOrthogonalBasis (vecZero quadForm_pos_or_vecZero)
open RationalPositiveDefiniteInverse (quadForm)
open RationalRepresentations (represents_self)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G X m : PTm n}

theorem positive_integer_gap {c : PTm n} (pos : Γ ⊢[PRAAx] positive c)
    (unit : Γ ⊢[PRAAx] denominatorOf c ≐ one) : Γ ⊢[PRAAx] rationalLE (natCode one) c := by
  refine order_of_representations _ _ _ _ _ _ (natCode_represents one) (represents_self c)
    (le_refl _) (denominator_positive _) ?_
  let a := numeratorOf c
  let d := denominatorOf c
  change Γ ⊢[PRAAx] le (one*d+zero*zero+(a.pos*zero+a.neg*one))
    (a.pos*one+a.neg*zero+(one*zero+zero*d))
  unfold positive lt at pos
  ipra_le! with [pos,unit]

theorem integral_gap (sg : Γ ⊢[PRAAx] symmetric G m)
    (pg : Γ ⊢[PRAAx] positivePivots G m) (ig : Γ ⊢[PRAAx] integerMatrix G m)
    (ix : Γ ⊢[PRAAx] integerRect X m one) :
    Γ ⊢[PRAAx] vecZero X m ⋎ rationalLE (natCode one) (quadForm G X m) := by
  have gram := integer_mul (integer_mul (integer_transpose ix) ig) ix
  have unit : Γ ⊢[PRAAx] denominatorOf (quadForm G X m) ≐ one :=
    integer_at gram (le_refl one) (le_refl one)
  exact (quadForm_pos_or_vecZero G X m sg pg).orE (.orI₁ .hyp0)
    (.orI₂ (positive_integer_gap .hyp0 unit.wk))

#print axioms positive_integer_gap
#print axioms integral_gap

end LeanProofs.IPRA.Analysis.RationalLatticeBox
