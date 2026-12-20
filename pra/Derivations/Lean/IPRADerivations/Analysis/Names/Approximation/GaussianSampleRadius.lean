import IPRADerivations.Analysis.Names.Approximation.GaussianNameBounds

/-! # Bounding a Gaussian name's radius from its zeroth sample -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianSampleRadius

open_ipra
open GaussianRationalMetric (bounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The integer ceiling of the `ℓ¹` norm is at most twice a Euclidean radius. -/
theorem ceil_l1_le (z M : PTm n) (h : Γ ⊢[PRAAx] bounded z M one) :
    Γ ⊢[PRAAx] le (GaussianGeneralFTAConstants.ceilL1 z) (two*M) :=
  GaussianDescentClockArithmetic.ceiling_least _ _ _ (RationalArgmin.denominator_positive _)
    (le_congr (one_mul _) (mul_comm _ _)
      (GaussianRationalMetric.comparison_to_cleared _ _ _ _ _ _
        (GaussianGeneralFTAConstants.l1_natural_representation z)
        (GaussianEuclideanDistanceName.fraction_represents (two*M) one (le_refl one))
        (GaussianRationalL1Algebra.qL1_of_bounded z M one (le_refl one) h)))

/-- The computed disk `U f x` of a name is at most `2M + 2` once its zeroth sample has modulus
at most `M`. -/
theorem radius_le (f : PR 2) (x M : PTm n) (h : Γ ⊢[PRAAx] bounded (ap2 f zero x) M one) :
    Γ ⊢[PRAAx] le (GaussianNameBounds.U f x) (two*M+two) :=
  add_le_add_right two (ceil_l1_le _ M h)

#print axioms ceil_l1_le
#print axioms radius_le

end LeanProofs.IPRA.Analysis.GaussianSampleRadius
