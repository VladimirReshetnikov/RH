import IPRADerivations.Analysis.FiniteOperations.FiniteSums.GaussianPositiveRadiusFiniteSum
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRadiusBounds

/-! # Nonnegative Gaussian rationals as radii and as differences of radii -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianPositiveRadiusBound

open_ipra
open GaussianDominantPairAlgebra (radiusPoint radius_bounded radius_represents)
open GaussianPositiveRadiusFiniteSum (boundBy)
open GaussianPositiveRealArithmetic (positive positive_as_radius positive_congr numerator)
open GaussianRationalHorner (canonical)
open GaussianRationalMetric (bounded qsub)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSyntheticDivision (qsub_congr)
open RationalSupMetric (denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem positive_radius (A B : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] positive (radiusPoint A B) :=
  GaussianPositiveRealArithmetic.positive_from_representation _ _ _
    (GaussianRationalHorner.ofGaussian_canonical _ _ hB) hB (radius_represents A B hB)

/-- A nonnegative canonical real Gaussian sample is its own positive
radius for the weighted finite-sum bound. -/
theorem positive_self_radius (z : PTm n) (hz : Γ ⊢[PRAAx] positive z) (hc : Γ ⊢[PRAAx] canonical z) :
    Γ ⊢[PRAAx] boundBy z z :=
  .andI hz (bound_congr (positive_as_radius z hc hz).eqSymm (.eqRefl _) (.eqRefl _)
    (radius_bounded _ _ (RationalArgmin.denominator_positive (fstT z))))

/-- `T ≥ 0` and `|T| ≤ A/B` give `A/B - T ≥ 0`. -/
theorem slack_radius (T A B : PTm n) (hB : Γ ⊢[PRAAx] le one B) (hc : Γ ⊢[PRAAx] canonical T)
    (hT : Γ ⊢[PRAAx] positive T) (hb : Γ ⊢[PRAAx] bounded T A B) :
    Γ ⊢[PRAAx] positive (qsub (radiusPoint A B) T) := by
  let N := numerator (fstT T)
  let D := denominatorOf (fstT T)
  have hd := RationalArgmin.denominator_positive (Γ := Γ) (fstT T)
  have he := Common.one_le_mul _ _ hB hd
  have t := positive_as_radius T hc hT
  have le := GaussianRadiusBounds.bound_to_cleared N D A B hd hB
    (bound_congr t (.eqRefl _) (.eqRefl _) hb)
  have right := t.eqTrans (GaussianRadiusBounds.radius_cross (A := B*N) (C := N) he hd (by ipra_ring)).eqSymm
  have left := (GaussianNaturalFraction.radius_rescale A B D hB hd).eqSymm
  have diff := (qsub_congr left right).eqTrans (GaussianRadiusBounds.radius_sub_of_le _ _ _ le he)
  exact positive_congr diff.eqSymm (positive_radius _ _ he)

#print axioms positive_self_radius
#print axioms slack_radius

end LeanProofs.IPRA.Analysis.GaussianPositiveRadiusBound
