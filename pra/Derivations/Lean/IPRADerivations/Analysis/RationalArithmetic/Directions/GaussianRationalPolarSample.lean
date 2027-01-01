import IPRADerivations.Analysis.Geometry.HalfAngles.GaussianRationalHalfAngle
import IPRADerivations.Analysis.RationalArithmetic.Directions.GaussianRationalDirectionNormalizer

/-! # A rational polar sample with exact radius

Normalize a direction at any height and scale its two signed
coordinates by the prescribed numerator. The squared norm identity
holds even at the zero input, where the direction is arbitrary. -/

set_option autoImplicit false
set_option maxHeartbeats 540000

namespace LeanProofs.IPRA.Analysis.GaussianRationalPolarSample

open_ipra
open ComplexLogarithmRemainder (scale normSq normSq_scale)
open GaussianRationalDirectionNormalizer (initial initial_unit)
open GaussianRationalHalfAngle (raw_unit)
open GaussianRationalL1 (rawDen rawGaussian raw_den_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def numerator (A c H : PTm n) := scale A (rawGaussian (initial c H))
def denominator (B c H : PTm n) := B*rawDen (initial c H)

ipra_subst [numerator,denominator] [ComplexLogarithmRemainder.subst_scale,
  GaussianRationalL1.subst_rawGaussian,GaussianRationalL1.subst_rawDen,
  GaussianRationalDirectionNormalizer.subst_initial]

theorem exact_radius (A B c H : PTm n) (hb : Γ ⊢[PRAAx] le one B) :
    let d := denominator B c H
    Γ ⊢[PRAAx] le one d ⋏ normSq (numerator A c H)*(B*B) ≐ A*A*(d*d) := by
  intro d
  refine .andI (Common.one_le_mul _ _ hb (raw_den_positive _)) ?_
  unfold numerator
  ipra_rw [normSq_scale,raw_unit (initial c H) (initial_unit c H)]
  dsimp only [d,denominator]
  ipra_ring

#print axioms subst_numerator
#print axioms subst_denominator
#print axioms exact_radius

end LeanProofs.IPRA.Analysis.GaussianRationalPolarSample
