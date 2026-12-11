import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianSquaredNormUpper
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalLowerBounds
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.OrderTactics

/-! # Extracting finite lower norm bounds from squared observations -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianSquaredNormLower

open_ipra
open GaussianRationalL1 (rawGaussian rawDen raw_den_positive raw_represents)
open GaussianRationalMetric (bounded distanceBounded qnormSq squaredTolerance
  qnormSq_represents squared_tolerance_represents comparison_to_cleared)
open GaussianRationalLowerBounds (lower lower_from_representation)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianRationalDistanceOrder (distance_radius_mono norm_from_distance_same)
open RationalValueBounds (upper positive_cancel)
open ComplexLogarithmRemainder (normSq)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk _ t)

/-- A squared observation error at most `2/B`, with `B≥8`, leaves
at least half the original integer norm reference. -/
theorem half_of_square (z A B : PTm n) (hA : Γ ⊢[PRAAx] le one A)
    (hB : Γ ⊢[PRAAx] le (num 8) B)
    (h : Γ ⊢[PRAAx] upper (squaredTolerance A one) (qnormSq z) two B) :
    Γ ⊢[PRAAx] lower z A two := by
  let E := rawDen z
  let F := E*E
  let W := normSq (rawGaussian z)
  let X := A*A*F
  have hE := raw_den_positive (Γ := Γ) z
  have raw : Γ ⊢[PRAAx] le (B*X) (B*W+two*F) :=
    le_congr (by dsimp only [X,F]; ipra_ring) (by dsimp only [W,F]; ipra_ring)
      (GaussianLinearDistanceName.upper_to_cleared _ _ _ _ _ _ _ _
        (squared_tolerance_represents A one (le_refl one))
        (qnormSq_represents z (rawGaussian z) E hE (raw_represents z)) h)
  apply lower_from_representation _ (rawGaussian z) E _ _ hE Common.one_le_two (raw_represents z)
  apply positive_cancel (show Γ ⊢[PRAAx] le one B by ipra_pos [hB])
  change Γ ⊢[PRAAx] le (B*X) (B*(two*two*W))
  dsimp only [X] at raw ⊢
  ipra_le 4*sl raw + 3*𝔞 (A*A*F)*sl hB + 8*(𝔞 A + 1)*𝔞 F*sl hA + 16*𝔞 (A*A*F)

/-- A later lower bound at `A/2` survives a distance `4/B` from
the original observation, at radius `A/4`. -/
theorem quarter_from_nearby (z v A B : PTm n) (hA : Γ ⊢[PRAAx] le one A)
    (hB : Γ ⊢[PRAAx] le (num 32) B)
    (near : Γ ⊢[PRAAx] distanceBounded v z (num 4) B) (late : Γ ⊢[PRAAx] lower v A two) :
    Γ ⊢[PRAAx] lower z A (num 4) := by
  have fourPos : Γ ⊢[PRAAx] le one (num 4) := by ipra_pos
  have eightPos : Γ ⊢[PRAAx] le one (num 8) := by ipra_pos
  have close := distance_radius_mono v z (num 4) B A (num 8) (by ipra_pos [hB]) eightPos
    (by ipra_le! with [hA, hB]) near
  ipra_cases (RationalArgmin.total (qnormSq z) (squaredTolerance A (num 4))) as [small, enough] with
    [close, late, hA, fourPos, eightPos]
  · have fractional := comparison_to_cleared _ _ _ _ _ _
      (squared_tolerance_represents A two Common.one_le_two)
      (squared_tolerance_represents (num 3*A) (num 8) eightPos)
      (RationalArgmin.transitive late
        (GaussianRationalReciprocal.bound_congr (.eqRefl _) (by ipra_ring) (.eqRefl _)
          (norm_from_distance_same eightPos close
            (bounded_radius_mono z A (num 4) (two*A) (num 8) fourPos eightPos (by ipra_le!) small))))
    exact lt_zero_absurd _ (show _ ⊢[PRAAx] lt zero zero from by
      ipra_le sl fractional + 28*(𝔞 A + 1)*sl hA + 27)
  · exact enough

#print axioms half_of_square
#print axioms quarter_from_nearby

end LeanProofs.IPRA.Analysis.GaussianSquaredNormLower
