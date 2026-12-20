import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianWeightedNormRoots
import IPRADerivations.Analysis.RationalArithmetic.Distances.GaussianAxisOrder
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics

/-! If two weighted squared norms differ by at most `1/H²`, their
lower square-root observations differ by at most `2/H`. Adding the
same padding to both observations preserves this estimate. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianWeightedRootDistance

open_ipra
open GaussianAxisOrder (upper_from_axis_distance distance_from_orders)
open GaussianEuclideanDistanceName (fraction)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (distanceBounded)
open GaussianWeightedNormRoots (lower bracket scalar_le_of_squared_bound)
open GaussianWeightedNormVariation (weightedNorm)
open RationalArgmin (rationalLE transitive)
open RationalArithmetic (add)
open RationalGaussianEmbedding (embed embed_add)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem lower_le_of_near (z w U V X M H : PTm n)
    (hU : Γ ⊢[PRAAx] le one U) (hX : Γ ⊢[PRAAx] le one X)
    (hH : Γ ⊢[PRAAx] le one H)
    (near : Γ ⊢[PRAAx] distanceBounded (embed (weightedNorm z M X)) (embed (weightedNorm w V U)) one (H*H)) :
    Γ ⊢[PRAAx] rationalLE (lower z M X H) (add (lower w V U H) (fraction two H)) := by
  have hHH := positive_product H H hH hH
  have wupper := upper_from_axis_distance (weightedNorm z M X) (weightedNorm w V U) one (H*H) hHH near
  exact scalar_le_of_squared_bound (lower z M X H) w U V H hU hH
    (transitive (bracket z M X H hX hH).andE₂.andE₁ wupper)

theorem lower_distance (z w U V X M H : PTm n)
    (hU : Γ ⊢[PRAAx] le one U) (hX : Γ ⊢[PRAAx] le one X)
    (hH : Γ ⊢[PRAAx] le one H)
    (near : Γ ⊢[PRAAx] distanceBounded (embed (weightedNorm z M X)) (embed (weightedNorm w V U)) one (H*H)) :
    Γ ⊢[PRAAx] distanceBounded (embed (lower z M X H)) (embed (lower w V U H)) two H := by
  let a := lower z M X H
  let b := lower w V U H
  have forward := lower_le_of_near z w U V X M H hU hX hH near
  have reverse := lower_le_of_near w z X M U V H hX hU hH
    (distance_symmetric _ _ one (H*H) (positive_product H H hH hH) near)
  exact distance_from_orders a b two H hH forward reverse

theorem padded_lower_distance (z w U V X M H : PTm n)
    (hU : Γ ⊢[PRAAx] le one U) (hX : Γ ⊢[PRAAx] le one X)
    (hH : Γ ⊢[PRAAx] le one H)
    (near : Γ ⊢[PRAAx] distanceBounded (embed (weightedNorm z M X)) (embed (weightedNorm w V U)) one (H*H)) :
    Γ ⊢[PRAAx] distanceBounded (embed (add (lower z M X H) (fraction two H)))
      (embed (add (lower w V U H) (fraction two H))) two H := by
  let e := embed (fraction two H)
  have shifted := QSumTactics.qsum_distance_add_same hH (lower_distance z w U V X M H hU hX hH near)
    (GaussianRationalPowerDifference.distance_refl_zero e H hH)
  exact distance_congr (embed_add _ _).eqSymm (embed_add _ _).eqSymm (add_zero two) (.eqRefl _) shifted

#print axioms lower_distance
#print axioms padded_lower_distance

end LeanProofs.IPRA.Analysis.GaussianWeightedRootDistance
