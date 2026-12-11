import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaLeftMellinMajorant
import IPRADerivations.Analysis.Names.Arithmetic.RationalGaussianNameEmbedding

/-! Root extraction and the actual detector rounding preserve a
symmetric modulus of the weighted squared-norm observations. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaDetectorRootDistance

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (fraction fraction_represents)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalSyntheticBounds (add_monotone)
open RationalArgmin (rationalLE transitive denominator_positive)
open RationalArithmetic (add)
open RationalGaussianEmbedding (embed embed_add)
open RationalGaussianNameEmbedding (distance_from_radius)
open RationalSquareRootBounds (square)
open RationalSupMetric (numeratorOf denominatorOf)
open TwistThetaLeftMellinCellNorm (upper_from_axis_distance)
open TwistThetaLeftMellinMajorant (scalar_le_of_squared_bound)
open TwistThetaMarkedEnvelope (lower bracket)
open TwistThetaWeightedNormVariation (weightedNorm)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem upper_of_add_fraction (a b C D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] rationalLE a (add b (fraction C D))) :
    Γ ⊢[PRAAx] RationalValueBounds.upper a b C D := by
  let B := denominatorOf b
  let n := numeratorOf b
  let r := n*ZT.ofNat D+ZT.ofNat C*ZT.ofNat B
  have hB := denominator_positive (Γ := Γ) b
  have value := RationalRepresentations.represents_self (Γ := Γ) b
  have added := RationalRepresentations.represents_add b (fraction C D) n (ZT.ofNat C) B D value
    (fraction_represents C D hD)
  apply RationalValueBounds.upper_order_left a (add b (fraction C D)) b C D h
  apply RationalRepresentedUpper.from_signed _ _ r n (B*D) B C D (positive_product B D hB hD) hB added value
  apply zle_of_toZ zero
  simp only [r, RationalRepresentedUpper.left, RationalRepresentedUpper.right, ZT.toZ_add, ZT.toZ_mul, ZT.toZ_ofNat]
  ipra_simps
  ring

private theorem lower_le_of_near (z w U V X M H : PTm n)
    (hU : Γ ⊢[PRAAx] le one U) (hX : Γ ⊢[PRAAx] le one X)
    (hH : Γ ⊢[PRAAx] le one H)
    (near : Γ ⊢[PRAAx] distanceBounded (embed (weightedNorm z M X)) (embed (weightedNorm w V U)) one (H*H)) :
    Γ ⊢[PRAAx] rationalLE (lower z M X H) (add (lower w V U H) (fraction two H)) := by
  have hHH := positive_product H H hH hH
  have wupper := upper_from_axis_distance (weightedNorm z M X) (weightedNorm w V U) one (H*H) hHH near
  exact scalar_le_of_squared_bound (lower z M X H) w U V H hU hH
    (transitive (bracket z M X H hX hH).andE₂.andE₁ wupper)

/-- The weighted squared-norm allowance 1/H² gives 2/H between the
actual lower-root detector observations. -/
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
  exact distance_from_radius a b two H hH (RationalValueBounds.radius_of_upper a b two H
    (upper_of_add_fraction a b two H hH forward) (upper_of_add_fraction b a two H hH reverse))

/-- The same bound holds after the two detector rows receive their
common positive root padding. -/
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

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaDetectorRootDistance
