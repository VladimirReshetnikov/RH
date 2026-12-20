import IPRADerivations.Analysis.RationalArithmetic.Distances.GaussianRadiusIntegerGap

/-! # Distances between nonnegative Gaussian rational numbers

At a common positive denominator, subtraction in the larger-to-smaller
direction computes a natural difference. Two cleared bounds therefore
control the metric in either order. For unequal denominators, rescale
the numerators once and apply the same calculation.

`fraction_distance` and `fraction_gap` convert in both directions between
the Gaussian distance and its pair of natural cross-product inequalities.
-/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.Analysis.GaussianFractionDistance

open_ipra
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianNaturalFraction (fraction fraction_is_radius_point radius_rescale radius_embedding)
open GaussianRadiusBounds (radius_cross radius_sub_of_le)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalReciprocal (bound_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The ordered difference on a common denominator is a radius. -/
theorem same_denominator_distance (a c D W B : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hB : Γ ⊢[PRAAx] le one B)
    (hc : Γ ⊢[PRAAx] le c a) (hgap : Γ ⊢[PRAAx] le (B*monus a c) (W*D)) :
    Γ ⊢[PRAAx] distanceBounded (radiusPoint a D) (radiusPoint c D) W B :=
  bound_congr (radius_sub_of_le a c D hc hD).eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_radius_mono _ _ _ _ _ hD hB (le_congr (mul_comm B _) (.eqRefl _) hgap)
      (radius_bounded _ D hD))

/-- An increment of `W` in the numerator changes the point by at most `R/U`. -/
theorem increment_distance (A B W D R U : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hU : Γ ⊢[PRAAx] le one U)
    (e : Γ ⊢[PRAAx] A+W ≐ B) (pay : Γ ⊢[PRAAx] le (W*U) (R*D)) :
    Γ ⊢[PRAAx] distanceBounded (radiusPoint A D) (radiusPoint B D) R U :=
  distance_symmetric _ _ _ _ hU (same_denominator_distance B A D R U hD hU (le_of_eq_add e.eqSymm)
    (le_congr ((mul_comm W U).eqTrans (congrMul (.eqRefl U) (Common.monus_of_eq e.eqSymm).eqSymm))
      (.eqRefl _) pay))

private theorem difference_of_upper {a c B E : PTm n} (hc : Γ ⊢[PRAAx] le c a)
    (h : Γ ⊢[PRAAx] le (B*a) (B*c+E)) : Γ ⊢[PRAAx] le (B*monus a c) E :=
  le_of_add_le_add_right (c := B*c) (le_congr
    (((congrMul (.eqRefl B) (eq_add_of_le hc)).eqTrans (mul_add B c _)).eqTrans (add_comm _ _))
    (add_comm _ _) h)

/-- Either order of the numerators is allowed. -/
theorem distance_of_bounds (a c D W B : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hB : Γ ⊢[PRAAx] le one B)
    (left : Γ ⊢[PRAAx] le (B*a) (B*c+W*D)) (right : Γ ⊢[PRAAx] le (B*c) (B*a+W*D)) :
    Γ ⊢[PRAAx] distanceBounded (radiusPoint a D) (radiusPoint c D) W B := by
  refine .orE (le_total c a) ?_ ?_
  · exact same_denominator_distance a c D W B hD.wk hB.wk Prf.hyp0 (difference_of_upper Prf.hyp0 left.wk)
  · exact distance_symmetric _ _ _ _ hB.wk
      (same_denominator_distance c a D W B hD.wk hB.wk Prf.hyp0 (difference_of_upper Prf.hyp0 right.wk))

/-- Convert cleared comparisons to a bound at the original denominators. -/
theorem radius_distance (a b c d A D : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le one d) (hD : Γ ⊢[PRAAx] le one D)
    (left : Γ ⊢[PRAAx] le (D*(a*d)) (D*(c*b)+A*b*d))
    (right : Γ ⊢[PRAAx] le (D*(c*b)) (D*(a*d)+A*d*b)) :
    Γ ⊢[PRAAx] distanceBounded (radiusPoint a b) (radiusPoint c d) A D := by
  have hbd := Common.one_le_mul _ _ hb hd
  exact distance_congr (radius_rescale a b d hb hd)
    (radius_cross (A := c*b) (C := c) hbd hd (by ipra_ring)) (.eqRefl _) (.eqRefl _)
    (distance_of_bounds (a*d) (c*b) (b*d) A D hbd hD
      (le_congr (.eqRefl _) (congrAdd (.eqRefl _) (mul_assoc A b d)) left)
      (le_congr (.eqRefl _) (by ipra_ring) right))

/-- The corresponding distance for multiples of the Gaussian unit. -/
theorem fraction_distance (a b c d A D : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le one d) (hD : Γ ⊢[PRAAx] le one D)
    (left : Γ ⊢[PRAAx] le (D*(a*d)) (D*(c*b)+A*b*d))
    (right : Γ ⊢[PRAAx] le (D*(c*b)) (D*(a*d)+A*d*b)) :
    Γ ⊢[PRAAx] distanceBounded (fraction a b) (fraction c d) A D :=
  distance_congr (fraction_is_radius_point a b hb).eqSymm (fraction_is_radius_point c d hd).eqSymm
    (.eqRefl _) (.eqRefl _) (radius_distance a b c d A D hb hd hD left right)

/-- Recover both cleared inequalities from the metric. -/
theorem fraction_gap (a b c d K D : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le one d)
    (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] distanceBounded (fraction a b) (fraction c d) K D) :
    Γ ⊢[PRAAx] le (D*(a*d)) (D*(c*b)+K*b*d) ⋏
      le (D*(c*b)) (D*(a*d)+K*d*b) := by
  have near := distance_congr (fraction_is_radius_point a b hb) (fraction_is_radius_point c d hd)
    (.eqRefl _) (.eqRefl _) h
  exact .andI
    (le_congr (.eqRefl _) (congrAdd (.eqRefl _) (mul_assoc K b d).eqSymm)
      (GaussianRadiusIntegerGap.fraction_distance a b c d K D hb hd hD near))
    (le_congr (.eqRefl _) (congrAdd (.eqRefl _) (mul_assoc K d b).eqSymm)
      (GaussianRadiusIntegerGap.fraction_distance c d a b K D hd hb hD (distance_symmetric _ _ _ _ hD near)))

/-- An exact positive gap also bounds the distance of the embedded scalar fractions. -/
theorem fraction_gap_distance (A B C D X Y : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hD : Γ ⊢[PRAAx] le one D) (hY : Γ ⊢[PRAAx] le one Y)
    (gap : Γ ⊢[PRAAx] Y*(A*D) ≐ Y*(C*B)+X*B*D) : Γ ⊢[PRAAx]
    distanceBounded (RationalGaussianEmbedding.embed (GaussianEuclideanDistanceName.fraction A B))
      (RationalGaussianEmbedding.embed (GaussianEuclideanDistanceName.fraction C D)) X Y := by
  have lower : Γ ⊢[PRAAx] le (Y*(C*B)) (Y*(A*D)) :=
    le_congr (.eqRefl _) gap.eqSymm (le_add_right _ _)
  exact distance_congr (radius_embedding A B hB).eqSymm (radius_embedding C D hD).eqSymm
    (.eqRefl _) (.eqRefl _) (radius_distance A B C D X Y hB hD hY
      (le_congr (.eqRefl _) gap (le_refl _)) (le_trans lower (le_add_right _ _)))

#print axioms same_denominator_distance
#print axioms increment_distance
#print axioms distance_of_bounds
#print axioms radius_distance
#print axioms fraction_distance
#print axioms fraction_gap
#print axioms fraction_gap_distance

end LeanProofs.IPRA.Analysis.GaussianFractionDistance
