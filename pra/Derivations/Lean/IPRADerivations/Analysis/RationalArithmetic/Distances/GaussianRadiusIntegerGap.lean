import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRadiusBounds
import IPRADerivations.Analysis.RationalArithmetic.Distances.GaussianRationalDistanceOrder

/-! Clear a Gaussian distance between two positive-axis points into the
two integer comparisons on their shared original denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.Analysis.GaussianRadiusIntegerGap

open_ipra
open GaussianDominantPairAlgebra (radiusPoint radius_congr)
open GaussianNaturalFraction (radius_rescale)
open GaussianRadiusBounds (bound_to_cleared radius_sub_of_le)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalDistanceOrder (distance_symmetric distance_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

export GaussianRadiusBounds (radius_ne_zero)

/-- A distance bound at the original positive denominator controls the
forward integer difference, with no square roots or rounding. -/
theorem radius_distance_monus (a b F E D : PTm n) (hF : Γ ⊢[PRAAx] le one F) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] distanceBounded (radiusPoint a F) (radiusPoint b F) E D) :
    Γ ⊢[PRAAx] le (D*monus a b) (E*F) := by
  refine .orE (le_total a b) ?_ ?_
  · exact le_congr ((congrMul (.eqRefl D) Prf.hyp0).eqTrans (mul_zero D)).eqSymm (.eqRefl _) (zero_le _)
  · exact bound_to_cleared _ _ _ _ hF.wk hD.wk (bound_congr
      (radius_sub_of_le a b F Prf.hyp0 hF.wk) (.eqRefl _) (.eqRefl _) h.wk)

/-- **The distance of two fractions as an inequality.** `|A/B - C/D| ≤ E/G` gives
`A/B ≤ C/D + E/G`. -/
theorem fraction_distance (A B C D E G : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (hD : Γ ⊢[PRAAx] le one D) (hG : Γ ⊢[PRAAx] le one G)
    (h : Γ ⊢[PRAAx] distanceBounded (radiusPoint A B) (radiusPoint C D) E G) :
    Γ ⊢[PRAAx] le (G*(A*D)) (G*(C*B)+E*(B*D)) := by
  have near := distance_congr (radius_rescale A B D hB hD).eqSymm
    ((radius_rescale C D B hD hB).eqSymm.eqTrans (radius_congr (.eqRefl _) (mul_comm D B)))
    (.eqRefl E) (.eqRefl G) h
  have gap := radius_distance_monus _ _ _ _ _ (Common.one_le_mul _ _ hB hD) hG near
  have lhs := mul_le_mul_left G (Common.le_add_monus (Γ := Γ) (A*D) (C*B))
  exact le_trans (le_congr (.eqRefl _) (mul_add G _ _) lhs) (add_le_add_left _ gap)

#print axioms fraction_distance

private theorem paid_direction (a b C F E D T : PTm n) (hC : Γ ⊢[PRAAx] le one C)
    (hF : Γ ⊢[PRAAx] le one F) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] distanceBounded (radiusPoint (C*a) F) (radiusPoint (C*b) F) E D)
    (pay : Γ ⊢[PRAAx] le (E*F) (D*(C*T))) : Γ ⊢[PRAAx] le a (b+T) := by
  have gap := Common.mul_cancel_le hD
    (le_trans (radius_distance_monus (C*a) (C*b) F E D hF hD h) pay)
  exact Common.mul_cancel_le hC (le_congr (.eqRefl _) (mul_add C b T).eqSymm
    (le_trans (Common.le_add_monus (C*a) (C*b)) (add_le_add_left (C*b) gap)))

/-- The common positive multiplicity and denominator cancel from a
paid distance bound, giving exactly the two signed natural inequalities. -/
theorem scaled_radius_gap (a b C F E D T : PTm n) (hC : Γ ⊢[PRAAx] le one C)
    (hF : Γ ⊢[PRAAx] le one F) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] distanceBounded (radiusPoint (C*a) F) (radiusPoint (C*b) F) E D)
    (pay : Γ ⊢[PRAAx] le (E*F) (D*(C*T))) :
    Γ ⊢[PRAAx] le a (b+T) ⋏ le b (a+T) :=
  .andI (paid_direction a b C F E D T hC hF hD h pay)
    (paid_direction b a C F E D T hC hF hD (distance_symmetric _ _ _ _ hD h) pay)

end LeanProofs.IPRA.Analysis.GaussianRadiusIntegerGap
