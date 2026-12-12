import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborBoxFourier
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianPointwiseDistanceSearch

/-! A Gaussian observation within one quarter of a nonnegative
integer determines that integer. The decision uses the exact
squared-distance comparison on rational codes. -/

set_option autoImplicit false
set_option maxHeartbeats 135000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborBox

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalNaturalScale (naturalPoint natural_point_represents)
open GaussianRationalMetric (bounded distanceBounded bounded_iff)
open GaussianRationalDistanceOrder (distance_symmetric distance_triangle_same norm_from_distance_same)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianNamedNaturalScale (natural_point_bound)
open ComplexLogarithmRemainder (normSq_one normSq_scale oneCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {x y z A B : PTm n}

theorem integer_bound (hb : Γ ⊢[PRAAx] le one B)
    (h : Γ ⊢[PRAAx] bounded (naturalPoint x) A B) : Γ ⊢[PRAAx] le (B*x) A := by
  have u := (bounded_iff _ _ _ _ _ (le_refl _) hb (natural_point_represents _)).iffMp h
  apply Common.le_of_sq_le
  refine le_congr (Prf.eqTrans (congrMul (.eqRefl _) (normSq_scale x oneCode)) ?_) (by ipra_ring) u
  ipra_rw [normSq_one]
  ipra_ring

private theorem half_order (h : Γ ⊢[PRAAx] distanceBounded (naturalPoint x) (naturalPoint y)
    (one+one) (num 4)) : Γ ⊢[PRAAx] le x y := by
  have p : Γ ⊢[PRAAx] le one (num 4) := by ipra_le!
  have v := bounded_radius_mono _ _ _ (num 4*y) (num 4) (le_refl one) p
    (le_congr (.eqRefl _) (by ipra_ring) (le_refl _)) (natural_point_bound y)
  have u := integer_bound p (norm_from_distance_same p h v)
  ipra_rcases lt_or_le y x as e | e with [u]
  · exact .botE _ (le_lt_absurd _ u (by ipra_le! with [e]))
  exact e

theorem unique_integer (a : Γ ⊢[PRAAx] distanceBounded z (naturalPoint x) one (num 4))
    (b : Γ ⊢[PRAAx] distanceBounded z (naturalPoint y) one (num 4)) :
    Γ ⊢[PRAAx] x ≐ y := by
  have p : Γ ⊢[PRAAx] le one (num 4) := by ipra_le!
  have h := distance_triangle_same _ _ _ _ _ _ p (distance_symmetric _ _ _ _ p a) b
  exact le_antisymm (half_order h) (half_order (distance_symmetric _ _ _ _ p h))

#print axioms unique_integer

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborBox
