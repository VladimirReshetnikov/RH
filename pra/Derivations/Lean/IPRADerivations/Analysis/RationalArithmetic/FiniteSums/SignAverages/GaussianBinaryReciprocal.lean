import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.SignAverages.GaussianDiagonalPeak

/-! # A reciprocal name from one comparison at a selected word

The comparison can be made at any precision k ≥ 3. For a fast
Cauchy name, returning to observation three costs at most 1/4.
The word depends only on the finite data, not on k or the name. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianBinaryAverage

open_ipra

open GaussianBalancedRadiusArithmetic (unit_monotone)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameArithmetic (multiplyF multiplyData)
open GaussianNameEquivalence (point_at crossEquivalent)
open GaussianNameReciprocal (apart anchor nameF nameData name_fast product_one)
open GaussianNameRingLaws (oneF)
open GaussianRationalDistanceOrder (distance_radius_mono distance_triangle_same distance_two_errors)
open GaussianRationalLowerBounds (lower_congr)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalSyntheticDivision (qone)
open GaussianRealMaximum (lower_half)
open RationalArgmin (rationalLE)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem scale_three :
    Γ ⊢[PRAAx] unit (anchor (one : PTm n)) ≐ num 8 := by
  have e : Γ ⊢[PRAAx] anchor (one : PTm n) ≐ succ (succ one) := by
    unfold anchor
    ipra_ring
  exact (congrAp2 powF e (.eqRefl two)).eqTrans
    ((pw_succ two (succ one)).eqTrans ((congrMul
      ((pw_succ two one).eqTrans (congrMul (pw_one two) (.eqRefl _))) (.eqRefl _)).eqTrans
      (by ipra_ring)))

theorem apart_of_comparison (f : PR 2) (y k z : PTm n)
    (hz : Γ ⊢[PRAAx] rationalLE (fstT qone) (fstT z))
    (hf : Γ ⊢[PRAAx] pointCN f y) (hk : Γ ⊢[PRAAx] le (anchor one) k)
    (err : Γ ⊢[PRAAx] distanceBounded z (ap2 f k y) one (num 4)) :
    Γ ⊢[PRAAx] apart f one y := by
  have h8 : Γ ⊢[PRAAx] le one (num 8) := by ipra_pos
  have ret := distance_two_errors _ _ _ _ (num 8) (unit_positive _) (unit_positive _) h8
    (le_congr scale_three (.eqRefl _) (unit_monotone _ _ hk)) (le_congr scale_three (.eqRefl _) (le_refl _))
    (point_at f y k (anchor one) hf)
  have near := distance_radius_mono _ _ _ _ two (num 8) (by ipra_pos) h8
    (le_of_eq_add (d := zero) (by ipra_ring)) err
  have back := distance_triangle_same _ _ _ _ _ _ h8 near ret
  exact lower_congr (.eqRefl _) (.eqRefl _) (pw_one two).eqSymm
    (lower_half z _ hz (distance_radius_mono _ _ _ _ one two h8 Common.one_le_two
      (le_of_eq_add (d := zero) (by ipra_ring)) back))

theorem name_inverse (B : PTm 3) (g : PTm 2) (N x : PTm n) (f : PR 2) (y k : PTm n)
    (hf : Γ ⊢[PRAAx] pointCN f y) (hk : Γ ⊢[PRAAx] le (anchor one) k)
    (err : Γ ⊢[PRAAx] distanceBounded (denominator B g N x) (ap2 f k y) one (num 4)) :
    Γ ⊢[PRAAx] pointCN (nameF f) (nameData one y) ⋏
      crossEquivalent (multiplyF f (nameF f)) oneF (multiplyData f (nameF f) y (nameData one y)) y := by
  have ha := apart_of_comparison f y k _ (diagonal_peak B g N x) hf hk err
  exact .andI (name_fast f _ _ hf ha) (product_one f _ _ hf ha)

#print axioms apart_of_comparison
#print axioms name_inverse

end LeanProofs.IPRA.Analysis.GaussianBinaryAverage
