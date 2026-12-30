import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianRationalRelativeNormAlgebra

/-! # Converting an absolute error bound to a relative one

If the reference magnitude is at least B/T, an error of at most
(W/L)(B/T) is at most W/L times the reference magnitude. Clearing
the denominators requires no division by the reference value. -/

set_option autoImplicit false
set_option maxHeartbeats 1460000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianRationalRelativeNormAlgebra

open_ipra

open GaussianRationalHorner (positive_product)
open GaussianRationalL1 (rawDen raw_den_positive raw_represents)
open GaussianRationalMetric (bounded bounded_to_cleared comparison_to_cleared
  qnormSq qnormSq_represents squaredTolerance squared_tolerance_represents)
open RationalArgmin (rationalLE)

variable {n : ℕ} {Γ : List (Fm PTm n)} {u y W B L T : PTm n}

theorem relative_of_absolute (ht : Γ ⊢[PRAAx] le one T) (hl : Γ ⊢[PRAAx] le one L)
    (h : Γ ⊢[PRAAx] bounded u (W*B) (L*T))
    (hy : Γ ⊢[PRAAx] rationalLE (squaredTolerance B T) (qnormSq y)) :
    Γ ⊢[PRAAx] relative u W L y := by
  have upper := bounded_to_cleared _ _ _ _ _ (raw_den_positive u)
    (positive_product _ _ hl ht) (raw_represents u) h
  have lower := comparison_to_cleared _ _ _ _ _ _ (squared_tolerance_represents B T ht)
    (qnormSq_represents _ _ _ (raw_den_positive y) (raw_represents y)) hy
  apply of_cleared
  apply RationalValueBounds.positive_cancel (positive_product _ _ ht ht)
  refine le_trans (le_congr ?_ (.eqRefl _) (mul_le_mul_right (rawDen y*rawDen y) upper))
    (le_congr ?_ ?_ (mul_le_mul_right (W*W*(rawDen u*rawDen u)) lower))
  all_goals ipra_ring

#print axioms relative_of_absolute

end LeanProofs.IPRA.Analysis.GaussianRationalRelativeNormAlgebra
