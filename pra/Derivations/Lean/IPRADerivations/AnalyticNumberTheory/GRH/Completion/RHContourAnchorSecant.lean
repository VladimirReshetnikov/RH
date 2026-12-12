import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourAnchorEuler
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightUniformDerivative
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedTaylorRightDividedDifference

/-! Compare logarithmic derivatives at opposite ends of the same real
secant. The two evaluations may use different Taylor stages. A precision
of twice the mesh exponent absorbs the inverse mesh factor. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourAnchorSecant

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianFastValueCut (distance_difference_same)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same
  distance_radius_mono distance_radius_mono_den norm_from_distance_same)
open GaussianRationalHorner (qmul)
open GaussianRationalInvertibleNorm (qmul_roundtrip)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (bounded distanceBounded qnegative qsub qsub_canonical)
open GaussianRationalQuotientPerturbation (quotient quotient_distance)
open GaussianRationalReciprocal (bound_congr bounded_product bounded_negative qone)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalTravelScaling (inverse_radius)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def slope (x y b : PTm n) := qmul (radiusPoint b one) (qsub y x)

theorem reverse (x y u A b : PTm n)
    (h : Γ ⊢[PRAAx] distanceBounded
      (qmul (qnegative (radiusPoint b one)) (qsub x y)) u A b) :
    Γ ⊢[PRAAx] distanceBounded (slope x y b) u A b :=
  distance_congr (by unfold slope; ipra_gauss_eq) (.eqRefl _) (.eqRefl _) (.eqRefl _) h

theorem reverse_step (x y b : PTm n) (h : Γ ⊢[PRAAx] qsub y x ≐ radiusPoint one b) :
    Γ ⊢[PRAAx] qsub x y ≐ qnegative (radiusPoint one b) := by
  ipra_rw [← h]
  ipra_gauss_eq

theorem reverse_inverse (b : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] qmul (qnegative (radiusPoint b one)) (qnegative (radiusPoint one b)) ≐ qone := by
  refine .eqTrans ?_ (inverse_radius one b (le_refl _) hb)
  ipra_gauss_eq

theorem reverse_bound (b : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] bounded (qnegative (radiusPoint one b)) one b :=
  bounded_negative _ _ _ hb (radius_bounded one b hb)

private theorem increment (x y u A M b : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hu : Γ ⊢[PRAAx] bounded u M one)
    (early : Γ ⊢[PRAAx] distanceBounded (slope x y b) u A b) :
    Γ ⊢[PRAAx] distanceBounded y x (A+M) b := by
  have cap := norm_from_distance_same (le_refl one)
    (distance_radius_mono_den (le_refl _) hb early) hu
  have cancel' := qmul_roundtrip _ _ _ (inverse_radius b one hb (le_refl _)) (qsub_canonical y x)
  exact bound_congr cancel' (one_mul _) (Common.mul_one_right _)
    (bounded_product _ _ _ _ _ _ hb (le_refl _) (radius_bounded _ _ hb) cap)

def error (A M B : PTm n) := (A+num 4+A)*B+M*(B*B*(two+(A+M)))

/-- At the late stage the derivative is estimated backwards from y'.
At the earlier stage the derivative is estimated forwards from x.
Only the earlier stage needs an absolute derivative bound. -/
theorem compare (x y x' y' u v A M B b s : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hB : Γ ⊢[PRAAx] le one B)
    (hs : Γ ⊢[PRAAx] le (b*b) (unit s))
    (fx : Γ ⊢[PRAAx] lower x one B) (fy : Γ ⊢[PRAAx] lower y' one B)
    (hu : Γ ⊢[PRAAx] bounded u M one)
    (early : Γ ⊢[PRAAx] distanceBounded (slope x y b) u A b)
    (late : Γ ⊢[PRAAx] distanceBounded (slope x' y' b) v A b)
    (hx : Γ ⊢[PRAAx] distanceBounded x' x two (unit s))
    (hy : Γ ⊢[PRAAx] distanceBounded y' y two (unit s)) :
    Γ ⊢[PRAAx] distanceBounded (quotient v y') (quotient u x) (error A M B) b := by
  have pos := unit_positive (Γ := Γ) s
  have paid : Γ ⊢[PRAAx] le b (unit s) :=
    le_trans (le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left b hb)) hs
  have norm := distance_triangle_same _ _ _ _ _ _ hb (distance_radius_mono_den hb paid hy)
    (increment _ _ _ _ _ _ hb hu early)
  have slopes : Γ ⊢[PRAAx] distanceBounded (slope x' y' b) (slope x y b) (num 4) b :=
    distance_radius_mono _ _ _ _ _ _ pos hb
      (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left (num 4) hs))
      (distance_mul_left_one pos (radius_bounded b one (le_refl _))
        (distance_difference_same _ _ _ _ _ _ _ pos hy hx))
  exact quotient_distance _ _ _ _ _ _ _ _ _ _ hB hB hb fy fx hu
    (distance_triangle_same _ _ _ _ _ _ hb
      (distance_triangle_same _ _ _ _ _ _ hb (distance_symmetric _ _ _ _ hb late) slopes) early)
    norm

#print axioms compare

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourAnchorSecant
