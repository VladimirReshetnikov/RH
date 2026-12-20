import IPRADerivations.Analysis.Gamma.CriticalPoints.NegativeIntervals.Location.GaussianGammaNegativeCriticalLocationComparison
import IPRADerivations.Analysis.RationalArithmetic.Distances.GaussianRationalLowerSlopeDistance

/-!
# Rational inverse slope for the native shifted negative digamma

At one independent precision, closeness of the actual shifted
digamma observations controls the input gap by the original lower
slope of one quarter. The estimate handles both endpoint orders.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianGammaNegativeIntervalNamedDigammaInverseSlope

open_ipra
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianGammaNegativeCriticalCorrection (guard)
open GaussianGammaNegativeCriticalEndpoints (nameF nameData)
open GaussianGammaNegativeCriticalLocationComparison (margin mixed_lower_at)
open GaussianPositiveRationalLogarithm (fraction)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric)
open GaussianRationalHorner (positive_product real_fraction_congr)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalSyntheticDivision (qadd_congr)
open RationalValueBounds (upper_congr upper_mono)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def inverseNumerator (H : PTm n) : PTm n := num 4*(H+num 5)

private theorem ordered_inverse (p a b c d N H : PTm n)
    (ha : Γ ⊢[PRAAx] guard a b) (hc : Γ ⊢[PRAAx] guard c d) (ho : Γ ⊢[PRAAx] le (d*a) (b*c))
    (h : Γ ⊢[PRAAx] distanceBounded (ap2 nameF p (nameData a b N)) (ap2 nameF p (nameData c d N)) H (unit p)) :
    Γ ⊢[PRAAx] distanceBounded (fraction a b) (fraction c d) (inverseNumerator H) (unit p) := by
  let P := unit p
  let x := ap2 nameF p (nameData a b N)
  let y := ap2 nameF p (nameData c d N)
  have hb := le_trans ha.andE₁ (le_of_lt ha.andE₂)
  have hd := le_trans hc.andE₁ (le_of_lt hc.andE₂)
  have hp := unit_positive (Γ := Γ) p
  have slope := upper_mono _ _ _ _ (num 5) P (positive_product _ _ hp hp)
    (mixed_lower_at p p a b c d N (.andI ha (.andI hc ho)))
    (le_of_eq_add (d := zero) (by dsimp only [P]; ipra_ring))
  have align : Γ ⊢[PRAAx] margin a b c d ≐ GaussianRationalLowerSlopeDistance.margin a b c d (num 4) :=
    real_fraction_congr (.eqRefl (monus (b*c) (d*a)))
      (show Γ ⊢[PRAAx] num 4*(d*b) ≐ num 4*b*d by ipra_ring)
  have lower := upper_congr ((RationalGaussianRealPart.real_add x (margin a b c d)).eqSymm.eqTrans
    (congrFst (qadd_congr (.eqRefl x) align))) (.eqRefl _) (.eqRefl _) (.eqRefl _) slope
  exact distance_congr (.eqRefl _) (.eqRefl _) (congrMul (.eqRefl (num 4)) (add_comm (num 5) H)) (.eqRefl _)
    (GaussianRationalLowerSlopeDistance.input_distance a b c d (num 4) x y H (num 5) P hb hd
      (by ipra_le 3) hp ho lower h)

theorem input_distance (p a b c d N H : PTm n) (ha : Γ ⊢[PRAAx] guard a b) (hc : Γ ⊢[PRAAx] guard c d)
    (h : Γ ⊢[PRAAx] distanceBounded (ap2 nameF p (nameData a b N)) (ap2 nameF p (nameData c d N)) H (unit p)) :
    Γ ⊢[PRAAx] distanceBounded (fraction a b) (fraction c d) (inverseNumerator H) (unit p) := by
  have hp := unit_positive (Γ := Γ) p
  refine .orE (le_total (d*a) (b*c)) ?_ ?_
  · exact ordered_inverse p a b c d N H ha.wk hc.wk Prf.hyp0 h.wk
  · exact distance_symmetric _ _ _ _ hp.wk
      (ordered_inverse p c d a b N H hc.wk ha.wk Prf.hyp0 (distance_symmetric _ _ _ _ hp.wk h.wk))

theorem actual_original_negative_interval_digamma_inverse_slope_closed :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 7
      (guard (var 1) (var 2) ⋏ guard (var 3) (var 4) ⟶
        distanceBounded (ap2 nameF (var 0) (nameData (var 1) (var 2) (var 5)))
          (ap2 nameF (var 0) (nameData (var 3) (var 4) (var 5))) (var 6) (unit (var 0)) ⟶
        distanceBounded (fraction (var 1) (var 2)) (fraction (var 3) (var 4)) (inverseNumerator (var 6)) (unit (var 0))) :=
  closeUniv 7 (.impI (.impI (input_distance _ _ _ _ _ _ _ Prf.hyp1.andE₁ Prf.hyp1.andE₂ Prf.hyp0)))

end LeanProofs.IPRA.Analysis.GaussianGammaNegativeIntervalNamedDigammaInverseSlope
