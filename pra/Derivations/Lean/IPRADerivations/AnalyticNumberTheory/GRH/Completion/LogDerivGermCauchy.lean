import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.PrimeWindowNearOneVariation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FinitePolePilotChain
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Analysis.RationalArithmetic.Distances.MetricTactics

/-!
# Increment and slope of a table from a cap on a larger disk

Let `P` be a coefficient table of length `d+1` (descending coefficients), `L ≥ 1` and `E ≥ 1`
integers, and suppose the cap

    |P(w)| ≤ M   for every `w` with `|w| ≤ 2L`                    (`diskCap P (2L) 1 M 1`).

On the smaller disk `|z| ≤ L/E` this gives, by the finite Cauchy estimates of
`PrimeWindowNearOneCauchy` and `PrimeWindowNearOneVariation`:

* `disk_slope`: `|P'(z)| ≤ M` (for `d ≥ 1`); the circle of radius one about `z` lies in the disk
  `|w| ≤ L+1 ≤ 2L`;
* `disk_increment`: `|P(z) - P(0)| ≤ 8M/E` for canonical `z`, if `E ≥ 2`. The table is dilated
  by the factor `L` (`dilated P d (L/1)`), so that the disk `|w| ≤ 2L` becomes `|u| ≤ 2`, the unit
  circle about the centre lies in it, and `|z| ≤ L/E` becomes `|u| ≤ 1/E`.

Not proved here: nothing beyond the displayed hypotheses (length of the table, `d ≥ 1` for the
slope, `L ≥ 1`, `E ≥ 1` resp. `E ≥ 2`, the cap on `|w| ≤ 2L`, the position of `z`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.LogDerivGermCauchy

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded subst_radiusPoint)
open GaussianRationalHorner (canonical evaluate qadd qmul qmul_canonical qzero)
open GaussianRationalInvertibleNorm (qmul_roundtrip)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalPolynomialDilation (dilated dilated_length dilation_evaluation subst_dilated)
open GaussianRationalReconstruction (qsub_zero_right)
open GaussianRationalSyntheticDivision (qmul_zero_right qzero_canonical)
open GaussianRationalTranslation (translated translation_evaluation evaluate_congr subst_translated)
open GaussianRationalTravelScaling (inverse_radius)
open FinitePolePilotChain (diskCap disk_cap_at subst_diskCap)
open PrimeRemainderCauchyScaledCircle (evaluatedCircle unitCircle subst_unitCircle)
open PrimeWindowNearOneCauchy (derivative_bound)
open PrimeWindowNearOneVariation (difference_from_circle)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A point of the unit circle, multiplied by the radius `1/1`. -/
theorem unit_step (w : PTm n) (hw : Γ ⊢[PRAAx] unitCircle w) :
    Γ ⊢[PRAAx] bounded (qmul (radiusPoint one one) w) one one := by
  ipra_bound_arith with [radius_bounded one one (le_refl one), GaussianRationalPowerAlgebra.unit_bounded w hw]

/-! ## The slope -/

theorem slope_point (P d L E M z w : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ d)
    (hL : Γ ⊢[PRAAx] le one L) (hE : Γ ⊢[PRAAx] le one E)
    (cap : Γ ⊢[PRAAx] diskCap P (two*L) one M one) (hz : Γ ⊢[PRAAx] bounded z L E)
    (hw : Γ ⊢[PRAAx] unitCircle w) :
    Γ ⊢[PRAAx] bounded (evaluate (translated P d z) (qmul (radiusPoint one one) w)) M one := by
  let t := qmul (radiusPoint one one) w
  ipra_bound_congr (disk_cap_at _ _ _ _ _ (qadd z t) cap (by ipra_bound_arith with [unit_step w hw]))
    with [translation_evaluation P d z t hP]

theorem slope_circle (P d L E M z : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ d)
    (hL : Γ ⊢[PRAAx] le one L) (hE : Γ ⊢[PRAAx] le one E)
    (cap : Γ ⊢[PRAAx] diskCap P (two*L) one M one) (hz : Γ ⊢[PRAAx] bounded z L E) :
    Γ ⊢[PRAAx] evaluatedCircle (translated P d z) (radiusPoint one one) M one := by
  unfold evaluatedCircle
  ipra_enter [hw] with [hP,hL,hE,cap,hz] using [subst_length,subst_diskCap,subst_unitCircle,
    subst_radiusPoint,subst_translated]
  exact slope_point _ _ _ _ _ _ (var 0) hP hL hE cap hz hw

/-- **The slope on the disk.** `|P'(z)| ≤ M` for `|z| ≤ L/E`. -/
theorem disk_slope (P d L E M z : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ d)
    (hd : Γ ⊢[PRAAx] le one d) (hL : Γ ⊢[PRAAx] le one L) (hE : Γ ⊢[PRAAx] le one E)
    (cap : Γ ⊢[PRAAx] diskCap P (two*L) one M one) (hz : Γ ⊢[PRAAx] bounded z L E) :
    Γ ⊢[PRAAx] bounded (GaussianRationalHornerDerivative.evaluate P z) M one := by
  ipra_radius_mono (derivative_bound P d z one M hd (le_refl one) hP (slope_circle P d L E M z hP hL hE cap hz))

/-! ## The increment -/

theorem dilated_point (P d L M w : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ d)
    (hL : Γ ⊢[PRAAx] le one L) (cap : Γ ⊢[PRAAx] diskCap P (two*L) one M one)
    (hw : Γ ⊢[PRAAx] unitCircle w) :
    Γ ⊢[PRAAx] bounded (evaluate (translated (dilated P d (radiusPoint L one)) d qzero)
      (qmul (radiusPoint one one) w)) M one := by
  let r := radiusPoint L one
  let t := qmul (radiusPoint one one) w
  have heq := (translation_evaluation (dilated P d r) d qzero t (dilated_length P d r)).eqTrans
    (dilation_evaluation P d r (qadd qzero t) hP)
  have _ := hL
  ipra_bound_congr (disk_cap_at _ _ _ _ _ (qmul r (qadd qzero t)) cap
    (by ipra_bound_arith with [radius_bounded L one (le_refl one), unit_step w hw])) with [heq]

theorem dilated_circle (P d L M : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ d)
    (hL : Γ ⊢[PRAAx] le one L) (cap : Γ ⊢[PRAAx] diskCap P (two*L) one M one) :
    Γ ⊢[PRAAx] evaluatedCircle (translated (dilated P d (radiusPoint L one)) d qzero)
      (radiusPoint one one) M one := by
  unfold evaluatedCircle
  ipra_enter [hw] with [hP,hL,cap] using [subst_length,subst_diskCap,subst_unitCircle,
    subst_radiusPoint,subst_translated,subst_dilated,GaussianRationalHorner.subst_qzero]
  exact dilated_point _ _ _ _ (var 0) hP hL cap hw

/-- **The increment on the disk.** `|P(z) - P(0)| ≤ 8M/E` for canonical `z` with `|z| ≤ L/E`,
if `E ≥ 2`. -/
theorem disk_increment (P d L E M z : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ d)
    (hL : Γ ⊢[PRAAx] le one L) (hE : Γ ⊢[PRAAx] le two E)
    (cap : Γ ⊢[PRAAx] diskCap P (two*L) one M one) (hz : Γ ⊢[PRAAx] bounded z L E)
    (hzc : Γ ⊢[PRAAx] canonical z) :
    Γ ⊢[PRAAx] distanceBounded (evaluate P z) (evaluate P qzero) (num 8*M) E := by
  let r := radiusPoint L one
  let s := radiusPoint one L
  let u := qmul s z
  let Ps := dilated P d r
  have hE1 : Γ ⊢[PRAAx] le one E := le_trans Common.one_le_two hE
  have hu' : Γ ⊢[PRAAx] bounded u one E := by
    ipra_bound_arith with [radius_bounded one L hL, hE1]
  have hu0 : Γ ⊢[PRAAx] bounded (qsub u qzero) one E := by
    ipra_bound_congr hu' with [qsub_zero_right u (qmul_canonical s z)]
  have diff := difference_from_circle Ps d qzero u one one E M (dilated_length P d r)
    qzero_canonical (qmul_canonical s z) (le_refl one) hE1 hu0 (by ipra_le!) (dilated_circle P d L M hP hL cap)
  ipra_radius_mono diff with [
    (dilation_evaluation P d r u hP).eqTrans
      (evaluate_congr (.eqRefl P) (qmul_roundtrip r s z (inverse_radius one L (le_refl one) hL) hzc)),
    (dilation_evaluation P d r qzero hP).eqTrans (evaluate_congr (.eqRefl P) (qmul_zero_right r))]

#print axioms disk_slope
#print axioms disk_increment

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.LogDerivGermCauchy
