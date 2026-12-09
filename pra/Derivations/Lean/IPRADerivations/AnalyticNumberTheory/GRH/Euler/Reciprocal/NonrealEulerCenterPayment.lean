import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalLowerBounds
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalPowerDifference
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalRoundedPower

/-! An explicit finite payment for the nonreal margin at one from the
Euler product inequality at a rational shift. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonrealEulerCenterPayment

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul qzero canonical)
open GaussianRationalMetric (bounded distanceBounded qnormSq squaredTolerance squared_tolerance_represents)
open GaussianRationalLowerBounds (lower)
open GaussianRationalReciprocal (power bound_congr bounded_power bounded_product_one_left bounded_product_one_right)
open GaussianRationalPowerDifference (bounded_power_integer)
open GaussianRationalDistanceOrder (distance_triangle_same)
open GaussianRationalReconstruction (qsub_zero_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def eulerCombination (p z sq : PTm n) : PTm n :=
  qmul (power p (num 3)) (qmul (power z (num 4)) sq)

theorem combination_congr {p p' q q' r r' : PTm n}
    (hp : Γ ⊢[PRAAx] p ≐ p') (hq : Γ ⊢[PRAAx] q ≐ q') (hr : Γ ⊢[PRAAx] r ≐ r') :
    Γ ⊢[PRAAx] eulerCombination p q r ≐ eulerCombination p' q' r' :=
  GaussianRationalSyntheticDivision.qmul_congr
    (congrAp2 GaussianRationalReciprocal.powerF (.eqRefl _) hp)
    (GaussianRationalSyntheticDivision.qmul_congr
      (congrAp2 GaussianRationalReciprocal.powerF (.eqRefl _) hq) hr)

theorem combination_one :
    Γ ⊢[PRAAx] eulerCombination (GaussianRationalSyntheticDivision.qone : PTm n)
      GaussianRationalSyntheticDivision.qone GaussianRationalSyntheticDivision.qone ≐
      GaussianRationalSyntheticDivision.qone :=
  (GaussianRationalSyntheticDivision.qmul_congr (GaussianRationalRoundedPower.qone_power _)
    ((GaussianRationalSyntheticDivision.qmul_congr (GaussianRationalRoundedPower.qone_power _) (.eqRefl _)).eqTrans
      (GaussianReciprocalHorner.qmul_one_right _ GaussianRationalSyntheticDivision.qone_canonical))).eqTrans
    (GaussianReciprocalHorner.qmul_one_right _ GaussianRationalSyntheticDivision.qone_canonical)

def requiredDenominator (L M : PTm n) : PTm n := num 128*pw L (num 4)*M

private theorem upper_radius_at_least_one (q A B : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (hLo : Γ ⊢[PRAAx] lower q one one) (hHi : Γ ⊢[PRAAx] bounded q A B) :
    Γ ⊢[PRAAx] le B A := by
  have scalar : Γ ⊢[PRAAx] RationalArgmin.rationalLE (squaredTolerance one one) (squaredTolerance A B) :=
    RationalArgmin.transitive hLo hHi
  apply Common.le_of_sq_le
  exact le_congr (by ipra_ring) (by ipra_ring)
    (GaussianRationalMetric.comparison_to_cleared _ _ _ _ _ _
      (squared_tolerance_represents one one (le_refl one))
      (squared_tolerance_represents A B hB) scalar)

/-- If the shifted Euler product has norm at least one, the principal
factor costs at most 2E, and the square character costs at most M,
then a Lipschitz cost L/E gives the center margin L/E as soon as
E exceeds 128 L⁴ M. -/
theorem center_lower (p shifted square center E L M : PTm n)
    (hE : Γ ⊢[PRAAx] le one E)
    (hCenter : Γ ⊢[PRAAx] canonical center) (hShift : Γ ⊢[PRAAx] canonical shifted)
    (hPrincipal : Γ ⊢[PRAAx] bounded p (two*E) one)
    (hSquare : Γ ⊢[PRAAx] bounded square M one)
    (hNear : Γ ⊢[PRAAx] distanceBounded shifted center L E)
    (hEuler : Γ ⊢[PRAAx] lower (eulerCombination p shifted square) one one)
    (hPay : Γ ⊢[PRAAx] lt (requiredDenominator L M) E) :
    Γ ⊢[PRAAx] lower center L E := by
  refine .orE (RationalArgmin.total (qnormSq center) (squaredTolerance L E)) ?_ Prf.hyp0
  let Δ := RationalArgmin.rationalLE (qnormSq center) (squaredTolerance L E) :: Γ
  have upper : Δ ⊢[PRAAx] bounded center L E := Prf.hyp0
  have centerZero : Δ ⊢[PRAAx] distanceBounded center qzero L E :=
    bound_congr (qsub_zero_right center hCenter.wk).eqSymm (.eqRefl _) (.eqRefl _) upper
  have changed : Δ ⊢[PRAAx] bounded shifted (two*L) E :=
    bound_congr (qsub_zero_right shifted hShift.wk) (by ipra_ring) (.eqRefl _)
      (distance_triangle_same shifted center qzero L L E hE.wk hNear.wk centerZero)
  let D := pw E (num 4)
  let N := pw (two*E) (num 3)*(pw (two*L) (num 4)*M)
  have hD : Δ ⊢[PRAAx] le one D := pw_one_le hE.wk _
  have pBound := bounded_power_integer (Γ := Δ) p (two*E) (num 3) hPrincipal.wk
  have zBound := bounded_power (Γ := Δ) shifted (two*L) E (num 4) hE.wk changed
  have prod := bounded_product_one_right hD zBound hSquare.wk
  have all : Δ ⊢[PRAAx] bounded (eulerCombination p shifted square) N D :=
    bounded_product_one_left hD pBound prod
  have impossible := upper_radius_at_least_one (eulerCombination p shifted square) N D hD hEuler.wk all
  have p3 : Δ ⊢[PRAAx] pw (two*E) (num 3) ≐ num 8*pw E (num 3) :=
    (pw_mul_bases two E (num 3)).eqTrans (congrMul (pw_numeral 2 3) (.eqRefl _))
  have p4 : Δ ⊢[PRAAx] pw (two*L) (num 4) ≐ num 16*pw L (num 4) :=
    (pw_mul_bases two L (num 4)).eqTrans (congrMul (pw_numeral 2 4) (.eqRefl _))
  have expand : Δ ⊢[PRAAx] N ≐ pw E (num 3)*requiredDenominator L M :=
    (congrMul p3 (congrMul p4 (.eqRefl M))).eqTrans (by unfold requiredDenominator; ipra_ring)
  have below : Δ ⊢[PRAAx] lt N D :=
    lt_congr expand.eqSymm (pw_succ E (num 3)).eqSymm
      (Order.mul_lt_mul_left (pw_one_le hE.wk (num 3)) hPay.wk)
  exact le_lt_absurd _ impossible below

/-- An explicit positive cube shift sufficient for the center payment. -/
def cubeScale (L M : PTm n) : PTm n := succ (requiredDenominator L M)

theorem cube_scale_pays (L M : PTm n) :
    Γ ⊢[PRAAx] lt (requiredDenominator L M) (pw (cubeScale L M) (num 3)) := by
  let A := cubeScale L M
  have positive : Γ ⊢[PRAAx] le one A := Common.one_le_succ _
  have grow : Γ ⊢[PRAAx] le A (pw A (num 3)) :=
    le_congr (pw_one A) (.eqRefl _) (pw_le_pw_exp positive (Common.one_le_succ (num 2)))
  have advance : Γ ⊢[PRAAx] lt (requiredDenominator L M) A := le_refl A
  exact lt_of_lt_of_le advance grow

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonrealEulerCenterPayment
