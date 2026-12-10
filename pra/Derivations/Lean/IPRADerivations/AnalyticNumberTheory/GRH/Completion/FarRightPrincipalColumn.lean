import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FarRightPrincipalChart
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FarRightPrincipalValue
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FarRightPrincipalSlope
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FarRightPrincipalQuotient
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerPrincipalColumn
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightStripSplitMargin
import IPRADerivations.Foundations.PowerTactics

/-!
# The principal Euler prefix on the strip `2 ≤ Re s ≤ 3` against the pole and the Taylor table

## Reference

`New/Reduction/Zeros/PrimeError.lean`, lines 52–58 and 338–348: for the principal character
`−L'/L(s, χ₀) = 1/(s − 1) − E'/E(s)`, `E = entireL χ₀ = (s − 1)·L(s, χ₀)`, for `Re s > 1`.

## What is proved

`PrimeWindowTowerPrincipalColumn.principal_column_at_vertex` proves the finite form of this
identity at vertices near `1` (`H ≤ 8`, the vertex in the disk of radius `1/collarScale q J` about
`1`). This module proves it at the vertices `z = centeredVertex J b H a j` of the strip
`2b ≤ a ≤ 3b`, `j ≤ 2bH`, `H ≤ J + 8`, by the same route, with three changes:

* the value link is `FarRightPrincipalValue.report_against_raw_product_strip` (`H ≤ J + 8`);
* the displacement `x = z − c` from the pole is not small: `|x| ≤ H + 4`
  (`displacement_bounded`, from `|s| ≤ 3 + H`), so the slope link is
  `FarRightPrincipalSlope.derivative_against_raw_slope_cap` and the algebra is
  `FarRightPrincipalQuotient.euler_against_pole_model_cap`; and `|x| ≥ 1/b`
  (`displacement_lower_strip`);
* the lower bound of the table is not the collar guard near `1` but the margin of the right strip,
  `|G(z)| ≥ 1/8` at the stage `reportStage q J u`
  (`PrincipalRightStripSplitMargin.strip_evaluator_data`, at the report length `reportLength u`).

`principal_column_strip`: with `X = cutoff R t`,

    `|eulerPrefix q p K p a b j (bH) b X 0 − principalModel q J (reportStage q J u) z|
       ≤ columnError q J H l r / (2^l·2^r)`,

`columnError q J H l r = ((6 + 2(H + 4))·16 + derivativeCap q J·512)·2^r + (16·(H + 4)·3)·2^l`,
`eulerPrefix … = Σ_{t ≤ X, gcd(t,q)=1} Λ(t)·t^{-s}` and
`principalModel q J k z = 1/(z − c) − G_k'(z)/G_k(z)`.

Also `strip_gap`: on the strip the gap condition `a/b ≥ 1 + 1/R` holds with `R = 1`.

Not proved here: the hypotheses of `principal_column_strip` other than the position of the vertex
are inequalities between explicit terms, those of `principal_column_at_vertex`: the stage `u`, the
phase clock `p` and the weight clock `K` above explicit floors (`hu₀ hu₁ hN₀ hN₁ hp₀ hp₁ hK₀ hK₁
hKstep hpe hKe`), the cutoff conditions `hXB hBD hXe hshell`, and the payments
`payValue payDelta logPay meshPay payFloor`. No hypothesis concerns a value of the table or of a
prefix. No parameter schedule satisfying them is constructed here.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.FarRightPrincipalColumn

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (bounded_radius_mono bounded_radius_mono_den
  bounded_radius_mono_one unit unit_positive)
open GaussianDominantPairAlgebra (radius_bounded radiusPoint)
open GaussianDyadicHyperbolaTail (thresholdAt)
open GaussianDyadicRowTail (cutoff)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalDistanceOrder (distance_radius_mono_den)
open GaussianRationalFiniteSum (sum_canonical)
open GaussianRationalHorner (evaluate positive_product qadd)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalMetric (bounded distanceBounded qsub qnegative)
open GaussianRationalPowerDifference (bounded_sum_one)
open GaussianRationalReciprocal (bound_congr bounded_negative qone qone_bounded)
open GaussianRationalSyntheticDivision (qadd_congr qsub_congr)
open GaussianReciprocalHorner (qadd_commutative)
open GaussianReconstructionRoots (difference_chain)
open PrimeRemainderPrincipalLogDerivative (reportStage reportLength report_length_large)
open PrimeRemainderPrincipalPrefixStep (logHead)
open PrimeRemainderPrincipalRealDerivative (meshError)
open PrimeRemainderRetainedRealChart (forward_chart_guard)
open PrincipalPrescribedCofinalComparison (length phaseFloor weightFloor)
open PrincipalRightStripSplitMargin (strip_evaluator_data)
open PrincipalRightUniformDerivative (derivativeCap scheduled_derivative_bounded)
open PrincipalRightVaryingMomentProduct (phaseClock prefix_product_against_logHead)
open PrincipalRightVaryingMomentRetiming (eulerPrefix)
open PrincipalTaylorActiveRadius (centered_vertex_three_eighths_gap)
open PrincipalTaylorCommonRowError (rawHead)
open PrincipalTaylorSplit (source)
open PrincipalTaylorStageAgreement (queryStage)
open QuadraticRightBoxGrid (centeredVertex)
open RawCharacterDyadicRate (gap)
open RetainedHorizontalContourGeometry (point)
open RetainedVaryingEulerCutoff (cutoffClocks)
open RetainedVaryingEulerLogTail (rate mass)
open RetainedWideVertexAgreement (vertex_ordinate_bound)
open PrimeWindowTowerPrincipalColumn (principalModel)
open PrimeWindowTowerPrincipalSlope (forwardVertex forward_increment_at)
open PrimeWindowTowerPrincipalValue (tailCost witnessLength)
open FarRightPrincipalChart (chart_vertex_point chart_shift pole_vertex shifted_point_lower)
open FarRightPrincipalValue (report_against_raw_product_strip)
open FarRightPrincipalSlope (derivative_against_raw_slope_cap)
open FarRightPrincipalQuotient (euler_against_pole_model_cap)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The displacement from the pole on the strip -/

/-- On the strip the gap condition `a/b ≥ 1 + 1/R` holds with `R = 1`. -/
theorem strip_gap (a b : PTm n) (hleft : Γ ⊢[PRAAx] le (two*b) a) : Γ ⊢[PRAAx] gap one a b :=
  .andI (le_trans (le_of_eq_add (d := b) (by ipra_ring)) hleft)
    (le_congr (.eqRefl _) (one_mul a).eqSymm hleft)

/-- `|s| ≤ 3 + H` for `s = a/b + i(j − bH)/b` with `a ≤ 3b`, `j ≤ 2bH`. -/
theorem point_bounded (a b j H : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (h3 : Γ ⊢[PRAAx] le a (num 3*b)) (hj : Γ ⊢[PRAAx] le j (two*(b*H))) :
    Γ ⊢[PRAAx] bounded (point a b j (b*H)) (num 3+H) one := by
  have split : Γ ⊢[PRAAx] point a b j (b*H) ≐
      qadd (radiusPoint a b) (qnegative (ComplexPhase.coefficient j (b*H) b)) := by
    ipra_gauss_eq with [hb] using [point, radiusPoint, GaussianDominantPairAlgebra.radiusNumerator,
      ComplexPhase.coefficient, ComplexPhase.numerator]
  exact bound_congr split.eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_sum_one
      (bounded_radius_mono _ _ _ _ _ hb (le_refl _)
        (le_congr (Common.mul_one_right a).eqSymm (.eqRefl _) h3) (radius_bounded a b hb))
      (bounded_negative _ _ _ (le_refl one) (vertex_ordinate_bound b H j hb hj)))

/-- The displacement of a vertex from the pole is `s − 1`. -/
theorem displacement_point (J a b j H : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] qsub (point a b j (b*H)) qone ≐
      qsub (centeredVertex J b H a j) (centeredVertex J one zero one zero) :=
  (qsub_congr (chart_vertex_point J a b j H hb).eqSymm (.eqRefl _)).eqTrans
    ((chart_shift J (centeredVertex J b H a j)).eqTrans
      (qsub_congr (.eqRefl _) (pole_vertex J).eqSymm))

/-- **`|z − c| ≤ H + 4` on the strip.** -/
theorem displacement_bounded (J a b j H : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (h3 : Γ ⊢[PRAAx] le a (num 3*b)) (hj : Γ ⊢[PRAAx] le j (two*(b*H))) :
    Γ ⊢[PRAAx] bounded (qsub (centeredVertex J b H a j) (centeredVertex J one zero one zero))
      (num 3+H+one) one :=
  bound_congr (displacement_point J a b j H hb) (.eqRefl _) (.eqRefl _)
    (show Γ ⊢[PRAAx] bounded (qsub (point a b j (b*H)) qone) (num 3+H+one) one from
      bounded_sum_one (point_bounded a b j H hb h3 hj)
        (bounded_negative _ _ _ (le_refl one) qone_bounded))

/-- **`|z − c| ≥ 1/b` right of one.** -/
theorem displacement_lower_strip (J a b j H : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (ha : Γ ⊢[PRAAx] lt b a) :
    Γ ⊢[PRAAx] lower (qsub (centeredVertex J b H a j) (centeredVertex J one zero one zero))
      one b :=
  lower_congr (displacement_point J a b j H hb) (.eqRefl _) (.eqRefl _)
    (shifted_point_lower a b j (b*H) hb ha)

/-! ### The column -/

/-- The error numerator of `principal_column_strip`, over `2^l·2^r`. -/
def columnError (q J H l r : PTm n) : PTm n :=
  ((num 6+two*(num 3+H+one))*(two*num 8)+derivativeCap q J*((two*num 8)*num 8*num 4))*unit r+
    (((two*num 8)*(num 3+H+one))*num 3)*unit l

/-- **The principal column at a vertex of the strip `2 ≤ Re s ≤ 3`.** -/
theorem principal_column_strip (q J u steps K p b H a j R t D B s l r : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b)
    (hleft : Γ ⊢[PRAAx] le (two*b) a) (h3 : Γ ⊢[PRAAx] le a (num 3*b))
    (hj : Γ ⊢[PRAAx] le j (two*(b*H))) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hR : Γ ⊢[PRAAx] le one R) (hgap : Γ ⊢[PRAAx] gap R a b)
    (hD : Γ ⊢[PRAAx] le one D) (hP : Γ ⊢[PRAAx] le (num 7) p)
    (hXB : Γ ⊢[PRAAx] le (cutoff R t) (unit B)) (hBD : Γ ⊢[PRAAx] le B D)
    (hls : Γ ⊢[PRAAx] le l s)
    (hu₀ : Γ ⊢[PRAAx] le (queryStage q J s a j (b*H)) u)
    (hu₁ : Γ ⊢[PRAAx] le (queryStage q J s (a*D+b) (j*D) ((b*D)*H)) u)
    (hshell : Γ ⊢[PRAAx] le (tailCost (num 3+H+one+one) R*unit s) (unit t))
    (hN₀ : Γ ⊢[PRAAx] le (cutoff R t) (length q J (witnessLength s q J a j (b*H)) steps))
    (hN₁ : Γ ⊢[PRAAx] le (cutoff R t)
      (length q J (witnessLength s q J (a*D+b) (j*D) ((b*D)*H)) steps))
    (hp₀ : Γ ⊢[PRAAx] le
      (phaseFloor q J (witnessLength s q J a j (b*H)) steps a b j (b*H) b) p)
    (hp₁ : Γ ⊢[PRAAx] le
      (phaseFloor q J (witnessLength s q J (a*D+b) (j*D) ((b*D)*H)) steps (a*D+b) (b*D) (j*D)
        ((b*D)*H) (b*D)) p)
    (hK₀ : Γ ⊢[PRAAx] le (weightFloor q J (witnessLength s q J a j (b*H)) p b) K)
    (hK₁ : Γ ⊢[PRAAx] le
      (weightFloor q J (witnessLength s q J (a*D+b) (j*D) ((b*D)*H)) p (b*D)) K)
    (hKstep : Γ ⊢[PRAAx] le (PrimeRemainderRealWeightStep.weightFloor p b D) K)
    (payValue : Γ ⊢[PRAAx] le ((D*(num 4+num 4))*unit l) (two*unit s))
    (payDelta : Γ ⊢[PRAAx] le
      ((num 34*(D*D)*cutoff R t+(two*((B*B)*unit p+num 14*(D*D)))*(one+B))*unit l)
      (two*(D*unit p)))
    (logPay : Γ ⊢[PRAAx] le ((two*B*(one+B))*unit l) D)
    (meshPay : Γ ⊢[PRAAx] le (meshError q J*unit l) D)
    (payFloor : Γ ⊢[PRAAx] le (num 4*(two*num 8)) (unit l))
    (hXe : Γ ⊢[PRAAx] le (thresholdAt (rate b zero) (mass b zero) (mass b zero) (unit r))
      (cutoff R t))
    (hpe : Γ ⊢[PRAAx] le (phaseClock r (cutoff R t)) p)
    (hKe : Γ ⊢[PRAAx] cutoffClocks (cutoff R t) K p a b j (b*H) b) :
    Γ ⊢[PRAAx] distanceBounded (eulerPrefix q p K p a b j (b*H) b (cutoff R t) zero)
      (principalModel q J (reportStage q J u) (centeredVertex J b H a j))
      (columnError q J H l r) (unit l*unit r) := by
  have ha : Γ ⊢[PRAAx] lt b a :=
    le_trans (show Γ ⊢[PRAAx] le (succ b) (two*b) by ipra_le! with [hb]) hleft
  have hba : Γ ⊢[PRAAx] le b a := le_of_lt ha
  have a4 : Γ ⊢[PRAAx] le a (num 4*b) := le_trans h3 (mul_le_mul_right b (le_succ_self (num 3)))
  have half : Γ ⊢[PRAAx] le b (two*a) :=
    le_trans hba (le_congr (one_mul a) (.eqRefl _) (mul_le_mul_right a Common.one_le_two))
  have hCpos : Γ ⊢[PRAAx] le one (num 3+H+one) := le_add_left one (num 3+H)
  have hx := displacement_bounded (Γ := Γ) J a b j H hb h3 hj
  have hxl := displacement_lower_strip (Γ := Γ) J a b j H hb ha
  have hx' : Γ ⊢[PRAAx] bounded
      (qsub (centeredVertex J b H a j) (centeredVertex J one zero one zero))
      (num 3+H+one+one) one := bounded_radius_mono_one (le_add_right _ one) hx
  have hC₁ : Γ ⊢[PRAAx] bounded
      (qsub (forwardVertex J b H a j D) (centeredVertex J one zero one zero))
      (num 3+H+one+one) one :=
    bound_congr ((difference_chain (forwardVertex J b H a j D) (centeredVertex J b H a j)
        (centeredVertex J one zero one zero)).eqSymm.eqTrans
      ((qadd_congr (forward_increment_at J b H a j D hb hD) (.eqRefl _)).eqTrans
        (qadd_commutative _ _))).eqSymm (.eqRefl _) (.eqRefl _)
      (bounded_sum_one hx (bounded_radius_mono_den (le_refl one) hD (radius_bounded one D hD)))
  have futureGap : Γ ⊢[PRAAx] gap R (a*D+b) (b*D) :=
    .andI (le_trans (mul_le_mul_right D hba) (le_add_right (a*D) b))
      (le_trans (le_congr (show Γ ⊢[PRAAx] succ R*b*D ≐ succ R*(b*D) by ipra_ring) (.eqRefl _)
        (mul_le_mul_right D hgap.andE₂))
        (le_congr (.eqRefl _) (show Γ ⊢[PRAAx] R*a*D+R*b ≐ R*(a*D+b) by ipra_ring)
          (le_add_right (R*a*D) (R*b))))
  have chart0 := report_against_raw_product_strip s q J u steps K p b H a j R t
    (num 3+H+one+one) hq hb hba a4 hj hH hP hR hgap hx' hu₀ hshell hN₀ hp₀ hK₀
  have chart1 := report_against_raw_product_strip s q J u steps K p (b*D) H (a*D+b) (j*D) R t
    (num 3+H+one+one) hq (positive_product _ _ hb hD)
    (le_trans (mul_le_mul_right D hba) (le_add_right (a*D) b))
    (forward_chart_guard a b D h3 hD)
    (le_congr (.eqRefl _) (show Γ ⊢[PRAAx] two*(b*H)*D ≐ two*((b*D)*H) by ipra_ring)
      (mul_le_mul_right D hj))
    hH hP hR futureGap hC₁ hu₁ hshell hN₁ hp₁ hK₁
  have der := derivative_against_raw_slope_cap q J (reportStage q J u) K p b H a j D B
    (cutoff R t) s l (num 3+H+one) hq hb hba h3 hj hH hD hP hXB hBD hKstep hx chart0 chart1
    payValue payDelta logPay meshPay
  have guard : Γ ⊢[PRAAx] lower
      (evaluate (source q J (reportStage q J u)) (centeredVertex J b H a j)) one (num 8) :=
    (strip_evaluator_data q J (reportLength u) b H a j hq (report_length_large u) hb hleft a4 hj
      hH).andE₂.andE₂.andE₁
  have capD := scheduled_derivative_bounded q J (reportStage q J u) (centeredVertex J b H a j) hq
    (centered_vertex_three_eighths_gap J b H a j hb half a4
      (le_congr (.eqRefl _) (by ipra_ring) hj) hH)
  have val := distance_radius_mono_den (unit_positive l) (unit_monotone hls) chart0
  have euler := prefix_product_against_logHead r q K p a b j (b*H) b (cutoff R t) hq hb ha hb hXe
    hpe hKe
  exact euler_against_pole_model_cap
    (evaluate (source q J (reportStage q J u)) (centeredVertex J b H a j))
    (GaussianRationalHornerDerivative.evaluate (source q J (reportStage q J u))
      (centeredVertex J b H a j))
    (qsub (centeredVertex J b H a j) (centeredVertex J one zero one zero))
    (rawHead (cutoff R t) q K p a b j (b*H) b) (logHead (cutoff R t) q K p a b j (b*H) b)
    (eulerPrefix q p K p a b j (b*H) b (cutoff R t) zero) (num 8) (derivativeCap q J) b
    (num 3+H+one) (num 4) (num 6+two*(num 3+H+one)) (unit l) (num 3) (unit r)
    (Common.one_le_succ (num 7)) hb hCpos (unit_positive l) (unit_positive r) guard capD hxl hx
    (sum_canonical _ _ _) val der payFloor euler

#print axioms displacement_bounded
#print axioms principal_column_strip

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FarRightPrincipalColumn
