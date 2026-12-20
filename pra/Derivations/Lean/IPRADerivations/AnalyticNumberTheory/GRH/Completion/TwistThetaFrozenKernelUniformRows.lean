import IPRADerivations.Analysis.Names.Approximation.GaussianSampleRadius
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaFrozenKernelCell
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightCompactVariation
import IPRADerivations.Core.OrderTactics

/-! Compare the original literal Mellin rows with the frozen quadratic
Euler evaluator using one error budget for the entire compact mesh. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaFrozenKernelUniformRows

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono bounded_radius_mono_one)
open GaussianCompactLogarithmBounds (domain)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianEulerCompactPowerMajorant (majorant original_power_observation)
open GaussianEulerIntegrandName (powerF powerData power_regular)
open GaussianEulerSquareKernel (doubled)
open GaussianEuclideanDistanceName (pointCN)
open GaussianGammaCanonicalExponent (constantF constant_at)
open GaussianGammaEulerHeadLower (translated)
open GaussianNameArithmetic (multiply_at product_distance recode_congr)
open GaussianNameBounds (U)
open GaussianNameEquivalence (point_at)
open GaussianNamedInverseRate (rateNumerator rateDenominator denominator_positive)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_triangle_same distance_two_errors)
open GaussianRationalHorner (ofGaussian ofGaussian_canonical qmul qmul_canonical)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPowerAlgebra (power_one)
open GaussianRationalReciprocal (power power_zero bound_congr bounded_product_one qone_bounded)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qmul_congr)
open TwistThetaFrozenKernelCell (phaseF phaseData phaseClock gaussianClock original_cell_distance)
open TwistThetaGammaFrozenPiScale (numerator denominator)
open TwistThetaGaussianFrozenDecay (frozenClock)
open TwistThetaOriginalGaussian (weightF weightData)
open TwistThetaRightCompactVariation (integrand)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rowError (R E T : PTm n) : PTm n := num 4*(T*majorant R E T)+num 6

private theorem later_distance (F : PR 2) (x s p q : PTm n) (h : Γ ⊢[PRAAx] pointCN F x)
    (hp : Γ ⊢[PRAAx] le s p) (hq : Γ ⊢[PRAAx] le s q) : Γ ⊢[PRAAx]
    distanceBounded (ap2 F p x) (ap2 F q x) two (unit s) :=
  distance_two_errors _ _ _ _ _ (unit_positive p) (unit_positive q) (unit_positive s)
    (GaussianExponentialReference.unit_monotone hp) (GaussianExponentialReference.unit_monotone hq)
    (point_at F x p q h)

private theorem monomial_bound (a b j E T : PTm n) (ht : Γ ⊢[PRAAx] domain a b E T)
    (hT : Γ ⊢[PRAAx] le one T) (hj : Γ ⊢[PRAAx] le j one) : Γ ⊢[PRAAx]
    bounded (power (radiusPoint a b) j) T one := by
  let u := radiusPoint a b
  ipra_cases (lt_or_eq_of_le hj) as [low, same] with [ht, hT]
  · have h := le_antisymm (Order.le_of_lt_succ low) (zero_le j)
    have m := (congrAp2 GaussianRationalReciprocal.powerF h (.eqRefl u)).eqTrans (power_zero u)
    exact bound_congr m.eqSymm (.eqRefl _) (.eqRefl _) (bounded_radius_mono_one hT qone_bounded)
  · have hb := ht.andE₁.andE₂
    have m := (congrAp2 GaussianRationalReciprocal.powerF same (.eqRefl u)).eqTrans
      (power_one u (ofGaussian_canonical _ _ hb))
    have b := bounded_radius_mono u a b T one hb (le_refl one)
      (le_congr (Common.mul_one_right a).eqSymm (.eqRefl _) ht.andE₂.andE₂) (radius_bounded a b hb)
    exact bound_congr m.eqSymm (.eqRefl _) (.eqRefl _) b

private theorem phase_radius (z R B a b j E T : PTm n)
    (hs : Γ ⊢[PRAAx] GaussianEulerExponentCompactBounds.source z R B E)
    (ht : Γ ⊢[PRAAx] domain a b E T) (hT : Γ ⊢[PRAAx] le one T)
    (hj : Γ ⊢[PRAAx] le j one) : Γ ⊢[PRAAx]
    le (U phaseF (phaseData z B a b j)) (two*(T*majorant R E T)+two) := by
  let m := power (radiusPoint a b) j
  let x := powerData z B a b
  let h := phaseClock zero z B a b j
  let w := ap2 powerF h x
  have read := (multiply_at (Γ := Γ) constantF powerF m x zero).eqTrans
    ((recode_congr (qmul_congr (constant_at h m) (.eqRefl w))).eqTrans
      (GaussianExponentialReference.recode_fixed _ (qmul_canonical _ _)))
  apply GaussianSampleRadius.radius_le
  exact bound_congr read.eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_product_one (monomial_bound a b j E T ht hT hj)
      (original_power_observation h z R B E T a b hs ht))

private theorem literal_retime (s p q t u z R B a b j E T x : PTm n)
    (hs : Γ ⊢[PRAAx] GaussianEulerExponentCompactBounds.source z R B E)
    (ht : Γ ⊢[PRAAx] domain a b E T) (hT : Γ ⊢[PRAAx] le one T)
    (hj : Γ ⊢[PRAAx] le j one) (hp : Γ ⊢[PRAAx] le s p) (hq : Γ ⊢[PRAAx] le s q)
    (h₁ : Γ ⊢[PRAAx] le s t) (h₂ : Γ ⊢[PRAAx] le s u) : Γ ⊢[PRAAx]
    distanceBounded (integrand p q z B a b j x) (integrand t u z B a b j x)
      (two*(T*majorant R E T)+two) (unit s) := by
  let D := unit s
  let G := weightData a b x
  let P := powerData z B a b
  let m := power (radiusPoint a b) j
  let M := majorant R E T
  have hpReg := power_regular z B a b (.andI hs.andE₁ ht.andE₁)
  have hG : Γ ⊢[PRAAx] pointCN weightF G := by
    have signed := TwistThetaGaussianShiftIdentity.weight_signed a b x ht.andE₁.andE₂
    ipra_name_regular with [signed]
  have phase := later_distance powerF P s p t hpReg hp h₁
  have gaussian := distance_mul_left_one (unit_positive s) (monomial_bound a b j E T ht hT hj)
    (later_distance weightF G s q u hG hq h₂)
  have hNorm := (TwistThetaRightGaussianBounds.sample_bounds a b j x q ht.andE₁.andE₁ ht.andE₁.andE₂ hj).andE₁
  have raw := product_distance (ap2 powerF p P) (ap2 powerF t P) (qmul m (ap2 weightF q G))
    (qmul m (ap2 weightF u G)) two (T*two) D one M (unit_positive s) phase gaussian hNorm
    (original_power_observation t z R B E T a b hs ht)
  exact distance_congr (.eqRefl _) (.eqRefl _) (by unfold M; ipra_ring) (.eqRefl _) raw

/-- All three observation precisions may be chosen independently above
the requested error precision. The row error is uniform on `[1/E,T]`. -/
theorem original_row_distance (s k p q r z R B w D a b j E T x : PTm n)
    (hs : Γ ⊢[PRAAx] GaussianEulerExponentCompactBounds.source z R B E)
    (ht : Γ ⊢[PRAAx] domain a b E T)
    (hD : Γ ⊢[PRAAx] le one D) (hT : Γ ⊢[PRAAx] le one T) (hj : Γ ⊢[PRAAx] le j one)
    (he : Γ ⊢[PRAAx] ofGaussian (doubled w D) D ≐ ofGaussian (translated z B j) B)
    (hk : Γ ⊢[PRAAx] le (frozenClock s (T*T) x) k)
    (hp : Γ ⊢[PRAAx] le s p) (hq : Γ ⊢[PRAAx] le s q) (hr : Γ ⊢[PRAAx] le s r) :
    Γ ⊢[PRAAx] distanceBounded (integrand p q z B a b j x)
      (ap3 GaussianEulerQuadraticKernelCompactName.evaluatorF r (pairT a b)
        (GaussianEulerPositiveScalingIntegrand.fixedData w D (numerator k) (denominator k)))
      (rowError R E T) (unit s) := by
  let M := majorant R E T
  let t := gaussianClock r z B a b j x
  let u := phaseClock t z B a b j
  let m := U phaseF (phaseData z B a b j)
  let v := unit s
  let V := unit r
  have hPow := Common.mul_le_mul ht.andE₂.andE₂ ht.andE₂.andE₂
  have cap : Γ ⊢[PRAAx] le (a*a) ((T*T)*(b*b)) := le_congr (.eqRefl _) (by ipra_ring) hPow
  have raw := original_cell_distance s k r r z B w D a b j (T*T) x
    (.andI hs.andE₁ ht.andE₁) hD hj he cap hk
  have hV : Γ ⊢[PRAAx] le v V := GaussianExponentialReference.unit_monotone hr
  have hCap : Γ ⊢[PRAAx] le m (two*(T*M)+two) := phase_radius z R B a b j E T hs ht hT hj
  have den := denominator_positive v r r (unit_positive (Γ := Γ) s)
  have paid := distance_radius_mono _ _ _ _ (two*(T*M)+num 4) v den (unit_positive s) (by
    unfold rateNumerator rateDenominator
    have main := mul_le_mul_right (v*V*V) hCap
    have late := mul_le_mul_right (two*v*V) hV
    exact le_congr (by ipra_ring) (by ipra_ring) (add_le_add₂ main late)) raw
  have lateG : Γ ⊢[PRAAx] le s t := le_trans hr (le_add_right _ _)
  have lateP : Γ ⊢[PRAAx] le s u := le_trans lateG (le_add_right _ _)
  have first := literal_retime s p q u t z R B a b j E T x hs ht hT hj hp hq lateP lateG
  exact distance_congr (.eqRefl _) (.eqRefl _) (by unfold rowError M; ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ (unit_positive s) first paid)

#print axioms original_row_distance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaFrozenKernelUniformRows
