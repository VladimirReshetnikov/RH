import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightPhase
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightMollifierCut
import IPRADerivations.Analysis.Euler.Integration.Parts.Recurrences.GaussianEulerIntegrationByPartsParameterShift
import IPRADerivations.Analysis.Euler.Integration.Decay.GaussianEulerDecayFactorBounds
import IPRADerivations.Core.OrderTactics

/-! Compare the right-edge time weight of the native grid with the
original positive-time complex power at real argument two. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRightPower

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (re)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianEulerDecayFactorBounds (fraction_is_radius_point)
open GaussianEulerIntegrandName (powerF powerData power_regular source)
open GaussianEulerIntegrationByPartsParameterShift
  (powerProductF powerProductData original_power_parameter_shift)
open GaussianExponentialReference (recode_fixed)
open GaussianGammaCanonicalExponent (constantF constant_at)
open GaussianGammaEulerHeadShift (shifted)
open GaussianNameArithmetic (multiply_at multiplyModulus recode_congr)
open GaussianNameEquivalence (cross_at point_at_later)
open GaussianPositiveRationalLogarithm (fraction)
open GaussianRationalDistanceOrder
  (distance_congr distance_radius_mono distance_triangle_same distance_two_errors_same)
open GaussianRationalHorner (qmul qmul_canonical positive_product)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalRoundedPower (distance_mul_left)
open GaussianRationalSyntheticDivision (qmul_congr)
open GeneratedExponentTables (count)
open RetainedCharacterDyadicRadius (phaseClock)
open TwistThetaCoefficientPhaseTransfer (nativeData rowError)
open TwistThetaRetainedPrimitiveData (thetaParity)
open TwistThetaCharacterAmplitudes (rawMobiusCharacterBody)
open TwistThetaRightMollifierCut (mollifierGrid native_mobius_cut_error)
open TwistThetaRightOriginGrid (originGrid)
open TwistThetaRightPhase (rawPhase phase phase_bounds gridPhase gridData grid_phase_units)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def clock (p z B a b : PTm n) : PTm n :=
  GaussianFastValueCut.exponent (multiplyModulus constantF powerF (fraction a b) (powerData z B a b)) p

private theorem shifted_product_at (p z B a b : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] ap2 powerProductF p (powerProductData z B a b) ≐
      qmul (radiusPoint a b) (rawPhase (clock p z B a b) z B a b) := by
  let k := clock p z B a b
  have readback := multiply_at (Γ := Γ) constantF powerF (fraction a b) (powerData z B a b) p
  have read := qmul_congr ((constant_at k (fraction a b)).eqTrans (fraction_is_radius_point a b hb))
    (.eqRefl (rawPhase k z B a b))
  have fixed := recode_fixed _ (qmul_canonical (Γ := Γ) (radiusPoint a b) (rawPhase k z B a b))
  exact readback.eqTrans ((recode_congr read).eqTrans fixed)

/-- At real part two the native right-edge weight is the time times a
normalized phase. The comparison uses the actual named positive-time
power with its original exponent and observation clock. -/
theorem right_weight_comparison (p z B a b : PTm n)
    (hs : Γ ⊢[PRAAx] source z B a b) (hz : Γ ⊢[PRAAx] ZT.eq (re z) (ZT.ofNat B)) :
    Γ ⊢[PRAAx] distanceBounded (rawPhase p (shifted z B) B a b)
      (qmul (radiusPoint a b) (phase p z B a b)) (two*b+num 10*a) (b*unit p) := by
  let k := clock p z B a b
  let U := unit p
  have hb := hs.andE₂.andE₂
  have hu : Γ ⊢[PRAAx] le one U := unit_positive p
  have hD := positive_product _ _ hb hu
  have law := original_power_parameter_shift z B a b hs
  have near := distance_two_errors_same hu (cross_at _ _ _ _ p p law)
  have raw := distance_congr (.eqRefl _) (shifted_product_at p z B a b hb) (.eqRefl _) (.eqRefl _) near
  have nearScaled := distance_radius_mono _ _ _ _ (two*b) (b*U) hu hD
    (by ipra_le!) raw
  have hk : Γ ⊢[PRAAx] le p k := le_add_right _ _
  have late := point_at_later powerF (powerData z B a b) p k (power_regular z B a b hs) hk
  have phaseNear := distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring : Γ ⊢[PRAAx] two+num 8 ≐ num 10)
    (.eqRefl _) (distance_triangle_same _ _ _ _ _ _ hu late (phase_bounds p z B a b hs hz).andE₂)
  have weighted := distance_mul_left hb hu (radius_bounded a b hb) phaseNear
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ hD nearScaled weighted)

/-- The cut at `1/T` reads the concrete normalized samples of the
right-edge phase instead of an abstract unit-amplitude program. -/
theorem native_named_mobius_cut_error (w B r Q o c s H L N d T p z : PTm n)
    (hw : Γ ⊢[PRAAx] ZT.eq (re w) (ZT.ofNat B)) (hB : Γ ⊢[PRAAx] le one B)
    (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (ho : Γ ⊢[PRAAx] lt o (count Q))
    (late : Γ ⊢[PRAAx] le (phaseClock (succ s)) c) (hN : Γ ⊢[PRAAx] le one N)
    (hT : Γ ⊢[PRAAx] le one T) (hH : Γ ⊢[PRAAx] le one H)
    (paid : Γ ⊢[PRAAx] le (two*(T*H)*rowError) (unit s)) :
    let f := rawMobiusCharacterBody
    let j := thetaParity Q o
    let x := nativeData Q o c s
    let y := gridData r w B (T*H)
    Γ ⊢[PRAAx] distanceBounded (originGrid f gridPhase (H+L) N d (T*H) j p x z y)
      (mollifierGrid f gridPhase H L N d (T*H) j p x z y) (num 4) T := by
  have hV := positive_product _ _ hT hH
  exact native_mobius_cut_error gridPhase Q o c s H L N d T p z (gridData r w B (T*H))
    hQ ho late hN hT hH paid (grid_phase_units r w B (T*H) H hB hV hw)

#print axioms right_weight_comparison
#print axioms native_named_mobius_cut_error

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRightPower
