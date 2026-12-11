import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightGammaUniformWindow
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaStripMollifierVertex

/-! The same compact Gamma quadrature is valid on the whole strip. The
ordinary schedule can be fixed before choosing a rational vertex. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaStripGammaWindow

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open GaussianCoefficientNameBounds (unit)
open GaussianEulerSquareKernel (doubled doubled_parameter_equal)
open GaussianGammaEulerHeadLower (translated)
open GaussianGammaEulerHeadShift (shifted)
open GaussianGammaIntegralCutoffs (top)
open GaussianRationalHorner (ofGaussian positive_product)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (distanceBounded)
open GaussianRootAlgebra (equal equal_trans)
open TwistChoiceCount (gammaExponent)
open TwistThetaFineGammaFactor (referencePrecision rowClock factorClock piClock original_fine_gamma_factor)
open TwistThetaGammaFrozenCompact (tailIndex timeDenominator)
open TwistThetaGammaStripChart (radius numerator denominator factorGammaClock factorScaleClock factorSample factorHeight
  factor_at_strip)
open TwistThetaOrdinaryRightGammaFactor (eulerMesh eulerLipschitz)
open TwistThetaRightCommonInterval (fineStart)
open TwistThetaRightCommonQuadrature (compactQuadrature)
open TwistThetaRightGammaUniformWindow (compactCap compact_cap_bound lowerEndpointCap upperEndpointCap
  frozenClockCap scale_clock_cap kernel_clock_cap)
open TwistThetaStripMollifierVertex (phaseNumerator phaseDenominator vertex_guards)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The quadratic Gamma exponent and the original Mellin parameter have
the exact affine relation at any strip point. -/
theorem phase_gamma_match (A D j : PTm n) (B : ZT n) (hD : Γ ⊢[PRAAx] le one D) :
    let w := phaseNumerator A D B
    let d := phaseDenominator D
    let g := numerator A D j B
    let e := denominator D
    Γ ⊢[PRAAx] ofGaussian (doubled g e) e ≐ ofGaussian (translated (shifted w d) d j) d := by
  intro w d g e
  have hd : Γ ⊢[PRAAx] le one d := by ipra_pos with [hD] using [d, phaseDenominator]
  have he : Γ ⊢[PRAAx] le one e := by ipra_pos with [hD] using [e, denominator]
  have read : Γ ⊢[PRAAx] equal (ComplexLogarithmRemainder.add g g)
      (ComplexLogarithmRemainder.scale two (translated (shifted w d) d j)) := by
    ipra_gauss_val_eq using [g, w, d, numerator, TwistThetaGammaStripChart.realNumerator,
      phaseNumerator, phaseDenominator, translated, shifted]
  have combined := equal_trans (doubled_parameter_equal g e) read
  have aligned := GaussianGammaFiniteValueProperness.fraction_equal _ _ e he combined
  have den : Γ ⊢[PRAAx] e ≐ two*d := by unfold e d denominator phaseDenominator; ipra_ring
  have geometry : Γ ⊢[PRAAx] ofGaussian (ComplexLogarithmRemainder.scale two (translated (shifted w d) d j)) e ≐
      ofGaussian (ComplexLogarithmRemainder.scale two (translated (shifted w d) d j)) (two*d) := by
    ipra_congr (ofGaussian (var 0) (var 1) : PTm 2) with [.eqRefl _, den]
  exact aligned.eqTrans
    (geometry.eqTrans (GaussianGammaEncodingRescaling.fraction_rescale _ _ _ hd Common.one_le_two))

def stripCompactIndex (s h A D j : PTm n) (B : ZT n) : PTm n :=
  tailIndex (referencePrecision s) (numerator A D j B) (radius h) (denominator D) (num 4)

def stripPiClock (s h A D j E T x : PTm n) (B : ZT n) : PTm n :=
  piClock s (radius h) E T (numerator A D j B) (radius h) (denominator D) (num 4) x

def stripFactorQuery (s h A D j : PTm n) (B : ZT n) : PTm n :=
  factorClock s (numerator A D j B) (radius h) (denominator D) (num 4)+
    factorGammaClock h A D j B+factorScaleClock h A D j B

def stripFactorObservation (s h A D j : PTm n) (B : ZT n) : PTm n :=
  let g := stripFactorQuery s h A D j B
  factorSample h A D j B g g

theorem strip_endpoint_caps (s h A D j : PTm n) (B : ZT n)
    (hD : Γ ⊢[PRAAx] le one D) (hA : Γ ⊢[PRAAx] le (two*A) (num 3*D))
    (hB : Γ ⊢[PRAAx] le (zabs B) (h*D)) (hj : Γ ⊢[PRAAx] le j one) :
    let R := radius h
    let c := stripCompactIndex s h A D j B
    Γ ⊢[PRAAx] le (timeDenominator c (num 4) R) (lowerEndpointCap s h) ⋏
      le (top c (num 4) R) (upperEndpointCap s h) := by
  intro R c
  let C := compactCap (referencePrecision s) R (num 4)
  have chart := TwistThetaGammaFrozenKernel.strip_source h A D j B hD hA hB hj
  have cap : Γ ⊢[PRAAx] le c C :=
    compact_cap_bound (referencePrecision s) (numerator A D j B) R (denominator D) (num 4) chart
  have height : Γ ⊢[PRAAx] le (GaussianGammaIntegralCutoffs.height c (num 4) R)
      (GaussianGammaIntegralCutoffs.height C (num 4) R) :=
    add_le_add_right (num 10) (add_le_add_right _ (add_le_add_right (num 4) cap))
  exact .andI (mul_le_mul_left _ (GaussianExponentialReference.unit_monotone (mul_le_mul_left (num 4) height)))
    (mul_le_mul_left two height)

theorem strip_frozen_clock_cap (s h A D j E T x : PTm n) (B : ZT n)
    (hD : Γ ⊢[PRAAx] le one D) (hA : Γ ⊢[PRAAx] le (two*A) (num 3*D))
    (hB : Γ ⊢[PRAAx] le (zabs B) (h*D)) (hj : Γ ⊢[PRAAx] le j one) :
    Γ ⊢[PRAAx] le (stripPiClock s h A D j E T x B) (frozenClockCap s h E T x) := by
  let R := radius h
  let Z := numerator A D j B
  let Q := denominator D
  have chart := TwistThetaGammaFrozenKernel.strip_source h A D j B hD hA hB hj
  have domain := chart.andE₁.andE₂.andE₁
  have disk : Γ ⊢[PRAAx] GaussianRationalMetric.bounded (ofGaussian Z Q) R one :=
    GaussianRationalMetric.bounded_of_cleared _ _ _ _ _ domain.andE₁ (le_refl one)
      (GaussianRationalHorner.ofGaussian_represents _ _ domain.andE₁)
      (le_congr (by ipra_ring) (by ipra_ring) domain.andE₂)
  exact add_le_add_right _ (add_le_add₂ (scale_clock_cap zero R (ofGaussian Z Q) disk)
    (kernel_clock_cap (referencePrecision s) Z R Q (num 4) chart))

/-- Native strip Gamma at an arbitrary rational observation of the
common time grid. The factor sample and its norm floor use one pair
of late clocks on the original Gamma chart. -/
theorem strip_compact_factor (s h A D j C W E T k p q M x : PTm n) (B : ZT n)
    (hD : Γ ⊢[PRAAx] le one D) (hA : Γ ⊢[PRAAx] le (two*A) (num 3*D))
    (hB : Γ ⊢[PRAAx] le (zabs B) (h*D)) (hj : Γ ⊢[PRAAx] le j one)
    (hE : Γ ⊢[PRAAx] le (timeDenominator (stripCompactIndex s h A D j B) (num 4) (radius h)) E)
    (hT : Γ ⊢[PRAAx] le (top (stripCompactIndex s h A D j B) (num 4) (radius h)) T)
    (hk : Γ ⊢[PRAAx] le (stripPiClock s h A D j E T x B) k)
    (hp : Γ ⊢[PRAAx] le (rowClock s (radius h) E T) p) (hq : Γ ⊢[PRAAx] le (rowClock s (radius h) E T) q)
    (hM : Γ ⊢[PRAAx] le one M) (hW : Γ ⊢[PRAAx] W ≐ M*eulerMesh s h E T k)
    (hMesh : Γ ⊢[PRAAx] le ((T*eulerLipschitz h E T k)*unit (referencePrecision s)) W) :
    let w := phaseNumerator A D B
    let d := phaseDenominator D
    let G := stripFactorObservation s h A D j B
    Γ ⊢[PRAAx] distanceBounded (compactQuadrature C W E T (E*fineStart C W) j q x p w d)
      G one (unit s) ⋏ lower G one (pw two (gammaExponent (factorHeight h))) := by
  intro w d G
  let R := radius h
  let Z := numerator A D j B
  let Q := denominator D
  let g := stripFactorQuery s h A D j B
  let H := fineStart C W
  let r := TwistThetaOrdinaryRightGammaFactor.eulerClock s h E T
  have hE₀ := le_trans (TwistThetaGammaFrozenCompact.time_denominator_positive _ (num 4) R) hE
  have hFact := Common.one_le_of_pos (Primes.fact_pos (Γ := Γ) C)
  have hMult := positive_product (fact C) M hFact hM
  have hH : Γ ⊢[PRAAx] H ≐ (fact C*M)*eulerMesh s h E T k :=
    (congrMul (.eqRefl (fact C)) hW).eqTrans (by ipra_ring)
  have pay : Γ ⊢[PRAAx] le ((T*eulerLipschitz h E T k)*unit (referencePrecision s)) (E*H) :=
    le_trans hMesh (by ipra_le! with [hFact,hE₀] using [H,fineStart])
  have guards := vertex_guards h A D B hD hA hB
  have compact : Γ ⊢[PRAAx] GaussianEulerExponentCompactBounds.source (shifted w d) R d E :=
    .andI guards.andE₂.andE₁.andE₂.andE₁.andE₁ (.andI hE₀ guards.andE₂.andE₁.andE₂.andE₁.andE₂)
  have native := TwistThetaGammaFrozenKernel.strip_source h A D j B hD hA hB hj
  have gClock : Γ ⊢[PRAAx] le (factorClock s Z R Q (num 4)) g :=
    le_trans (le_add_right _ _) (le_add_right _ _)
  have sample := original_fine_gamma_factor s k p q r g (shifted w d) R d Z R Q (num 4)
    j E T H (fact C*M) x compact native hj (phase_gamma_match A D j B hD) hE hT hk hp hq
    (le_add_right _ _) (le_add_left _ _) gClock hMult hH pay
  have gGamma : Γ ⊢[PRAAx] le (factorGammaClock h A D j B) g :=
    le_trans (le_add_left _ _) (le_add_right _ _)
  have gScale : Γ ⊢[PRAAx] le (factorScaleClock h A D j B) g := le_add_left _ _
  exact .andI sample (factor_at_strip h A D j B g g hD hA hB hj gGamma gScale)

#print axioms phase_gamma_match
#print axioms strip_endpoint_caps
#print axioms strip_frozen_clock_cap
#print axioms strip_compact_factor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaStripGammaWindow
