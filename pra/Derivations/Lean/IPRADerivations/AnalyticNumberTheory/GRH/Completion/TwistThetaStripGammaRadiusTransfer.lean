import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaStripGammaWindow
import IPRADerivations.Analysis.Gamma.Names.PoleFree.Regularity.GaussianGammaRadiusOverlap
import IPRADerivations.Analysis.Names.Arithmetic.NameTactics
import IPRADerivations.Analysis.RationalArithmetic.Distances.MetricTactics

/-! The literal Mellin factor observations on overlapping strip charts
represent the same value. A target uses its local Gamma floor even when
its finite quadrature was scheduled on the taller comparison strip. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaStripGammaRadiusTransfer

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono_den)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianEulerIntegralGammaIdentification (source)
open GaussianExponentialInverse (negative_input)
open GaussianNameEquivalence (crossEquivalent cross_at cross_trans cross_symm)
open GaussianNameRingLaws (negativeF negativeData)
open GaussianRationalDistanceOrder (distance_radius_mono distance_symmetric distance_triangle_same)
open GaussianRationalHorner (ofGaussian qmul positive_product)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (bounded bounded_of_cleared distanceBounded)
open TwistChoiceCount (gammaExponent)
open TwistThetaFineGammaFactor (referencePrecision factorClock literal_factor_sample)
open TwistThetaGammaFloor (gammaSample)
open TwistThetaGammaFrozenKernel (factorF factorData)
open TwistThetaGammaPiLog (logF logData log_input)
open TwistThetaGammaPiScale (exponentF exponentData exponentRadius exponent_input negativeExpF negativeExpData
  scaleF scaleData scaleSample)
open TwistThetaGammaStripChart (radius numerator denominator factorGammaClock factorScaleClock
  factorHeight factor_at_strip)
open TwistThetaStripGammaWindow (stripFactorQuery stripFactorObservation)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem chart_point (z R B A : PTm n) (h : Γ ⊢[PRAAx] source z R B A) :
    Γ ⊢[PRAAx] bounded (ofGaussian z B) R one := by
  have disk := h.andE₁.andE₂.andE₁
  exact bounded_of_cleared _ _ _ _ _ disk.andE₁ (le_refl one)
    (GaussianRationalHorner.ofGaussian_represents _ _ disk.andE₁)
    (le_congr (by ipra_ring) (by ipra_ring) disk.andE₂)

/-- The named Pi factor preserves the rational exponent when its chart
radius changes. -/
theorem pi_scale_radius_overlap (R S w : PTm n)
    (hR : Γ ⊢[PRAAx] bounded w R one) (hS : Γ ⊢[PRAAx] bounded w S one) :
    Γ ⊢[PRAAx] crossEquivalent scaleF scaleF (scaleData R w) (scaleData S w) := by
  let a : PTm n := radiusPoint one two
  let x := exponentData R w
  let y := exponentData S w
  let f := negativeF exponentF
  let u := negativeData x
  let v := negativeData y
  let b := exponentRadius R
  let c := exponentRadius S
  have lx := GaussianBoundedConstantProductName.ordinary_product_identity logF R w logData
    (.andI log_input.andE₁ hR)
  have ly := GaussianBoundedConstantProductName.ordinary_product_identity logF S w logData
    (.andI log_input.andE₁ hS)
  have changeExp : Γ ⊢[PRAAx] crossEquivalent exponentF exponentF x y :=
    cross_trans _ _ _ _ _ _ lx (cross_symm _ _ _ _ ly)
  have nx := negative_input exponentF b x (exponent_input R w hR)
  have ny := negative_input exponentF c y (exponent_input S w hS)
  have power := GaussianExponentialRadiusIndependence.independent_radii_proper f f b c u v nx ny
    (NameTactics.negative_cross changeExp)
  have half := bounded_radius_mono_den (le_refl one) Common.one_le_two (radius_bounded (Γ := Γ) one two Common.one_le_two)
  have sx := GaussianBoundedConstantProductName.ordinary_product_identity negativeExpF one a (negativeExpData R w)
    (.andI (NameTactics.pointCN_of_cross_left power) half)
  have sy := GaussianBoundedConstantProductName.ordinary_product_identity negativeExpF one a (negativeExpData S w)
    (.andI (NameTactics.pointCN_of_cross_right power) half)
  have ac := GaussianNameEquivalence.cross_refl (Γ := Γ) GaussianBoundedConstantProductName.constantF a
    (GaussianBoundedConstantProductName.constant_regular a)
  exact cross_trans _ _ _ _ _ _ sx (cross_trans _ _ _ _ _ _ (NameTactics.multiply_cross ac power)
    (cross_symm _ _ _ _ sy))

theorem factor_radius_overlap (z R S B A : PTm n)
    (hR : Γ ⊢[PRAAx] source z R B A) (hS : Γ ⊢[PRAAx] source z S B A) :
    Γ ⊢[PRAAx] crossEquivalent factorF factorF (factorData z R B A) (factorData z S B A) := by
  have srcR := GaussianGammaRightHalfPlane.original_right_half_plane_source z R B A
    (.andI hR.andE₂ hR.andE₁.andE₂.andE₁) hR.andE₁.andE₁ hR.andE₁.andE₂.andE₂
  have srcS := GaussianGammaRightHalfPlane.original_right_half_plane_source z S B A
    (.andI hS.andE₂ hS.andE₁.andE₂.andE₁) hS.andE₁.andE₁ hS.andE₁.andE₂.andE₂
  have gamma := GaussianGammaRadiusOverlap.original_Gamma_overlap z R S B one A one A srcR srcS
  exact NameTactics.multiply_cross (pi_scale_radius_overlap R S (ofGaussian z B)
    (chart_point z R B A hR) (chart_point z S B A hS)) gamma

/-- Compare literal raw Gamma products at two independently paid clocks
on overlapping charts. -/
theorem factor_sample_radius_overlap (s p q z R S B A : PTm n)
    (hR : Γ ⊢[PRAAx] source z R B A) (hS : Γ ⊢[PRAAx] source z S B A)
    (hp : Γ ⊢[PRAAx] le (factorClock s z R B A) p)
    (hq : Γ ⊢[PRAAx] le (factorClock s z S B A) q) :
    let a := qmul (gammaSample z R B A p) (scaleSample R (ofGaussian z B) p)
    let b := qmul (gammaSample z S B A q) (scaleSample S (ofGaussian z B) q)
    Γ ⊢[PRAAx] distanceBounded a b one (unit s) := by
  intro a b
  let l := referencePrecision s
  let U := unit l
  let P := unit p
  let Q := unit q
  have hU := unit_positive (Γ := Γ) l
  have hD := positive_product (Γ := Γ) P Q (unit_positive p) (unit_positive q)
  have pLate : Γ ⊢[PRAAx] le U P :=
    GaussianExponentialReference.unit_monotone (le_trans (le_add_right _ _) hp)
  have qLate : Γ ⊢[PRAAx] le U Q :=
    GaussianExponentialReference.unit_monotone (le_trans (le_add_right _ _) hq)
  have core := cross_at _ _ _ _ p q (factor_radius_overlap z R S B A hR hS)
  have paid : Γ ⊢[PRAAx] le ((P+Q)*U) (two*(P*Q)) :=
    le_congr (by ipra_ring) (by ipra_ring) (add_le_add₂ (mul_le_mul_left P qLate) (mul_le_mul_left Q pLate))
  have across := distance_radius_mono _ _ _ _ _ _ hD hU paid core
  have left := distance_symmetric _ _ _ _ hU (literal_factor_sample s p z R B A hR hp)
  have right := literal_factor_sample s q z S B A hS hq
  have near := distance_triangle_same _ _ _ _ _ _ hU left (distance_triangle_same _ _ _ _ _ _ hU across right)
  have scale : Γ ⊢[PRAAx] U ≐ unit s*num 8 :=
    (pw_add two s (num 3)).eqTrans (congrMul (.eqRefl _) (pw_numeral 2 3))
  exact distance_radius_mono _ _ _ _ _ _ hU (unit_positive s)
    (le_congr (.eqRefl _) (congrMul (.eqRefl one) scale).eqSymm (by ipra_le!)) near

/-- Transport from the tall-strip sample to the original observation
whose local Gamma floor depends on the height of the target region. -/
theorem strip_factor_at_local_height (s Y h A D j : PTm n) (B : ZT n)
    (hD : Γ ⊢[PRAAx] le one D) (hA : Γ ⊢[PRAAx] le (two*A) (num 3*D))
    (wide : Γ ⊢[PRAAx] le (zabs B) (Y*D)) (localOrd : Γ ⊢[PRAAx] le (zabs B) (h*D))
    (hj : Γ ⊢[PRAAx] le j one) :
    let G := stripFactorObservation s Y A D j B
    let g := stripFactorObservation s h A D j B
    Γ ⊢[PRAAx] distanceBounded G g one (unit s) ⋏ lower g one (pw two (gammaExponent (factorHeight h))) := by
  intro G g
  let p := stripFactorQuery s Y A D j B
  let q := stripFactorQuery s h A D j B
  let Z := numerator A D j B
  let d := denominator D
  have big := TwistThetaGammaFrozenKernel.strip_source Y A D j B hD hA wide hj
  have small := TwistThetaGammaFrozenKernel.strip_source h A D j B hD hA localOrd hj
  have hp : Γ ⊢[PRAAx] le (factorClock s Z (radius Y) d (num 4)) p :=
    le_trans (le_add_right _ _) (le_add_right _ _)
  have hq : Γ ⊢[PRAAx] le (factorClock s Z (radius h) d (num 4)) q :=
    le_trans (le_add_right _ _) (le_add_right _ _)
  have gammaClock : Γ ⊢[PRAAx] le (factorGammaClock h A D j B) q :=
    le_trans (le_add_left _ _) (le_add_right _ _)
  have scaleClock : Γ ⊢[PRAAx] le (factorScaleClock h A D j B) q := le_add_left _ _
  exact .andI (factor_sample_radius_overlap s p q Z (radius Y) (radius h) d (num 4) big small hp hq)
    (factor_at_strip h A D j B q q hD hA localOrd hj gammaClock scaleClock)

#print axioms pi_scale_radius_overlap
#print axioms factor_radius_overlap
#print axioms factor_sample_radius_overlap
#print axioms strip_factor_at_local_height

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaStripGammaRadiusTransfer
