import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaGammaFloor
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaGammaPiLog
import IPRADerivations.Analysis.Exponential.Names.Identities.GaussianExponentialInverseSamples
import IPRADerivations.Analysis.Names.FiniteOperations.Products.Bounds.GaussianBoundedConstantProductName
import IPRADerivations.Core.BinderTactics

/-! The actual Mellin factor `Γ(w)·π^(-w)/2` has a native computable lower bound. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaGammaPiScale

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianBoundedInverseApartness (productError raw_product_at lower_near_one factor_lower ones_equivalent)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator radius_represents radius_numerator_norm radius_bounded)
open GaussianExponentialInverse (exponential_inverse negative_input)
open GaussianExponentialInverseSamples (disk disk_positive sample_disk)
open GaussianNameEquivalence (cross_trans)
open GaussianNameRingLaws (negativeF negativeData)
open GaussianRationalHorner (ofGaussian ofGaussian_represents qmul)
open GaussianRationalLowerBounds (lower lower_congr lower_from_representation product_lower)
open GaussianRationalMetric (bounded bounded_of_cleared)
open GaussianRationalReciprocal (bound_congr bounded_product)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRootSchedule (binaryLength binary_length_correct)
open TwistThetaGammaPiLog (logF logCap logData log_input)
open TwistThetaGammaFloor (floorHeight gammaClock gammaSample scaled_gamma_floor)
open TwistChoiceCount (gammaExponent)

variable {n : ℕ} {Γ : List (Fm PTm n)}

abbrev exponentF : PR 2 := GaussianBoundedConstantProductName.nameF logF
def exponentData (R w : PTm n) : PTm n := GaussianBoundedConstantProductName.data R w logData
def exponentRadius (R : PTm n) : PTm n := R*logCap

ipra_subst exponentData
ipra_subst exponentRadius

theorem exponent_input (R w : PTm n) (hw : Γ ⊢[PRAAx] bounded w R one) :
    Γ ⊢[PRAAx] GaussianRadiusExponentialName.input exponentF (exponentRadius R) (exponentData R w) := by
  refine .andI (GaussianBoundedConstantProductName.name_regular logF R w logData (.andI log_input.andE₁ hw)) ?_
  ipra_enter with [hw] using [Syn.shift]
  let X := Syn.shift R
  let z := Syn.shift w
  let t := GaussianBoundedConstantProductName.clock (var 0) X
  have logBound := GaussianRadiusExponentialName.bounded_samples_at (Γ := Γ.map Fm.shift) logF logCap logData t log_input.andE₂
  have product := bounded_product z (ap2 logF t logData) X one logCap one (le_refl one) (le_refl one) hw logBound
  exact bound_congr (GaussianBoundedConstantProductName.sample_at logF (var 0) X z logData).eqSymm
    (.eqRefl _) (one_mul one) product

abbrev positiveExpF : PR 2 := GaussianRadiusExponentialName.nameF exponentF
abbrev negativeExpF : PR 2 := GaussianRadiusExponentialName.nameF (negativeF exponentF)
def positiveExpData (R w : PTm n) : PTm n := GaussianRadiusExponentialName.data (exponentRadius R) (exponentData R w)
def negativeExpData (R w : PTm n) : PTm n := GaussianRadiusExponentialName.data (exponentRadius R) (negativeData (exponentData R w))
def inverseError (R w : PTm n) : PTm n := productError positiveExpF negativeExpF (positiveExpData R w) (negativeExpData R w)

def scaleClock (R w : PTm n) : PTm n := binaryLength (two*inverseError R w)
def scaleDenominator (R : PTm n) : PTm n := num 4*disk (exponentRadius R)
abbrev scaleF : PR 2 := GaussianBoundedConstantProductName.nameF negativeExpF
def scaleData (R w : PTm n) : PTm n := GaussianBoundedConstantProductName.data one (radiusPoint one two) (negativeExpData R w)
def scaleSample (R w p : PTm n) : PTm n := ap2 scaleF p (scaleData R w)

private theorem negative_exp_floor (R w p : PTm n) (hw : Γ ⊢[PRAAx] bounded w R one)
    (hp : Γ ⊢[PRAAx] le (scaleClock R w) p) :
    Γ ⊢[PRAAx] lower (ap2 negativeExpF p (negativeExpData R w)) one (two*disk (exponentRadius R)) := by
  let r := exponentRadius R
  let x := exponentData R w
  let a := ap2 positiveExpF p (positiveExpData R w)
  let b := ap2 negativeExpF p (negativeExpData R w)
  have source := exponent_input R w hw
  have hn := negative_input exponentF r x source
  have hf := GaussianRadiusExponentialName.name_regular exponentF r x source
  have hg := GaussianRadiusExponentialName.name_regular (negativeF exponentF) r (negativeData x) hn
  have exactInverse := exponential_inverse exponentF r x source
  have inverse := cross_trans _ _ _ _ _ _ exactInverse (ones_equivalent x (positiveExpData R w))
  have raw := raw_product_at positiveExpF negativeExpF (positiveExpData R w) (negativeExpData R w) p hf hg inverse
  have paid : Γ ⊢[PRAAx] le (two*inverseError R w) (unit p) :=
    le_trans (binary_length_correct (two*inverseError R w)).andE₁ (pw_le_pw_exp Common.one_le_two hp)
  have near := GaussianRationalDistanceOrder.distance_radius_mono _ _ _ _ _ _ (unit_positive p) Common.one_le_two
    (le_congr (mul_comm _ _) (one_mul _).eqSymm paid) raw
  have product := lower_congr (qmul_commutative a b) (.eqRefl _) (.eqRefl _) (lower_near_one _ near)
  exact factor_lower b a one two (disk r) Common.one_le_two (disk_positive r) product (sample_disk _ _ _ _ source)

/-- Lower bound at the original nested-clock sample of `π^(-w)/2`. -/
theorem scale_sample_floor (R w p : PTm n) (hw : Γ ⊢[PRAAx] bounded w R one)
    (hp : Γ ⊢[PRAAx] le (scaleClock R w) p) : Γ ⊢[PRAAx] lower (scaleSample R w p) one (scaleDenominator R) := by
  let r := exponentRadius R
  let t := GaussianBoundedConstantProductName.clock p one
  let a : PTm n := radiusPoint one two
  let b := ap2 negativeExpF t (negativeExpData R w)
  have first : Γ ⊢[PRAAx] lower a one two := by
    apply lower_from_representation a (radiusNumerator one) two one two Common.one_le_two Common.one_le_two
      (radius_represents one two Common.one_le_two)
    exact le_congr (by ipra_ring) (congrMul (.eqRefl _) (radius_numerator_norm one).eqSymm) (le_refl _)
  have hTime : Γ ⊢[PRAAx] le p t := le_add_right _ _
  have second := negative_exp_floor R w t hw (le_trans hp hTime)
  have hRadius : Γ ⊢[PRAAx] le one (two*disk r) := Common.one_le_mul _ _ Common.one_le_two (disk_positive r)
  have product := product_lower a b one two one (two*disk r) Common.one_le_two hRadius first second
  exact lower_congr (GaussianBoundedConstantProductName.sample_at negativeExpF p one a (negativeExpData R w)).eqSymm
    (one_mul one) (by unfold scaleDenominator r; ipra_ring) product

/-- Combine separate native clocks for Gamma and pi power at the same rational argument. -/
theorem mellin_factor_floor (z R B a d p q H : PTm n)
    (domain : Γ ⊢[PRAAx] GaussianGammaReciprocalInverse.source z R B a d)
    (hp : Γ ⊢[PRAAx] le (gammaClock z R B d) p)
    (hq : Γ ⊢[PRAAx] le (scaleClock R (ofGaussian z B)) q) :
    Γ ⊢[PRAAx] lower (qmul (gammaSample z R B d p) (scaleSample R (ofGaussian z B) q)) one
      (pw two (gammaExponent (floorHeight H R (scaleDenominator R)))) := by
  have hB := domain.andE₁.andE₂.andE₁
  have hz := bounded_of_cleared _ _ _ _ _ hB (le_refl one) (ofGaussian_represents z B hB)
    (le_congr (by ipra_ring) (by ipra_ring) domain.andE₁.andE₂.andE₂)
  have hScale : Γ ⊢[PRAAx] le one (scaleDenominator R) := by
    unfold scaleDenominator
    ipra_pos with [disk_positive (exponentRadius R)]
  exact scaled_gamma_floor z R B a d p _ H (scaleDenominator R) domain hp hScale
    (scale_sample_floor R (ofGaussian z B) q hz hq)

#print axioms scale_sample_floor
#print axioms mellin_factor_floor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaGammaPiScale
