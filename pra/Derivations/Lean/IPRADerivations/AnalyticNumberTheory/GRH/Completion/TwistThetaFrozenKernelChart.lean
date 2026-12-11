import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaGammaStripChart
import IPRADerivations.Analysis.Euler.QuadraticSubstitution.Kernels.GaussianEulerSquareKernel
import IPRADerivations.Analysis.Gamma.Names.Input.GaussianGammaEncodingRescaling

/-! The Gamma chart for the Mellin exponent with parity, at the same
rational strip point used by the original time power. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaFrozenKernelChart

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (code scale)
open GaussianEulerSquareKernel (doubled doubled_parameter_equal)
open GaussianGammaEulerHeadLower (translated)
open GaussianRationalHorner (ofGaussian)
open GaussianRootAlgebra (equal equal_of_values equal_trans re_add im_add re_scale im_scale re_one im_one)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Doubling the kernel exponent reads the same rational parameter
when its denominator is twice the Mellin parameter denominator. -/
theorem doubled_half_chart (w B : PTm n) (hB : Γ ⊢[PRAAx] le one B) : Γ ⊢[PRAAx]
    ofGaussian (doubled w (two*B)) (two*B) ≐ ofGaussian w B := by
  have scaled : Γ ⊢[PRAAx] equal (ComplexLogarithmRemainder.add w w) (scale two w) := by
    apply equal_of_values <;> simp only [re_add, im_add, re_scale, im_scale] <;> ipra_simps <;> ring
  have align := GaussianGammaFiniteValueProperness.fraction_equal _ _ (two*B)
    (Common.one_le_mul _ _ Common.one_le_two hB) (equal_trans (doubled_parameter_equal w (two*B)) scaled)
  exact align.eqTrans (GaussianGammaEncodingRescaling.fraction_rescale w B two hB Common.one_le_two)

def mellinNumerator (A D : PTm n) (B : ZT n) : PTm n :=
  code (ZT.ofNat (D+two*A)) (ZT.ofNat two*B)

def mellinDenominator (D : PTm n) : PTm n := two*D

/-- The exact strip point requires only a parity translation and doubling its denominator. -/
theorem strip_half_chart (A D e : PTm n) (B : ZT n) (hD : Γ ⊢[PRAAx] le one D) : Γ ⊢[PRAAx]
    ofGaussian (doubled (TwistThetaGammaStripChart.numerator A D e B) (TwistThetaGammaStripChart.denominator D))
      (TwistThetaGammaStripChart.denominator D) ≐
      ofGaussian (translated (mellinNumerator A D B) (mellinDenominator D) e) (mellinDenominator D) := by
  let W := TwistThetaGammaStripChart.numerator A D e B
  let E := mellinDenominator D
  let D₂ := TwistThetaGammaStripChart.denominator D
  let Z := mellinNumerator A D B
  have hE : Γ ⊢[PRAAx] le one E := Common.one_le_mul _ _ Common.one_le_two hD
  have hd : Γ ⊢[PRAAx] D₂ ≐ two*E := by unfold D₂ E TwistThetaGammaStripChart.denominator mellinDenominator; ipra_ring
  have numerator : Γ ⊢[PRAAx] equal W (translated Z E e) := by
    unfold W E Z TwistThetaGammaStripChart.numerator TwistThetaGammaStripChart.realNumerator
      mellinNumerator mellinDenominator translated
    apply equal_of_values <;>
      simp only [re_add, im_add, re_scale, im_scale, re_one, im_one,
        ComplexLogarithmRemainder.eval_re_code, ComplexLogarithmRemainder.eval_im_code] <;>
      ipra_simps <;> ring
  have data : Γ ⊢[PRAAx] ofGaussian (doubled W D₂) D₂ ≐ ofGaussian (doubled W (two*E)) (two*E) := by
    ipra_congr (ofGaussian (doubled (var 0) (var 1)) (var 1) : PTm 2) with [.eqRefl W, hd]
  exact data.eqTrans ((doubled_half_chart W E hE).eqTrans (GaussianGammaFiniteValueProperness.fraction_equal _ _ E hE numerator))

#print axioms doubled_half_chart
#print axioms strip_half_chart

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaFrozenKernelChart
