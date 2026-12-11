import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaFrozenKernelChart
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaGammaFrozenKernel
import IPRADerivations.Core.OrderTactics

/-! Use the ordinary right boundary parameter `2+iB/D` in both the
literal right Mellin row and the original strip Gamma chart. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryRightGammaChart

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_sq zabs_scale)
open ComplexLogarithmRemainder (code scale normSq normSq_code eval_re_code eval_im_code)
open GaussianEulerSquareKernel (doubled doubled_parameter_equal)
open GaussianGammaEulerHeadLower (translated)
open GaussianGammaEulerHeadShift (shifted)
open GaussianRationalHorner (ofGaussian)
open GaussianRootAlgebra (equal equal_of_values equal_trans re_add im_add re_scale im_scale re_one im_one)
open TwistThetaGammaStripChart (radius)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def phaseShift (D : PTm n) (B : ZT n) : PTm n := code (ZT.ofNat D) B
def stripA (D : PTm n) : PTm n := num 3*D
def stripD (D : PTm n) : PTm n := two*D
def stripB (B : ZT n) : ZT n := ZT.ofNat two*B
def gammaNumerator (D j : PTm n) (B : ZT n) : PTm n :=
  TwistThetaGammaStripChart.numerator (stripA D) (stripD D) j (stripB B)
def gammaDenominator (D : PTm n) : PTm n := TwistThetaGammaStripChart.denominator (stripD D)

theorem phase_shift_real (D : PTm n) (B : ZT n) :
    Γ ⊢[PRAAx] ZT.eq (ComplexLogarithmRemainder.re (phaseShift D B)) (ZT.ofNat D) := by
  apply ZT.derive
  simp only [phaseShift, eval_re_code]

theorem strip_domain (h D : PTm n) (B : ZT n)
    (hD : Γ ⊢[PRAAx] le one D) (hB : Γ ⊢[PRAAx] le (zabs B) (h*D)) :
    Γ ⊢[PRAAx] le one (stripD D) ⋏ le (two*stripA D) (num 3*stripD D) ⋏
      le (zabs (stripB B)) (h*stripD D) := by
  have d₀ : Γ ⊢[PRAAx] le one (stripD D) := by ipra_pos with [hD] using [stripD]
  have a₀ : Γ ⊢[PRAAx] le (two*stripA D) (num 3*stripD D) := by ipra_le! using [stripA, stripD]
  have vertical : Γ ⊢[PRAAx] zabs (stripB B) ≐ two*zabs B := zabs_scale two B
  have b₀ : Γ ⊢[PRAAx] le (zabs (stripB B)) (h*stripD D) :=
    le_congr vertical.eqSymm (by unfold stripD; ipra_ring) (mul_le_mul_left two hB)
  exact .andI d₀ (.andI a₀ b₀)

theorem gamma_source (h D j : PTm n) (B : ZT n)
    (hD : Γ ⊢[PRAAx] le one D) (hB : Γ ⊢[PRAAx] le (zabs B) (h*D))
    (hj : Γ ⊢[PRAAx] le j one) :
    Γ ⊢[PRAAx] GaussianEulerIntegralGammaIdentification.source (gammaNumerator D j B) (radius h)
      (gammaDenominator D) (num 4) := by
  have domain := strip_domain h D B hD hB
  exact TwistThetaGammaFrozenKernel.strip_source h (stripA D) (stripD D) j (stripB B)
    domain.andE₁ domain.andE₂.andE₁ domain.andE₂.andE₂ hj

theorem phase_source (h D E : PTm n) (B : ZT n)
    (hD : Γ ⊢[PRAAx] le one D) (hE : Γ ⊢[PRAAx] le one E)
    (hB : Γ ⊢[PRAAx] le (zabs B) (h*D)) :
    Γ ⊢[PRAAx] GaussianEulerExponentCompactBounds.source (shifted (phaseShift D B) D) (radius h) D E := by
  let w := shifted (phaseShift D B) D
  let u := code (ZT.ofNat (two*D)) B
  have geom : Γ ⊢[PRAAx] equal w u := by
    apply equal_of_values <;>
      simp only [w,u,shifted,translated,phaseShift,re_add,im_add,re_scale,im_scale,re_one,im_one,eval_re_code,eval_im_code] <;>
      ipra_simps <;> ring
  have norm : Γ ⊢[PRAAx] normSq u ≐ (two*D)*(two*D)+zabs B*zabs B := by
    have abs := zabs_sq (Γ := Γ) B
    unfold u
    apply deriveNat
    rw [normSq_code]
    simp only [ZT.toZ_ofNat, Q.mk_add, Q.mk_mul, map_add, map_mul, pow_two] at abs ⊢
    rw [← abs]
  have bound : Γ ⊢[PRAAx] le (two*D+zabs B) (radius h*D) := by ipra_le! with [hB] using [radius]
  have normCap : Γ ⊢[PRAAx] le ((two*D)*(two*D)+zabs B*zabs B) ((radius h*D)*(radius h*D)) := by
    have split : Γ ⊢[PRAAx] le ((two*D)*(two*D)+zabs B*zabs B) ((two*D+zabs B)*(two*D+zabs B)) :=
      le_of_eq_add (d := two*(two*D)*zabs B) (by ipra_ring)
    exact le_trans split (Common.mul_le_mul bound bound)
  exact .andI hD (.andI hE (le_congr ((GaussianRootAlgebra.normSq_equal geom).eqTrans norm).eqSymm
    (.eqRefl _) normCap))

/-- The quadratic Euler parameter is the actual shifted ordinary phase on the right boundary. -/
theorem phase_gamma_match (D j : PTm n) (B : ZT n) (hD : Γ ⊢[PRAAx] le one D) : Γ ⊢[PRAAx]
    ofGaussian (doubled (gammaNumerator D j B) (gammaDenominator D)) (gammaDenominator D) ≐
      ofGaussian (translated (shifted (phaseShift D B) D) D j) D := by
  let z := translated (shifted (phaseShift D B) D) D j
  let w := gammaNumerator D j B
  let E := gammaDenominator D
  have hE : Γ ⊢[PRAAx] le one E := by ipra_pos with [hD] using [E, gammaDenominator, TwistThetaGammaStripChart.denominator, stripD]
  have read : Γ ⊢[PRAAx] E ≐ num 8*D := by unfold E gammaDenominator TwistThetaGammaStripChart.denominator stripD; ipra_ring
  have geom : Γ ⊢[PRAAx] equal (ComplexLogarithmRemainder.add w w) (scale (num 8) z) := by
    apply equal_of_values <;>
      simp only [z,w,gammaNumerator,TwistThetaGammaStripChart.numerator,TwistThetaGammaStripChart.realNumerator,
        stripA,stripB,stripD,shifted,translated,phaseShift,re_add,im_add,re_scale,im_scale,re_one,im_one,eval_re_code,eval_im_code] <;>
      ipra_simps <;> ring
  have numer := GaussianGammaFiniteValueProperness.fraction_equal _ _ E hE
    (equal_trans (doubled_parameter_equal w E) geom)
  have denom : Γ ⊢[PRAAx] ofGaussian (scale (num 8) z) E ≐ ofGaussian (scale (num 8) z) (num 8*D) := by
    ipra_congr (ofGaussian (var 0) (var 1) : PTm 2) with [.eqRefl _, read]
  exact numer.eqTrans (denom.eqTrans (GaussianGammaEncodingRescaling.fraction_rescale z D (num 8) hD (by ipra_pos)))

#print axioms gamma_source
#print axioms phase_source
#print axioms phase_gamma_match

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryRightGammaChart
