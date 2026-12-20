import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaDyadicQuadrature
import IPRADerivations.Analysis.Euler.PositiveAxis.PositiveScaling.GaussianTimeEnvelope
import IPRADerivations.Analysis.Euler.PositiveAxis.PositiveScaling.GaussianEulerInverseRationalPowerOrder
import IPRADerivations.Foundations.PowerTactics

/-! The reciprocal time name on a dyadic shell is bounded by the
squared weight of that shell in the detector quadrature. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaQuadratureTimeOrder

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianEulerPositiveScalingConstant (inverseF source)
open GaussianEulerInverseRationalPowerOrder (upper_at_of_cleared upper_order_of_cleared)
open GaussianGammaCanonicalExponent (constantF)
open GaussianNamedPositiveExponentialOrder (realOrder scalar_coordinate_distance)
open GaussianRationalHorner (positive_product)
open RationalValueBounds (upper upper_of_radius upper_cancel upper_congr upper_triangle_same)
open TwistThetaDyadicQuadrature (shellStart cleared_time_at_node)
open GaussianTimeEnvelope (timeData timeSample lateTimeNumerator lateTimeDenominator late_time_radius_distance)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem cleared_time_squared (W E k U V : PTm n)
    (bound : Γ ⊢[PRAAx] le (pw E k*V) (pw W k*U)) :
    Γ ⊢[PRAAx] le (pw (E*E) (two*k)*pw V (num 4)) (pw (W*W) (two*k)*pw U (num 4)) :=
  le_congr (by ipra_pow_eq) (by ipra_pow_eq) (pw_le_pw (num 4) bound)

/-- At a grid node in shell g, the native factor u^(-2/k) has upper bound
(W / 2^g)^2. The fixed later sample radius is at most nine units above
that exact bound at its initial observation clock. -/
theorem shell_time_upper (p K k g W i : PTm n)
    (hK : Γ ⊢[PRAAx] le one K) (hW : Γ ⊢[PRAAx] le one W) (hk : Γ ⊢[PRAAx] le two k)
    (inShell : Γ ⊢[PRAAx] le (shellStart K k g) (K+i)) :
    let U := K+i
    let V := pw W k*K
    let A := W*W
    let E := pw two g
    let B := E*E
    let M := lateTimeNumerator p k U V
    let H := lateTimeDenominator p k U V
    Γ ⊢[PRAAx] realOrder inverseF constantF (timeData k U V) (radiusPoint A B) ⋏
      upper (fstT (radiusPoint M H)) (fstT (radiusPoint A B)) (num 9) (unit p) := by
  intro U V A E B M H
  have hE : Γ ⊢[PRAAx] le one E := pw_one_le Common.one_le_two g
  have hB : Γ ⊢[PRAAx] le one B := Common.one_le_mul E E hE hE
  have hU : Γ ⊢[PRAAx] le one U := le_trans hK (le_add_right K i)
  have hV : Γ ⊢[PRAAx] le one V := Common.one_le_mul (pw W k) K (pw_one_le hW k) hK
  have hSource : Γ ⊢[PRAAx] source (two*k) U V :=
    .andI (Common.one_le_two_mul k (le_trans Common.one_le_two hk)) (.andI hU hV)
  have cleared := cleared_time_squared W E k U V (cleared_time_at_node K k g W i inShell)
  have order := upper_order_of_cleared A B (num 4) (two*k) U V hB hSource cleared
  have obs : Γ ⊢[PRAAx] upper (fstT (timeSample p k U V)) (fstT (radiusPoint A B)) (num 3) (unit p) :=
    upper_at_of_cleared p A B (num 4) (two*k) U V hB hSource cleared
  have hP := unit_positive (Γ := Γ) p
  have near := scalar_coordinate_distance _ _ _ _ (positive_product (unit p) (unit p) hP hP)
    (late_time_radius_distance p p k U V hk hU hV)
  have offset : Γ ⊢[PRAAx] upper (fstT (radiusPoint M H)) (fstT (timeSample p k U V)) (num 6) (unit p) :=
    upper_cancel _ _ _ _ _ hP
      (upper_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _) (upper_of_radius _ _ _ _ near))
  exact .andI order
    (upper_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _) (upper_triangle_same hP offset obs))

#print axioms shell_time_upper

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaQuadratureTimeOrder
