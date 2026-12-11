import IPRADerivations.Analysis.Euler.PositiveAxis.PowerCharts.GaussianEulerPowerChartExponentOrder
import IPRADerivations.Analysis.Euler.PositiveAxis.PowerCharts.Logarithms.GaussianEulerPowerChartRationalPowers
import IPRADerivations.Analysis.Euler.PositiveAxis.PositiveScaling.GaussianEulerPositiveScalingConstant
import IPRADerivations.Core.CongruenceTactic

/-! At the original positive-scale name, an exponent between zero
and one gives a scale factor bounded above by the positive integer scale. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistSquareScalePower

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (scale oneCode)
open GaussianEulerIntegrandName
  (powerF powerData powerExponentF powerExponentData powerRadius)
open GaussianEulerPositivePowerChart (argument coefficient_exact)
open GaussianEulerPositiveScalingConstant (nameF data exponentData radius name_regular)
open GaussianGammaCanonicalExponent (constantF)
open GaussianNameArithmetic (multiplyData subst_multiplyData)
open GaussianNamedPositiveExponentialOrder (realOrder)
open GaussianNameEquivalence (crossEquivalent cross_data_congr cross_refl cross_symm)
open GaussianPositiveRationalLogarithm (logF fraction)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem chart_data (e f s : PTm n) (hf : Γ ⊢[PRAAx] le one f) :
    Γ ⊢[PRAAx] powerData (argument e f) f s one ≐ data (scale e oneCode) f s one := by
  let L := GaussianPositiveRationalLogarithm.data s one
  have c := coefficient_exact e f hf
  have x : Γ ⊢[PRAAx] powerExponentData (argument e f) f s one ≐
      exponentData (scale e oneCode) f s one := by
    unfold powerExponentData exponentData
    ipra_congr (multiplyData constantF logF (var 0) (var 1) : PTm 2) with [c, .eqRefl L]
      using [subst_multiplyData, GaussianPositiveRationalLogarithm.fraction]
  have r : Γ ⊢[PRAAx] powerRadius (argument e f) f s one ≐ radius (scale e oneCode) f s one := by
    unfold powerRadius radius
    ipra_congr (GaussianNameBounds.U powerExponentF (var 0) : PTm 1)
      with [x] using [GaussianNameBounds.subst_U]
  exact congrPairT r x

/-- This compares the original scale name independently at both
precisions, with no power evaluator replaced. -/
theorem scale_upper (e f s : PTm n) (hf : Γ ⊢[PRAAx] le one f)
    (range : Γ ⊢[PRAAx] le e f) (hs : Γ ⊢[PRAAx] le one s) :
    Γ ⊢[PRAAx] realOrder nameF constantF (data (scale e oneCode) f s one) (fraction s one) := by
  have ht := Prf.andI hs (le_refl (Γ := Γ) one)
  have orderInput : Γ ⊢[PRAAx] GaussianEulerPowerChartExponentOrder.source e f one one one s one :=
    .andI (.andI hf (le_congr (.eqRefl _) (one_mul f).eqSymm range))
      (.andI (.andI (le_refl one) (le_congr (.eqRefl _) (one_mul one).eqSymm (le_refl one)))
        (.andI (le_congr (Common.mul_one_right e).eqSymm (one_mul f).eqSymm range) ht))
  have ordered := GaussianEulerPowerChartExponentOrder.increasing_power e f one one one s one orderInput hs
  have left := chart_data e f s hf
  have positiveRegular := name_regular (scale e oneCode) f s one (.andI hf ht)
  have first : Γ ⊢[PRAAx] crossEquivalent nameF powerF (data (scale e oneCode) f s one)
      (powerData (argument e f) f s one) :=
    cross_data_congr _ _ _ _ _ _ (.eqRefl _) left.eqSymm (cross_refl _ _ positiveRegular)
  have exactOne := GaussianEulerPowerChartRationalPowers.original_power one one s one (le_refl (Γ := Γ) one) ht
  have leftNormalize : Γ ⊢[PRAAx] powerData (argument one one) one (pw s one) (pw one one) ≐
      powerData (argument one one) one s one := by
    ipra_congr (powerData (argument one one) one (var 0) (var 1) : PTm 2)
      with [pw_one s, pw_one (one : PTm n)] using [GaussianEulerIntegrandName.subst_powerData]
  have rightNormalize : Γ ⊢[PRAAx] fraction (pw s one) (pw one one) ≐ fraction s one := by
    ipra_congr (fraction (var 0) (var 1) : PTm 2) with [pw_one s, pw_one (one : PTm n)]
      using [GaussianPositiveRationalLogarithm.subst_fraction]
  have second := cross_data_congr _ _ _ _ _ _ leftNormalize rightNormalize exactOne
  exact GaussianNamedRealOrderTransport.transport _ _ _ _ _ _ _ _ first second ordered

#print axioms scale_upper

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistSquareScalePower
