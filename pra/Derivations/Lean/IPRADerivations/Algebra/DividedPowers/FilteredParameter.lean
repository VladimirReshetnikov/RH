import IPRADerivations.Algebra.DividedPowers.DescendedActionInput
import IPRADerivations.Algebra.DividedPowers.CurveDilationIndex
import IPRADerivations.Algebra.FiniteSeries.ScalarActionParameter
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimePowerInverse

/-! # Integral parameter associated to a filtered curve action

For any monic table and any X satisfying the ramification equation,
compute the divided parameter and the entire correction term.
The correction is divisible by p in the full coefficient algebra. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (primePowerInverse prime_power_inverse)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def filteredParameterEquation (p d D I R S a X : PTm n) :=
  let q := pw p (d+d)
  let N := succ d
  let T := curveParameter p (d+d) D I R S d a
  let A := shiftRescale q D R S N X T
  let Y := dividedParameter q p D d A
  let Z := jetAdd q D N (indeterminateJet q D R S N) (jetPower q D R S N Y (succ I))
  A ≐ jetDilation q D N p Y ⋏ jetVanish q D N Y one ⋏
    Y ≐ jetAdd q D N Z (jetScale q D N p (fullKernelJet q p D N Y Z))
omit [Coefficients] in
ipra_subst filteredParameterEquation [pw,subst_curveParameter,subst_shiftRescale,subst_dividedParameter,
  subst_jetAdd,subst_indeterminateJet,subst_jetPower,subst_jetDilation,subst_jetVanish,
  subst_jetScale,subst_fullKernelJet]

variable [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]

theorem filtered_parameter_equation [PackedMonicCoefficients] (p d D I R S a X b E H : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d)
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p (d+d)) D))
    (width : Γ ⊢[PRAAx] le two I) (hb : Γ ⊢[PRAAx] neg (rem b p ≐ zero))
    (root : let q := pw p (d+d)
      let u := pred q * primePowerInverse p (d+d) b
      Γ ⊢[PRAAx] coeffPower q D R S X I ≐ coeffScale q D p (coeffScalar q D R S u))
    (act : Γ ⊢[PRAAx] filteredCurveInput p d D I R S a b E H) :
    Γ ⊢[PRAAx] filteredParameterEquation p d D I R S a X := by
  let T := curveParameter p (d+d) D I R S d a
  have hk := le_trans hd (le_add_right d d)
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  have init := curve_parameter_initial p (d+d) D I R S d a hp hq hD hR hd
  have div := curve_parameter_divisible p (d+d) D I R S d a hp hq hD hR
  exact scalar_action_parameter p d D I R S X b _ T H hp hd hD hR width
    (prime_power_inverse _ _ _ hp hk hb) root init.andE₁ init.andE₂ div
    (congruence_part_support _ _ _ _ _ _) act.andE₂.andE₁ act.andE₁

theorem filtered_parameter_index (p d D I R S a X b E H : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d)
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p (d+d)) D))
    (act : Γ ⊢[PRAAx] filteredCurveInput p d D I R S a b E H)
    (eq : Γ ⊢[PRAAx] filteredParameterEquation p d D I R S a X) :
    let q := pw p (d+d)
    Γ ⊢[PRAAx] indexDivisible p D (succ d)
      (jetRescale q D R S (succ d) X (translatedCoordinate p (d+d) D R S d a)) := by
  have change := act.andE₂.andE₂
  exact curve_dilation_index_at p (d+d) d D I R S X _ a E hp hd (le_add_right d d)
    hD hR eq.andE₁ change.andE₁ change.andE₂

#print axioms filtered_parameter_index
#print axioms subst_filteredParameterEquation
#print axioms filtered_parameter_equation

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
