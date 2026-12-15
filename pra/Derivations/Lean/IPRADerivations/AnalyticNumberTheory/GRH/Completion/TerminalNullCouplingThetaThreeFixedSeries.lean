import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaClearedCurve
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFactorInputs
import IPRADerivations.Algebra.DividedPowers.SepticThreeCorrectionCode
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaInertThreeCurve
import IPRADerivations.Algebra.DividedPowers.IntegerRescaleRows
import IPRADerivations.Algebra.DividedPowers.RationalCurveSeries

/-! # One rational source for the whole rescaled inert curve at three

The input table depends only on the truncation. Its nth coefficient is
the coefficient of T(Z) exp(2Z²) for the fixed integer derivative system
with forcing 56 and linear coefficient −42. The stored curve uses the
packet variable X as well as the change of variable by z. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Analysis.RationalQuadraticExponential (series)
open LeanProofs.IPRA.Algebra.FiniteSeries
open Primes (prime)
open Fermat (subst_prime)
open Coefficients
open LeanProofs.IPRA.Algebra.DividedPowers
open TableRing
open Cleared (curve_rational_rescale)
open TerminalJetExponential (inertDegree subst_inertDegree)
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_le prime_num)
open ModularArithmetic (primePowerInverse subst_primePowerInverse)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem three_fixed_series (k S d : PTm n) (hk : Γ ⊢[PRAAx] le one k) :
    let p : PTm n := num 3
    let q := pw p k
    let D := inertDegree p
    let R := weightedRoot q p (pred q * primePowerInverse p k two)
    let X := MonicBasis.basis q D one
    let j := primePowerInverse p k (num 32)
    let a := septicThreeCoefficient q D R S X j k
    let K := septicThreeRadical q D R S j k
    let V := septicThreeWeight q D R S K k
    let z := septicThreeFourth q D R S j k
    let Y := series p d (integerTheta 56 septicLinear d) (pairT (num 6) zero)
    Γ ⊢[PRAAx] jetRescale q D R S (succ d) z (curveSeries p k D R S X d a V) ≐
      scaledRationalSeries p k D R S X d Y := by
  intro p q D R X j a K V z Y
  have hp : Γ ⊢[PRAAx] prime p := prime_num 3 1 (by decide) (by decide) (by decide)
  let hq := le_trans (num_le (a := 2) (b := 3) (by decide)) (le_base_pw hk)
  let hD := le_trans Common.one_le_two (inert_three_width (Γ := Γ) (n := n))
  let hR := weighted_root_lt q p D (pred q * primePowerInverse p k two) (le_trans Common.one_le_two hq) hD
  let c : TableContext Γ := ⟨q,D,R,S,d,hq,hD,hR⟩
  refine curve_rational_rescale p k D R S X d a V z (integerTheta 56 septicLinear d)
    (pairT (num 6) zero) hp hq hD hR ?_ ?_
  · have sq := (inert_three_curve k S d hk).2.1
    exact integer_rescale_rows 56 p k D R S d z septicLinear (curveHistory q D R S a (coeffZero q D) d)
      hp hq hD hR (septic_three_integer c k a rfl hk sq).1
  · exact (septic_three_correction_code c k rfl hk).eqTrans
      (signed_pair_image _ _ _ _ _ _ hp).eqSymm

#print axioms three_fixed_series

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
