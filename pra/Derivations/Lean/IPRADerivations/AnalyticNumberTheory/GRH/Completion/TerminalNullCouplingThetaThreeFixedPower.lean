import IPRADerivations.Analysis.Exponential.FiniteSeries.RationalQuadraticPower
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaThreeFixedSeries

/-! # Powers of the fixed rational source at three

The same rational polynomial works for every packet precision. The
comparison includes integrality after clearing each coefficient by its
own degree, before any further use of the root equation. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Analysis.RationalQuadraticExponential (series series_power)
open LeanProofs.IPRA.Algebra.FiniteSeries
open Primes (prime)
open LeanProofs.IPRA.Algebra.DividedPowers
open TableRing
open TerminalJetExponential (inertDegree)
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_le prime_num)
open ModularArithmetic (primePowerInverse)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem three_fixed_power (k S d r : PTm n) (hk : Γ ⊢[PRAAx] le one k) (hr : Γ ⊢[PRAAx] le one r) :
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
    let B := jetRescale q D R S (succ d) z (curveSeries p k D R S X d a V)
    Γ ⊢[PRAAx] scaledPrefix p k D R S X (succ d) (Analysis.RationalPolynomialPowers.power Y d r)
      (jetPower q D R S (succ d) B r) := by
  intro p q D R X j a K V z Y B
  have hp : Γ ⊢[PRAAx] prime p := prime_num 3 1 (by decide) (by decide) (by decide)
  have hq := le_trans (num_le (a := 2) (b := 3) (by decide)) (le_base_pw hk)
  have hD := le_trans Common.one_le_two (inert_three_width (Γ := Γ) (n := n))
  have hR := weighted_root_lt q p D (pred q * primePowerInverse p k two) (le_trans Common.one_le_two hq) hD
  exact series_power p k D R S X d (integerTheta 56 septicLinear d) (pairT (num 6) zero) B r
    hp (le_refl _) hq hD hR hr (three_fixed_series k S d hk)

#print axioms three_fixed_power

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
