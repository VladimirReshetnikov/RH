import IPRADerivations.Algebra.DividedPowers.SepticThreeMonic
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaWeightedRoot
import IPRADerivations.Algebra.DividedPowers.SepticThreeCurve
import IPRADerivations.Algebra.FiniteSeries.ScalarNilpotence
import IPRADerivations.Foundations.NumeralPrimes
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimePowerInverse

/-! # The inert curve at three in the signed packet

Choose b = 2. The degree is eight, and 2 X⁸ = −3 in the
coefficient ring. The two nilpotent lifts now give a⁴ = 63
without any root or curve assumption. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Primes (prime)
open LeanProofs.IPRA.Algebra.DividedPowers
open TableRing
open TerminalJetExponential (inertDegree)
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_le)
open ModularArithmetic (primePowerInverse)

variable {n : ℕ} {Γ : List (Fm PTm n)}

export LeanProofs.IPRA.AnalyticNumberTheory.ExponentialScales (inert_three_degree inert_three_width)

theorem inert_three_curve (k S N : PTm n) (hk : Γ ⊢[PRAAx] le one k) :
    let p : PTm n := num 3
    let q := pw p k
    let j := primePowerInverse p k two
    let D := inertDegree p
    let R := weightedRoot q p (pred q * j)
    let X := MonicBasis.basis q D one
    let hq := le_trans (num_le (a := 2) (b := 3) (by decide)) (le_base_pw hk)
    let hD := le_trans Common.one_le_two (inert_three_width (Γ := Γ) (n := n))
    let hR := weighted_root_lt q p D (pred q * j) (le_trans Common.one_le_two hq) hD
    let c : TableContext Γ := ⟨q,D,R,S,N,hq,hD,hR⟩
    let a := constantTable c (septicThreeCoefficient q D R S X (primePowerInverse p k (num 32)) k)
    let K := constantTable c (septicThreeRadical q D R S (primePowerInverse p k (num 32)) k)
    K ^ 2 = 7 ∧ a ^ 2 = 3 * K ∧ a ^ 4 = 63 :=
  TableRing.inert_three_curve k S N hk

#print axioms inert_three_curve

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
