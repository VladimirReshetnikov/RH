import IPRADerivations.Algebra.DividedPowers.IntegerRescaleEntry
import IPRADerivations.Algebra.DividedPowers.SepticThreeInteger
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaInertThreeCurve

/-! # A precision-independent integer history for the ordinary inert packet at three

Read the computed derivative of the curve at any row i ≤ N.
Multiplication by z^i, with the packet's own lift z of a fourth root
of 28, recovers the same integer derivative at every precision.
The quadratic numerator transforms to 6 at that scale. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Algebra.FiniteSeries
open Coefficients
open LeanProofs.IPRA.Algebra.DividedPowers
open TableRing
open TerminalJetExponential (inertDegree)
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_le)
open ModularArithmetic (primePowerInverse)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem three_fixed_history (k S N i : PTm n) (hk : Γ ⊢[PRAAx] le one k)
    (hi : Γ ⊢[PRAAx] le i N) :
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
    let l := primePowerInverse p k (num 32)
    let a := septicThreeCoefficient q D R S X l k
    let K := septicThreeRadical q D R S l k
    let z := septicThreeFourth q D R S l k
    let h := septicThreeWeight q D R S K k
    let H := curveHistory q D R S a (coeffZero q D) N
    (Γ ⊢[PRAAx] coeffMul q D R S (coeffPower q D R S z i) (inst2 readT i H) ≐
      pairImage q D R S (entry (integerTheta 56 septicLinear N) i)) ∧
      constantTable c z ^ 4 = 28 ∧ constantTable c z ^ 2 * constantTable c h = 6 := by
  intro p q j D R X hq hD hR c l a K z h H
  have sq := (inert_three_curve k S N hk).2.1
  obtain ⟨column,weight⟩ := septic_three_integer c k a rfl hk sq
  exact ⟨integer_rescale_entry c 56 z septicLinear H i hi column,
    (septic_three_scale c k rfl hk).1,weight⟩

#print axioms three_fixed_history

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
