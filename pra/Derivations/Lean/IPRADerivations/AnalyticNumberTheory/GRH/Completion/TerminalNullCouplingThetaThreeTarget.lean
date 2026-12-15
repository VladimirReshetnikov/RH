import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaRescaledCoefficient
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaWeightedPacket
import IPRADerivations.Algebra.FiniteSeries.RationalRootFold
import IPRADerivations.Foundations.NumeralPrimes

/-! # From a scaled entry to the scalar target at three

The same comparison supplies both the integrality at full precision
and the product required by the word decoder. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Foundations.NumeralPrimes (prime_num not_dvd_num)
open Primes (prime)
open TerminalJetExponential (inertDegree)
open ModularArithmetic (primePowerInverse prime_power_inverse base_divides_power)
open HeckeColengthResidueAlgebra (product_congr)
open HeckeColengthResidueSums (scalarVector)
open RationalDeterminantPrimeIntegral (integral)
open RationalArithmetic (multiply)
open GaussianRationalSyntheticBounds (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem three_scaled_target (d S y a : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    let k := d+d
    let p : PTm n := num 3
    let q := pw p k
    let D := inertDegree p
    let j := primePowerInverse p k two
    let u := pred q * j
    let R := weightedRoot q p u
    let X := MonicBasis.basis q D one
    let L := actionScalar q D R S
    let V := scalarVector q D (pred q) (L two)
    (Γ ⊢[PRAAx] scaledEntry p k D R S X d y a) →
    (Γ ⊢[PRAAx] integral p (multiply (natCode q) y) ⋏
      monicMul q D R S (degreeFactor q D R S X V D d) a ≐ target p d D R S y) := by
  intro k p q D j u R X L V h
  have hp : Γ ⊢[PRAAx] prime p := prime_num 3 1 (by decide) (by decide) (by decide)
  have hk : Γ ⊢[PRAAx] le one k := le_trans hd (le_add_right d d)
  have hb : Γ ⊢[PRAAx] neg (dvd p two) :=
    .impI (not_dvd_num 2 3 (by decide) (by decide) (.eqRefl _) .hyp0)
  have packet := (inert_signed_action q p D S j two hp.andE₁ (le_trans hp.andE₁ (le_base_pw hk))
    (base_divides_power p k hp.andE₁ hk) (MonicBasis.inert_degree p hp.andE₁)
    (prime_power_inverse p k two hp hk hb)).andE₁
  have scale := rescaled_of_power p D D d R S (L u) V y hp packet h.andE₁
  have full := RationalPrimeDivisibility.scalar_shift p k d k d y hp (.eqRefl _) h.andE₁
  exact .andI full.andE₁ ((product_congr _ _ _ (.eqRefl _) (h.andE₂.eqTrans scale.andE₂)).eqTrans
    (rescaled_target p D D d R S (L u) V y hp packet scale.andE₁))

#print axioms three_scaled_target

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
