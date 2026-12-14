import IPRADerivations.Algebra.DividedPowers.OrdinaryPower
import IPRADerivations.Algebra.FiniteSeries.CoprimePower
import IPRADerivations.Algebra.FiniteSeries.UnitTail
import IPRADerivations.Algebra.FiniteSeries.ConstantCoefficient
import IPRADerivations.Algebra.FiniteSeries.UnitAction

/-! # Recover a factor from a prime-to-p power identity

In a jet ring of length N over a prime power, both factors
with constant one admit power recovery. The remaining multiplier
is a power of the known quotient, computed at the same precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (recoveryExponent)

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}
variable (c : TableContext Γ)

theorem jetPow_recover (p k m A : PTm n)
    (modulus : c.q = pw p k)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (hN : Γ ⊢[PRAAx] le one c.N) (hm : Γ ⊢[PRAAx] neg (dvd p m))
    (ha : Γ ⊢[PRAAx] entry A zero ≐ coeffUnit c.q c.F c.R c.S) :
    jetPow c (jetPow c (ofJet c A) m) (recoveryExponent p k c.N m) = ofJet c A := by
  let u := jetUnit c.q c.F c.R c.S c.N
  let T := jetMul c.q c.F c.R c.S c.N A u
  have fixed := jet_mul_unit_right c.q c.F c.R c.S c.N A u c.hq c.hF c.hR
    (jet_unit_square _ _ _ _ _ c.hq c.hF c.hR)
  have init := jet_mul_unit_at_zero c.q c.F c.R c.S c.N A u c.hq c.hF c.hR hN ha
    (jet_unit_at_zero _ _ _ _ _ hN)
  have eq : ofJet c T = ofJet c A := _root_.mul_one (ofJet c A)
  rw [← eq]
  refine of_jet_congr c (A := jetPower c.q c.F c.R c.S c.N
    (jetPower c.q c.F c.R c.S c.N T m) (recoveryExponent p k c.N m)) (B := T) ?_
  change Γ ⊢[PRAAx] jetMul c.q c.F c.R c.S c.N T (jetUnit c.q c.F c.R c.S c.N) ≐ T at fixed
  change Γ ⊢[PRAAx] entry T zero ≐ coeffUnit c.q c.F c.R c.S at init
  have hR := c.hR
  rw [modulus] at fixed init hR ⊢
  exact jet_coprime_root p k c.F c.R c.S c.N T m c.N hp hk c.hF hR hN
    (Foundations.DyadicGain.amplitude_absorb c.N) hm fixed init

theorem jetPow_factor (p k m A B : PTm n) (D : Jet c)
    (modulus : c.q = pw p k)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (hN : Γ ⊢[PRAAx] le one c.N) (hm : Γ ⊢[PRAAx] neg (dvd p m))
    (ha : Γ ⊢[PRAAx] entry A zero ≐ coeffUnit c.q c.F c.R c.S)
    (hb : Γ ⊢[PRAAx] entry B zero ≐ coeffUnit c.q c.F c.R c.S)
    (h : jetPow c (ofJet c A) m = jetPow c (ofJet c B) m * D) :
    ofJet c A = ofJet c B * jetPow c D (recoveryExponent p k c.N m) := by
  have e := jetPow_recover c p k m A modulus hp hk hN hm ha
  rw [h,jetPow_mul,jetPow_recover c p k m B modulus hp hk hN hm hb] at e
  exact e.symm

#print axioms jetPow_recover
#print axioms jetPow_factor

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
