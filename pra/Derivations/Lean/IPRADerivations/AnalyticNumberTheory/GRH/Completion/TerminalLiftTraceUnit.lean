import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryMovingTraceSum
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftLevelFactors

/-! # The selected quadratic trace is a unit at both principal primes

The progression modulus contains the discriminant. Both primes
are one modulo that modulus, so their product is coprime to the
discriminant. The norm identity uses the coefficient in the moving
trace basis directly. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 47000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftLevel

open_ipra
open LeanProofs.IPRA.Algebra
open LeanProofs.IPRA.Algebra.QuadraticPrimitive (trace inverse)
open LeanProofs.IPRA.Analysis.RationalNormRows (traceUnit traceError trace_unit)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (coprime_mul_left)
open OrdinaryTwistParameter (coefficient coefficient_spec)
open PrimeRemainderAdmissibleRanks (fieldExponent)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrincipalLevelModulus (progressionModulus)
open SpreadRamifiedIndex (firstLevelPrime secondLevelPrime)
open TerminalRateSelected (certified)

variable {Γ : List (Fm PTm 1)}

theorem selected_trace_unit (s : Inputs) (X t w J : PTm 1)
    (res : Γ ⊢[PRAAx] rem s.twist (num 18480) ≐ num 9239)
    (cert : Γ ⊢[PRAAx] certified s X t w J) :
    let M := firstLevelPrime s X t * secondLevelPrime s X t
    let a := -ZT.ofNat (coefficient s.twist)
    let b := ZT.ofNat one
    let π := generator s X t
    Γ ⊢[PRAAx] inverse (trace b π) M (traceUnit a b π s.twist M) (traceError a b π s.twist M) := by
  intro M a b π
  have factors := selected_factors s X t w J res cert
  have disc : Γ ⊢[PRAAx] ZT.eq (TraceForm.disc a b) (-ZT.ofNat s.twist) := by
    ipra_lc [a,b,TraceForm.disc] natEq (coefficient_spec res).andE₁
  have cop : Γ ⊢[PRAAx] gcd M (progressionModulus s.leftModulus s.twist X) ≐ one :=
    coprime_mul_left (Gcd.coprime_of_rem_one cert.andE₁.andE₂.andE₁.andE₂)
      (Gcd.coprime_of_rem_one cert.andE₁.andE₂.andE₂.andE₁.andE₂)
  have hk := Common.one_le_mul (Γ := Γ) two (fieldExponent X+num 6) Common.one_le_two
    (le_trans (Common.one_le_succ (num 5)) (le_add_left _ _))
  have div := dvd_trans_all (dvd_of_multiple (mul_comm s.leftModulus s.twist)) (Common.dvd_pw _ hk)
  exact trace_unit factors.andE₁ factors.andE₂.andE₁ factors.andE₂.andE₂.andE₁
    factors.andE₂.andE₂.andE₂.andE₂ disc (Gcd.coprime_divisors (Gcd.coprime_symm cop) div (dvd_refl M))

#print axioms selected_trace_unit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftLevel
