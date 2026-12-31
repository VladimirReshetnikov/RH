import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryMovingLevelSplit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryMovingSlotFactors
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftTraceUnit

/-! # Both projector families from the terminal prime certificate

Use the same quadratic generator and inverse trace at the two primes.
Only the cyclic step and the prime in the individual selectors vary. -/

set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 70000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftLevel

open_ipra
open LeanProofs.IPRA.Analysis
open FinalLevelPlaceCount (fullCount)
open ModularArithmetic.ColumnFrames (projectors)
open ModularArithmetic.Jacobi (normSlots normTests norm_test_at)
open OrdinaryMovingTrace (atLevel slotInput slotRow moving_projectors moving_slot_tests movingFactor splitAtLevel)
open OrdinaryTwistParameter (coefficient)
open PrimeRemainderAdmissibleConductor (conductor)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open Primes (prime)
open PrincipalLevelModulus (progressionModulus)
open RationalDoubleCoset (slotReads)
open RationalMatrixAlgebra (integralRect)
open RationalNormRows (traceUnit)
open SpreadRamifiedIndex (firstLevelPrime secondLevelPrime)
open TerminalRateSelected (certified)

variable {Γ : List (Fm PTm 1)}

def slotStep (p X : PTm 1) := quo (pred p) (conductor (num 18480) X)

def selectedInput (s : Inputs) (X t p : PTm 1) :=
  let π := generator s X t
  let k := firstLevelPrime s X t * secondLevelPrime s X t
  let u := traceUnit (-ZT.ofNat (coefficient s.twist)) (ZT.ofNat one) π s.twist k
  slotInput p (slotStep p X) s.twist X π u

def selectedRow (s : Inputs) (X t p K j : PTm 1) :=
  slotRow p (slotStep p X) s.twist X (generator s X t) K j

def atPrincipal (s : Inputs) (X t p : PTm 1) :=
  prime p ⋏ rem p (progressionModulus s.leftModulus s.twist X) ≐ one ⋏
    dvd p (firstLevelPrime s X t * secondLevelPrime s X t)

theorem principal_step (s : Inputs) (X t : PTm 1) (orig : s.leftModulus = num 18480)
    {p : PTm 1} (place : Γ ⊢[PRAAx] atPrincipal s X t p) :
    Γ ⊢[PRAAx] le one (slotStep p X) ⋏ pred p ≐ slotStep p X * conductor (num 18480) X := by
  have prog := place.andE₂.andE₁
  rw [orig] at prog
  exact OrdinaryMovingTrace.level_split place.andE₁ prog

variable (s : Inputs) (X t w J : PTm 1) (orig : s.leftModulus = num 18480)
  (res : Γ ⊢[PRAAx] rem s.twist (num 18480) ≐ num 9239)
  (cert : Γ ⊢[PRAAx] certified s X t w J)

include res cert

theorem at_principal_pair :
    Γ ⊢[PRAAx] atPrincipal s X t (firstLevelPrime s X t) ⋏ atPrincipal s X t (secondLevelPrime s X t) := by
  have facts := selected_factors s X t w J res cert
  exact .andI (ipra_and [facts.andE₁,cert.andE₁.andE₂.andE₁.andE₂,dvd_of_multiple (.eqRefl _)])
    (ipra_and [facts.andE₂.andE₁,cert.andE₁.andE₂.andE₂.andE₁.andE₂,dvd_of_multiple (mul_comm _ _)])

include orig

theorem selected_projectors {p : PTm 1} (place : Γ ⊢[PRAAx] atPrincipal s X t p) :
    let U := atLevel s.twist X
    let f := fullCount (num 18480) X
    Γ ⊢[PRAAx] projectors normSlots p U.E U.a U.C (two*f) f (selectedInput s X t p) := by
  have facts := selected_factors s X t w J res cert
  have level := principal_step s X t orig place
  exact moving_projectors X res facts.andE₂.andE₂.andE₂.andE₂ place.andE₁ level.andE₁ level.andE₂
    place.andE₂.andE₂ (selected_trace_unit s X t w J res cert)

theorem selected_slot_tests {p : PTm 1} (place : Γ ⊢[PRAAx] atPrincipal s X t p) :
    let U := atLevel s.twist X
    let f := fullCount (num 18480) X
    Γ ⊢[PRAAx] normTests p U.E U.C (two*f) f (selectedInput s X t p)
      (conductor (num 18480) X) (splitAtLevel p (slotStep p X) X) two
      (movingFactor s.twist X (generator s X t)).bar := by
  have facts := selected_factors s X t w J res cert
  have level := principal_step s X t orig place
  exact moving_slot_tests X res facts.andE₂.andE₂.andE₂.andE₂ place.andE₁ level.andE₁ level.andE₂
    place.andE₂.andE₂ (selected_trace_unit s X t w J res cert)

theorem selected_slot_rows {p K j : PTm 1} (place : Γ ⊢[PRAAx] atPrincipal s X t p)
    (ik : Γ ⊢[PRAAx] integralRect p K one two)
    (hj : Γ ⊢[PRAAx] lt j (fullCount (num 18480) X)) :
    let U := atLevel s.twist X
    let f := fullCount (num 18480) X
    Γ ⊢[PRAAx] slotReads normSlots p U.E U.C (two*f) f (selectedInput s X t p)
      (selectedRow s X t p K j) j :=
  (norm_test_at (selected_slot_tests s X t w J orig res cert place) hj ik).andE₂

#print axioms selected_slot_tests
#print axioms at_principal_pair
#print axioms principal_step
#print axioms selected_projectors
#print axioms selected_slot_rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftLevel
