import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryTraceLevel
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexLevelTrace
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftLevelFactors

/-! # The moving trace data of the two principal primes

Use the norm and generator selected for the full marks. The conductor
of the support calculation is given in its prime factorization, while
the point reader uses the place-count formula for the same number. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 50000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryMovingTrace

open_ipra
open Ramanujan.TraceBox (LevelData)
open OrdinaryTraceOrder (binaryIndex ternaryIndex)
open OrdinaryTwistParameter (coefficient coefficient_spec)
open PrimeRemainderCenterName (source)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open PrincipalLevelSplitRoot (formConstant)
open SpreadNeighborOrdinaryConductor (conductor)
open SpreadRamifiedIndex (firstLevelPrime secondLevelPrime level_data)
open TerminalLiftLevel (generator)

variable {Γ : List (Fm PTm 1)}

def principalNorm (s : Inputs) (X t : PTm 1) :=
  firstLevelPrime s X t * secondLevelPrime s X t

abbrev traceLevel (Γ : List (Fm PTm 1)) (d X M : PTm 1) (π : QT 1) :=
  let a := succ (binaryIndex X)
  let b := ternaryIndex X
  LevelData Γ (coefficient d) (conductor a b) M (a+b+num 3) π

theorem moving_level (s : Inputs) (X t : PTm 1)
    (left : s.leftModulus = num 18480)
    (src : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) X)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (res : Γ ⊢[PRAAx] rem s.twist (num 18480) ≐ num 9239) :
    traceLevel Γ s.twist X (principalNorm s X t) (generator s X t) := by
  have eq : Γ ⊢[PRAAx] formConstant s.twist ≐ coefficient s.twist :=
    Division.quo_eq_mul
      (Common.pos_of_one_le (Common.one_le_mul _ _ Common.one_le_two Common.one_le_two))
      (coefficient_spec res).andE₁
  exact level_data s X t (coefficient s.twist) (succ (binaryIndex X)) (ternaryIndex X) left src large div eq

#print axioms moving_level

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryMovingTrace
