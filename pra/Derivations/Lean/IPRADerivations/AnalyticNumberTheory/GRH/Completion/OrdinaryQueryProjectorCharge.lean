import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryFixedProjector
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryLevelGroup
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeClassCharge

/-! # Prime allowance of the fixed projection integer

The defect is counted at the quotient of the scale by the rank.
The ordinary, positive twist and level charges use the full scale.
Only the group order and the defect term depend on the level primes. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 36000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open FinalLevelPlaceCount (fullCount)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open Primes (prime)
open SpreadRamifiedIndex (firstLevelPrime secondLevelPrime level_primes)
open TerminalRateHeckeBudget (classCharge class_charge_le defectFactor defectInput defect_input)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open ValuationMul (val_power_product)

variable {Γ : List (Fm PTm 1)} (q : Request) {p H U a b c : PTm 1}

def levelDefect :=
  let s := q.movingInputs
  let x := cutoffCoordinate
  let t := movingOrder q.tailOrder
  let z := principalData q q.tailOrder one
  defectInput (firstLevelPrime s x t) (secondLevelPrime s x t) z.base (auxiliaryRank x)

def projectorCharge (e p a b c : PTm 1) :=
  let x := cutoffCoordinate
  let f := fullCount q.movingInputs.leftModulus x
  let z := principalData q q.tailOrder one
  let j := e*z.lifts*fact z.far
  let G := levelGroup q q.tailOrder
  j*defectFactor z.placeCount z.lifts*val p (levelDefect q) +
    j*z.rank*classCharge (auxiliaryRank x) f p G a b c

theorem level_defect_pos (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder) :
    Γ ⊢[PRAAx] le one (levelDefect q) := by
  let s := q.movingInputs
  let x := cutoffCoordinate
  let t := movingOrder q.tailOrder
  have src := (Prf.impI (q.supply_sources q.tailOrder)).ofNil.impE guard
  have large := (Prf.impI (q.supply_large q.tailOrder)).ofNil.impE guard
  have h := level_primes s x t (query_modulus q) src guard.andE₂.andE₂ guard.andE₂.andE₁
  exact (defect_input s x t one (fieldPrime s t) (firstLevelPrime s x t) (secondLevelPrime s x t)
    src.andE₁ src.andE₂ large (le_refl one) h.andE₁.andE₁.andE₁ h.andE₁.andE₂.andE₁
    h.andE₂.andE₁.andE₁.andE₂ h.andE₂.andE₁.andE₂.andE₂).andE₁

theorem projector_charge_le (e : PTm 1) (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder)
    (hp : Γ ⊢[PRAAx] prime p) (hH : Γ ⊢[PRAAx] le one H) (hU : Γ ⊢[PRAAx] le one U)
    (ha : Γ ⊢[PRAAx] dvd (pw p a) H) (hb : Γ ⊢[PRAAx] dvd (pw p b) U)
    (hc : Γ ⊢[PRAAx] dvd (pw p c) (H*levelGroup q q.tailOrder)) :
    Γ ⊢[PRAAx] le (projectorCharge q e p a b c)
      (val p (fixedProjector q e (H*U) (H*levelGroup q q.tailOrder))) := by
  let G := levelGroup q q.tailOrder
  let r := auxiliaryRank cutoffCoordinate
  let f := fullCount q.movingInputs.leftModulus cutoffCoordinate
  let z := principalData q q.tailOrder one
  let j := e*z.lifts*fact z.far
  let A := NormPair.classFactor q (H*U) (H*G)
  have hG := ((Prf.impI (level_group_bits q q.tailOrder)).ofNil.impE guard).andE₁
  have hA : Γ ⊢[PRAAx] le one A :=
    Common.one_le_mul _ _ (Common.one_le_mul _ _
      (pw_one_le (Common.one_le_mul _ _ hH hU) _) (pw_one_le hG _))
      (Common.one_le_mul _ _ hH hG)
  have cost := class_charge_le r f hp hH hU hG ha hb hc
  have v := val_power_product p (levelDefect q) A (j*defectFactor z.placeCount z.lifts)
    (j*z.rank) hp (level_defect_pos q guard) hA
  exact le_congr (.eqRefl _) v.eqSymm (add_le_add_left _ (mul_le_mul_left (j*z.rank) cost))

#print axioms level_defect_pos
#print axioms projector_charge_le

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
