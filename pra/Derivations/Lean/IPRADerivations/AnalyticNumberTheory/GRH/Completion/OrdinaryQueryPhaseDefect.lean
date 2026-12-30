import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPhaseCredit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryLevelPair
import IPRADerivations.Foundations.SignedCeilingDeductions

/-! # The two level primes give a second exact deduction

The product of the two supplied primes occurs to at least the base
power in the defect. The auxiliary rank is at least the source rank,
so the combined rank pays twice the source rank. This cancels the
rank and factorial in the clearing power, leaving a deduction in
whole units alongside the exceptional prime. -/

set_option autoImplicit false
set_option maxHeartbeats 6300000
set_option maxRecDepth 65200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SignedFloor (scaled_level_deductions)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open Primes (prime)
open Products (fact)
open RationalLogarithmRate (lowerMeshDen_positive)
open RationalPrimeValuation (val_prime_power)
open SpreadSelectionCount (stepCount)
open TerminalDeterminantProduct (inactive_index threshold_off)
open TerminalOriginalPrimeLoss (small_zero_at_cutoff)
open TerminalRateHeckeBudget (cofinal_rank_bounds defectFactor unitRow)
open private NormPair.unit_nonnegative from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryInactiveSample

variable {Γ : List (Fm PTm 1)} (q : Request) (r v e M p : PTm 1)

def pairCredit :=
  let z := principalData q q.tailOrder one
  two*e*v*z.lifts*defectFactor z.placeCount z.lifts*z.base

theorem pair_charge (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder)
    (hp : Γ ⊢[PRAAx] prime p) :
    let z := principalData q q.tailOrder one
    let S := v*(auxiliaryRank cutoffCoordinate+z.rank)
    let J := val p (levelPair q)*pairCredit q v e
    Γ ⊢[PRAAx] le (samplePower q*J) (S*val p (pw p (enlargedCharge q e p))) := by
  intro z S J
  let s := q.movingInputs
  let x := cutoffCoordinate
  let t := movingOrder q.tailOrder
  let F := defectFactor z.placeCount z.lifts
  let d := val p (levelPair q)
  have src := (q.supply_sources q.tailOrder).impI.ofNil.impE guard
  have large := (q.supply_large q.tailOrder).impI.ofNil.impE guard
  have hk := (cofinal_rank_bounds s x t one (fieldPrime s t) src.andE₁ src.andE₂ large
    (le_refl one)).andE₁
  have power := sample_power_eq q hk
  have hl : Γ ⊢[PRAAx] le one z.lifts := pw_one_le Common.one_le_two _
  have ranks : Γ ⊢[PRAAx] le z.rank (auxiliaryRank x) := by
    change Γ ⊢[PRAAx] le (monus (succ (auxiliaryRank x)) z.lifts) (auxiliaryRank x)
    apply Order.monus_le_of_le_add
    ipra_le sl hl
  have defect : Γ ⊢[PRAAx] le (e*z.lifts*fact z.far*F*(z.base*d))
      (val p (pw p (enlargedCharge q e p))) := by
    refine le_congr (.eqRefl _) (val_prime_power p _ hp).eqSymm ?_
    unfold enlargedCharge projectorCharge
    exact le_trans (mul_le_mul_left _ (level_pair_defect q p guard hp)) (le_add_right _ _)
  refine le_trans ?_ (mul_le_mul_left S defect)
  refine le_congr (congrMul power.eqSymm (.eqRefl J)) (.eqRefl _) ?_
  ipra_le [J,S,F,d,pairCredit,x,z]
    𝔞 (v*e*z.lifts*fact z.far*F*z.base*d)*sl ranks

theorem far_order_pair_credit (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder)
    (hp : Γ ⊢[PRAAx] prime p) (late : Γ ⊢[PRAAx] le (principalData q q.tailOrder one).far p) :
    let z := principalData q q.tailOrder one
    Γ ⊢[PRAAx] zle (requiredOrder q r v e M p + ZT.ofNat
      (eqb p z.exceptionPrime * levelCredit q r v e M + val p (levelPair q) * pairCredit q v e))
      (ZT.ofNat zero) := by
  intro z
  let y := sampleSource q M
  let U := stepCount v one y.baseLogNum y.baseLogDen
  let S := v*(auxiliaryRank cutoffCoordinate+z.rank)
  let R := v*z.rank*(e*z.lifts*z.rank)
  let d := val p (pw p (enlargedCharge q e p))
  let J := val p (levelPair q)*pairCredit q v e
  have off := small_zero_at_cutoff z.twist p z.far late
  have paid : Γ ⊢[PRAAx] le (samplePower q*J) (S*d) := pair_charge q v e p guard hp
  have B : Γ ⊢[PRAAx] zle (ZT.ofNat (z.lifts*samplePower q*J))
      (ZT.ofNat z.lifts*(ZT.ofNat S*ZT.ofNat d + ZT.ofNat R*(unitRow z).val p (var 0))) := by
    ipra_zle 𝔞 z.lifts*sl paid + 𝔞 (z.lifts*R)*zsl (NormPair.unit_nonnegative (Γ := Γ) z p)
  have hl : Γ ⊢[PRAAx] le one z.lifts := pw_one_le Common.one_le_two _
  have hd : Γ ⊢[PRAAx] le one y.baseLogDen := lowerMeshDen_positive _ _
  have hi := (inactive_index y p (samplePower q) U hd off).andE₂
  unfold requiredOrder
  rw [orders_at]
  exact scaled_level_deductions (D := pw two p) (P := samplePower q) e r (num 9*U)
    (eqb p z.exceptionPrime) (two*z.lifts*z.placeCount*z.base) _ _ _ J hl
    (Common.one_le_succ _) (pw_one_le Common.one_le_two p) B (threshold_off y p off) hi

#print axioms pair_charge
#print axioms far_order_pair_credit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
