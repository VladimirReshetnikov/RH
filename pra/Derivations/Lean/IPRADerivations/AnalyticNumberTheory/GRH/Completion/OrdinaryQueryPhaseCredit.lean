import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryLevelCredit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryLocalMinimum
import IPRADerivations.Foundations.SignedCeilingLevel

/-! # A level credit for arbitrary rank and exponent

At the exceptional prime both the threshold and the index deduction
are exact multiples of the clearing scale. The resulting credit can
be taken as one denominator power, without sampling every prime up
to the exceptional prime. -/

set_option autoImplicit false
set_option maxHeartbeats 5300000
set_option maxRecDepth 61000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SignedFloor (scaled_level_credit)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open RationalLogarithmRate (lowerMeshDen_positive)
open SpreadSelectionCount (stepCount)
open TerminalDeterminantProduct (inactive_index threshold_off)
open TerminalOriginalPrimeLoss (smallNonsplit small_zero_at_cutoff)
open TerminalRateHeckeBudget (unitRow)
open private NormPair.unit_nonnegative from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryInactiveSample

variable {Γ : List (Fm PTm 1)} (q : Request) (r v e M p : PTm 1)

def levelCredit :=
  let z := sampleSource q M
  let U := stepCount v one z.baseLogNum z.baseLogDen
  two*e*(r+num 9*U)*(two*z.lifts*z.placeCount*z.base)

theorem inactive_level_credit
    (off : let z := principalData q q.tailOrder one
           Γ ⊢[PRAAx] smallNonsplit z.twist p z.far ≐ zero) :
    let z := principalData q q.tailOrder one
    Γ ⊢[PRAAx] zle (requiredOrder q r v e M p +
      ZT.ofNat (eqb p z.exceptionPrime * levelCredit q r v e M)) (ZT.ofNat zero) := by
  intro z
  let y := sampleSource q M
  let U := stepCount v one y.baseLogNum y.baseLogDen
  let S := v*(auxiliaryRank cutoffCoordinate+z.rank)
  let R := v*z.rank*(e*z.lifts*z.rank)
  let d := val p (pw p (enlargedCharge q e p))
  have B : Γ ⊢[PRAAx] zle (ZT.ofNat zero)
      (ZT.ofNat z.lifts*(ZT.ofNat S*ZT.ofNat d + ZT.ofNat R*(unitRow z).val p (var 0))) := by
    ipra_zle 𝔞 (z.lifts*S*d) + 𝔞 (z.lifts*R)*zsl (NormPair.unit_nonnegative (Γ := Γ) z p)
  have hl : Γ ⊢[PRAAx] le one z.lifts := pw_one_le Common.one_le_two _
  have hd : Γ ⊢[PRAAx] le one y.baseLogDen := lowerMeshDen_positive _ _
  have hi := (inactive_index y p (samplePower q) U hd off).andE₂
  unfold requiredOrder
  rw [orders_at]
  exact scaled_level_credit (D := pw two p) (P := samplePower q) e r (num 9*U)
    (eqb p z.exceptionPrime) (two*z.lifts*z.placeCount*z.base) _ _ _ hl
    (Common.one_le_succ _) (pw_one_le Common.one_le_two p) B (threshold_off y p off) hi

theorem far_order_credit (late : Γ ⊢[PRAAx] le (principalData q q.tailOrder one).far p) :
    let z := principalData q q.tailOrder one
    Γ ⊢[PRAAx] zle (requiredOrder q r v e M p +
      ZT.ofNat (eqb p z.exceptionPrime * levelCredit q r v e M)) (ZT.ofNat zero) :=
  inactive_level_credit q r v e M p (small_zero_at_cutoff _ _ _ late)

#print axioms inactive_level_credit
#print axioms far_order_credit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
