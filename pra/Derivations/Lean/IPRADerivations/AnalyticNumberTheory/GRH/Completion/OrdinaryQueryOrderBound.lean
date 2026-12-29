import IPRADerivations.Analysis.Exponential.FiniteSeries.Graded.HalfThresholdComparison
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryLevelCredit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryUnitCredit

/-! # One signed inequality for all sampled prime orders

The ordinary loss covers one half of the exceptional contribution.
The separate level term covers the other half. Only a small nonsplit
prime incurs the two rounding allowances. -/

set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 50000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open GradedExponential (rowAllowance rowDiscount selected_comparison discounted_comparison)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open Primes (prime)
open RationalLogarithmRate (lowerMeshDen_positive)
open SpreadSelectionCount (stepCount)
open TerminalDeterminantProduct (inactive_index levelTerm principal)
open TerminalIndexTable (row)
open TerminalOriginalPrimeLoss (smallNonsplit)
open private small_bit chosen_guards from
  IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalPrimeLossAllRows

variable {Γ : List (Fm PTm 1)} (q : Request) (M : PTm 1)

def sampleUnit (p : PTm 1) :=
  (sampleOrders q one one (samplePower q) M).subst ![p,var 0]

def orderScale :=
  let d := (sampleSource q M).baseLogDen
  two*(d*d)

def orderAllowance (p : PTm 1) :=
  let z := sampleSource q M
  let H := z.baseLogDen*z.baseLogDen
  rowAllowance H (samplePower q) z.rank z.lifts (inst2 (principal z) p (var 0))
    (smallNonsplit z.twist p z.far)

def orderDiscount (p : PTm 1) :=
  let z := sampleSource q M
  let H := z.baseLogDen*z.baseLogDen
  let P := samplePower q
  let i := row z P (stepCount one one z.baseLogNum z.baseLogDen*one) p (var 0)
  rowDiscount H P z.rank (inst2 z.signed.neg p (var 0)) i
    (auxiliaryRank cutoffCoordinate+z.rank) (enlargedCharge q one p) (levelTerm z p)

theorem order_scale_positive : Γ ⊢[PRAAx] le one (orderScale q M) := by
  have h := lowerMeshDen_positive (Γ := Γ) (principalData q q.tailOrder one).base M
  exact Common.one_le_two_mul _ (Common.one_le_mul _ _ h h)

theorem sample_order_bound (p : PTm 1) (hp : Γ ⊢[PRAAx] prime p)
    (hk : Γ ⊢[PRAAx] le one (sampleSource q M).rank)
    (far : Γ ⊢[PRAAx] le (sampleSource q M).far (sampleSource q M).exceptionPrime) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (orderScale q M)*sampleUnit q M p + ZT.ofNat (orderDiscount q M p))
      (ZT.ofNat (orderAllowance q M p)) := by
  let z := sampleSource q M
  let P := samplePower q
  let C := stepCount one one z.baseLogNum z.baseLogDen
  have power := sample_power_eq q hk
  ipra_rcases small_bit z.twist p z.far as off | on with [power,hp,hk,far]
  · have loss := (inactive_index z p P C (lowerMeshDen_positive _ _) off).andE₁
    exact discounted_comparison (L := z.lifts) (inst2 (principal z) p (var 0))
      (smallNonsplit z.twist p z.far) power loss (inactive_order q M p hp off)
  have hi := (chosen_guards _ _ _ on).andE₂
  have other : _ ⊢[PRAAx] levelTerm z p ≐ zero :=
    mul_eq_zero_of_left (eqb_of_ne (Common.ne_of_lt (le_trans hi far)))
  exact selected_comparison (Common.one_le_succ _) power (charge_degree q P p hp) on other
    (sample_order_credit q P M p hk hi on)

#print axioms order_scale_positive
#print axioms sample_order_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
