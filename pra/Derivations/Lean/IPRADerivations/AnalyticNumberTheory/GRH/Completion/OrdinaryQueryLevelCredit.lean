import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQuerySampleOrders
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalInactiveIndex
import IPRADerivations.Foundations.SignedCeilingDiscount

/-! # An integral bound for every inactive prime

Set the degree equal to the clearing power. The charge then contains
that power as a factor. No rounding allowance is needed at an inactive
prime, even when it occurs in the denominators of the chosen pair. -/

set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 48000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SignedFloor (repeated_negative_credit)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open GammaEulerMesh (factorial_positive)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open Primes (prime)
open Products (fact)
open RationalLogarithmRate (lowerMeshDen lowerMeshNum lowerMeshDen_positive)
open RationalPrimeValuation (val_prime_power)
open SpreadSelectionCount (stepCount)
open TerminalDeterminantProduct (inactive_index levelTerm threshold_off withLog)
open TerminalIndexTable (row)
open TerminalOriginalPrimeLoss (smallNonsplit)
open private NormPair.unit_nonnegative from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryInactiveSample

variable {Γ : List (Fm PTm 1)} (q : Request)

def samplePower :=
  let z := principalData q q.tailOrder one
  succ (pred (z.rank*fact z.far))

def sampleSource (M : PTm 1) :=
  let z := principalData q q.tailOrder one
  withLog z (lowerMeshNum z.base M) (lowerMeshDen z.base M)

theorem sample_power_eq (hk : Γ ⊢[PRAAx] le one (principalData q q.tailOrder one).rank) :
    let z := principalData q q.tailOrder one
    Γ ⊢[PRAAx] samplePower q ≐ z.rank*fact z.far :=
  (Common.pos_of_one_le (Common.one_le_mul _ _ hk (factorial_positive _))).eqSymm

theorem charge_degree (e p : PTm 1) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] val p (pw p (enlargedCharge q e p)) ≐ e*enlargedCharge q one p := by
  refine (val_prime_power p _ hp).eqTrans ?_
  unfold enlargedCharge projectorCharge
  ipra_ring

theorem inactive_order (M p : PTm 1) (hp : Γ ⊢[PRAAx] prime p)
    (off : let z := sampleSource q M
           Γ ⊢[PRAAx] smallNonsplit z.twist p z.far ≐ zero) :
    let z := sampleSource q M
    let P := samplePower q
    let C := stepCount one one z.baseLogNum z.baseLogDen
    let i := row z P (C*one) p (var 0)
    let R := auxiliaryRank cutoffCoordinate+z.rank
    let o := (sampleOrders q one one P M).subst ![p,var 0]
    Γ ⊢[PRAAx] zle (o+ZT.ofNat (two*i+R*enlargedCharge q one p+two*P*levelTerm z p))
      (ZT.ofNat zero) := by
  intro z P C i R o
  let base := principalData q q.tailOrder one
  have hl : Γ ⊢[PRAAx] le one base.lifts := pw_one_le Common.one_le_two _
  dsimp only [o]
  rw [orders_at]
  exact repeated_negative_credit (D := pw two p) (P := P) z.rank i _ _ (enlargedCharge q one p)
    (levelTerm z p) R _ hl (Common.one_le_succ _) (pw_one_le Common.one_le_two p)
    (NormPair.unit_nonnegative base p) (threshold_off z p off) (charge_degree q P p hp)

theorem level_order (M p : PTm 1) (hp : Γ ⊢[PRAAx] prime p)
    (off : let z := sampleSource q M
           Γ ⊢[PRAAx] smallNonsplit z.twist p z.far ≐ zero) :
    let z := sampleSource q M
    let P := samplePower q
    let C := stepCount one one z.baseLogNum z.baseLogDen
    let o := (sampleOrders q one one P M).subst ![p,var 0]
    Γ ⊢[PRAAx] zle (o+ZT.ofNat (P*(two+num 18*C)*levelTerm z p)) (ZT.ofNat zero) := by
  intro z P C o
  have hd : Γ ⊢[PRAAx] le one z.baseLogDen := lowerMeshDen_positive _ _
  have eq := (inactive_index z p P C hd off).andE₂
  have h := inactive_order q M p hp off
  dsimp only at h
  ipra_zle zsl h + 𝔞 ((auxiliaryRank cutoffCoordinate+z.rank)*enlargedCharge q one p)
    with 𝔞 two*natEq eq

#print axioms sample_power_eq
#print axioms charge_degree
#print axioms inactive_order
#print axioms level_order

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
