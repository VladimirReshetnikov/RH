import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantUnitBalance
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantRoomPower
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantSource

/-! Evaluate the price mesh once at the replicated rank. The net estimate at the original rank then pays the full corrected price by exact cancellation of the unit sum. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis
open Products (fact)
open FinalLevelPlaceCount (fullCount)
open FinalLevelTargetPower (levelPower)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces totalPlaceCount)
open PrimeRemainderHarmonicBound (logNum)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalAmountReserve (level)
open TerminalGainArchScaledJet (jet)
open TerminalGainCofinalSource (data)
open TerminalGainCopies (copies)
open TerminalGainFold (weighted)
open TerminalGainWeight (column)
open TerminalJoinNearBound (baseLogDen loss rankFraction)
open TerminalRateClearing (denominator)
open TerminalRateDirection (periodAt)
open TerminalSourceCredit (count)
open TerminalRateSchedule (price)
open TerminalCorrectedPrice (demandAt)

variable {Γ : List (Fm PTm 1)}

variable (s : Inputs) (t B I A h r : PTm 1) (R : ZB) (extra : PTm 1)

def principalPrice :=
  let x := cutoffCoordinate
  let p := TerminalGainArchCofinal.level s x t I
  let z := data s x t B p
  let N := count z+extra
  let J := factor s t*baseLogDen s x t B
  let r' := rank s t B (clearing z A*h*r)
  let R' := copies (correction z A r R) (J*h)
  price s x t B p I (demandAt z R' r' one (denominator s x t B) N) N

def principalResidual :=
  let z := data s cutoffCoordinate t B (TerminalGainArchCofinal.level s cutoffCoordinate t I)
  let fee := principalPrice s t B I A h r R extra
  (weighted R (column fee.mesh fee.horizon)).sum (count z+extra) (var 0)

def principalNet (v : PTm 1) (arch : ZT 1) :=
  let x := cutoffCoordinate
  let p := TerminalGainArchCofinal.level s x t I
  let z := data s x t B p
  let fee := principalPrice s t B I A h r R extra
  let M := fee.mesh
  let L := fee.horizon
  let E := levelPower (fullCount s.leftModulus x)
  let H := jet M L E (periodAt s x t I M L) (x*z.base)
  originalNet E (fact L) (denominator s x t B) z.lifts (totalPlaceCount x)
    H (x*z.base) (logNum M (fact L) p) (clearing z A) r v (level s x t B)
    (loss s x t B) arch (principalResidual s t B I A h r R extra)

theorem net_of_principal (v : PTm 1) (arch : ZT 1)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) cutoffCoordinate)
    (hB : Γ ⊢[PRAAx] le one B)
    (far : Γ ⊢[PRAAx] le (TerminalJoinNearBound.farCutoff s cutoffCoordinate t)
      (TerminalGainArchCofinal.level s cutoffCoordinate t I))
    (fit : Γ ⊢[PRAAx] rankFraction s cutoffCoordinate t r v)
    (bound : Γ ⊢[PRAAx] principalNet s t B I A h r R extra v arch) :
    let x := cutoffCoordinate
    let z := data s x t B (TerminalGainArchCofinal.level s x t I)
    let P := clearing z A
    let J := factor s t*baseLogDen s x t B
    let k := P*h*r
    Γ ⊢[PRAAx] netTest s t B I (rank s t B k) (width s t B k) (steps s t B k)
      (copies (correction z A r R) (J*h)) extra (ZT.ofNat (J*P*h)*arch)
      (ZT.ofNat (J*h)*principalResidual s t B I A h r R extra) := by
  intro x z P J k
  let p := TerminalGainArchCofinal.level s x t I
  let fee := principalPrice s t B I A h r R extra
  have inside : Γ ⊢[PRAAx] le z.far (count z+extra) :=
    le_trans far (le_trans (le_succ_self p) (le_add_right _ _))
  ipra_rcases source_guards s t B p sources large hB as ⟨hQ,hx,hN,hb,div⟩
  refine .andI (unit_balance z A r (factor s t) (baseLogDen s x t B) h R
    (column fee.mesh fee.horizon) (count z+extra) hQ hx hN hb div inside) ?_
  exact replicated_net s t B P h r v (levelPower (fullCount s.leftModulus x))
    (fact fee.horizon) (denominator s x t B) z.lifts (totalPlaceCount x)
    (jet fee.mesh fee.horizon (levelPower (fullCount s.leftModulus x))
      (periodAt s x t I fee.mesh fee.horizon) (x*z.base))
    (x*z.base) (logNum fee.mesh (fact fee.horizon) p) _ _ arch
    (principalResidual s t B I A h r R extra) fit
    (PolynomialBisection.zle_refl _) (PolynomialBisection.zle_refl _) bound

#print axioms net_of_principal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
