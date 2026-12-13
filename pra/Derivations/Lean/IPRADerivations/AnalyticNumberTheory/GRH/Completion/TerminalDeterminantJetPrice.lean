import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantJetDebit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateDirection

/-! At the actual price mesh the discriminant identity bounds the unused unit share. Only the remaining finite costs enter the signed local allowance. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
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
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open TerminalOriginalGainTranspose (allUnits)
open TerminalRateDirection (jets amount)

variable {Γ : List (Fm PTm 1)}

variable (s : Inputs) (t B I A h r v u : PTm 1) (R : ZB) (extra : PTm 1) (arch allowance : ZT 1)

def jetTests :=
  let x := cutoffCoordinate
  let p := TerminalGainArchCofinal.level s x t I
  let z := data s x t B p
  let fee := principalPrice s t B I A h r (correction z A u R) extra
  let M := fee.mesh
  let L := fee.horizon
  let D := denominator s x t B
  let W := (weighted R (column M L)).sum (count z+extra) (var 0)
  let E := levelPower (fullCount s.leftModulus x)
  let H := jet M L E (periodAt s x t I M L) (x*z.base)
  zle (ZT.ofNat D*W) (ZT.ofNat (clearing z A*fact L)*allowance) ⋏
    jetBudget E (fact L) D z.lifts z.rank (totalPlaceCount x) H (x*z.base)
      (logNum M (fact L) p) (jets s x t B I M L) u r v (level s x t B)
      (loss s x t B) arch allowance

theorem principal_of_jets
    (left : s.leftModulus = num 18480)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (hB : Γ ⊢[PRAAx] le one B)
    (bounds : Γ ⊢[PRAAx] le one I ⋏ le I (TerminalRateSelected.limit s cutoffCoordinate))
    (far : Γ ⊢[PRAAx] le (TerminalJoinNearBound.farCutoff s cutoffCoordinate t)
      (TerminalGainArchCofinal.level s cutoffCoordinate t I))
    (tests : Γ ⊢[PRAAx] jetTests s t B I A h r v u R extra arch allowance) :
    let z := data s cutoffCoordinate t B (TerminalGainArchCofinal.level s cutoffCoordinate t I)
    Γ ⊢[PRAAx] principalNet s t B I A h r (correction z A u R) extra v arch := by
  intro z
  let x := cutoffCoordinate
  let p := TerminalGainArchCofinal.level s x t I
  let N := count z+extra
  let D := denominator s x t B
  let J := factor s t*baseLogDen s x t B
  let R' := correction z A u R
  let demand := demandAt z (copies (correction z A r R') (J*h)) (rank s t B (clearing z A*h*r)) one D N
  let fee := principalPrice s t B I A h r R' extra
  let M := fee.mesh
  let L := fee.horizon
  let E := levelPower (fullCount s.leftModulus x)
  let H := jet M L E (periodAt s x t I M L) (x*z.base)
  let w := column M L
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) large)
  have clock := TerminalGainArchSharedClock.paid s x t I (succ demand) N
    sources.andE₁ sources.andE₂ places
  have gap := TerminalRateDirection.at_discriminant s x t B I M L left sources.andE₁ sources.andE₂
    large div hB bounds clock.andE₁ clock.andE₂.andE₁
  have inside : Γ ⊢[PRAAx] le z.far N :=
    le_trans far (le_trans (le_succ_self p) (le_add_right _ _))
  ipra_rcases source_guards s t B p sources places hB as ⟨hQ,hx,hN,hb,divides⟩
  have row := correction_sum z A u R w N hQ hx hN hb divides inside
  exact debit_units E (fact L) D z.lifts z.rank (totalPlaceCount x) H (x*z.base)
    (logNum M (fact L) p) (jets s x t B I M L) u r v (level s x t B) (loss s x t B)
    (fact z.far) A (allUnits z w z.far (var 0)) (amount s x t B I M L)
    arch allowance _ _ gap.andE₁ row tests.andE₁ tests.andE₂

#print axioms principal_of_jets

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
