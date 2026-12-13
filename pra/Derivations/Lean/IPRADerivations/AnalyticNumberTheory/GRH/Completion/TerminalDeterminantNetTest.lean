import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantCancellation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantLog

/-! Reduce the corrected norm bound to a logarithmic estimate, one finite row bound and an unrounded inequality without the full unit column. -/

set_option autoImplicit false
set_option maxHeartbeats 1310000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis
open Products (fact)
open GammaEulerMesh (factorial_positive)
open FinalLevelPlaceCount (fullCount)
open FinalLevelTargetPower (levelPower)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderCofinalPlaces (totalPlaceCount)
open PrimeRemainderHarmonicBound (logNum)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalAmountReserve (level error)
open TerminalCompletionNormHeight (completionHeightDifference)
open TerminalGainArchScaledJet (jet)
open TerminalGainCofinalSource (data)
open TerminalGainFold (weighted)
open TerminalGainWeight (column)
open TerminalJoinNearBound (charge loss)
open TerminalLongFormBudget (completionCost)
open TerminalOriginalGainTranspose (allUnits)
open TerminalRateClearing (denominator)
open TerminalRateDirection (periodAt)
open TerminalRateVolumeCancellation (comparison)
open TerminalRateVolumeReserve (retained)
open TerminalSourceCredit (count)
open TerminalRateSchedule (price)
open TerminalCorrectedPrice (demandAt)

variable {Γ : List (Fm PTm 1)}

variable (s : Inputs) (t B I r v τ : PTm 1) (R : ZB) (extra : PTm 1)

def netTest (arch residual : ZT 1) :=
  let x := cutoffCoordinate
  let p := TerminalGainArchCofinal.level s x t I
  let z := data s x t B p
  let N := count z+extra
  let D := denominator s x t B
  let fee := price s x t B p I (demandAt z R r one D N) N
  let M := fee.mesh
  let L := fee.horizon
  let E := levelPower (fullCount s.leftModulus x)
  let H := jet M L E (periodAt s x t I M L) (x*z.base)
  let U := allUnits z (column M L) z.far (var 0)
  let W := (weighted R (column M L)).sum N (var 0)
  let F := fact z.far
  let A := room z.far z.base (level s x t B) (loss s x t B) (charge s x t B τ one) v r
  zle (ZT.ofNat F*W) (ZT.ofNat (r*z.lifts*z.rank*U)+ZT.ofNat F*residual) ⋏
    netBound E (fact L) D z.lifts (totalPlaceCount x) H (x*z.base) (logNum M (fact L) p)
      r A arch residual

theorem net_price (arch residual : ZT 1)
    (hf : Γ ⊢[PRAAx] le one (fullCount s.leftModulus cutoffCoordinate))
    (h : Γ ⊢[PRAAx] netTest s t B I r v τ R extra arch residual) :
    Γ ⊢[PRAAx] zle arch (correctedVolume s t B I r v τ R extra) := by
  let x := cutoffCoordinate
  let p := TerminalGainArchCofinal.level s x t I
  let z := data s x t B p
  let N := count z+extra
  let D := denominator s x t B
  let fee := price s x t B p I (demandAt z R r one D N) N
  let M := fee.mesh
  let L := fee.horizon
  let E := levelPower (fullCount s.leftModulus x)
  let H := jet M L E (periodAt s x t I M L) (x*z.base)
  let U := allUnits z (column M L) z.far (var 0)
  let W := (weighted R (column M L)).sum N (var 0)
  have he : Γ ⊢[PRAAx] le one E := Common.one_le_mul _ _ Common.one_le_two hf
  exact after_fees z.far z.base (level s x t B) (loss s x t B) (charge s x t B τ one) v r
    D E (fact L) (fact z.far) z.lifts (x*z.base) z.rank (totalPlaceCount x) H
    (logNum M (fact L) p) U arch W residual (factorial_positive _)
    (Common.one_le_mul _ _ (Common.one_le_mul _ _ (factorial_positive _) he) (factorial_positive _))
    h.andE₁ h.andE₂

theorem powered_of_net (q S : PTm 1) (arch residual : ZT 1)
    (hf : Γ ⊢[PRAAx] le one (fullCount s.leftModulus cutoffCoordinate))
    (hd : Γ ⊢[PRAAx] le one (denominator s cutoffCoordinate t B))
    (log : Γ ⊢[PRAAx] logBound q S (denominator s cutoffCoordinate t B) arch)
    (h : Γ ⊢[PRAAx] netTest s t B I r v τ R extra arch residual) :
    Γ ⊢[PRAAx] powerBound q S (denominator s cutoffCoordinate t B)
      (correctedVolume s t B I r v τ R extra) :=
  power_of_log q S _ _ _ hd log (net_price s t B I r v τ R extra arch residual hf h)

#print axioms net_price
#print axioms powered_of_net

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
