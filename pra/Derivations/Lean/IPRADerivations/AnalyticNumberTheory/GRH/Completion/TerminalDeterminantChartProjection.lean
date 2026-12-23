import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantChartHeight
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateVolumeDiagram
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantPrincipalNet

/-! # Rounding the principal chart with the first projected column estimate

The extra two units inside the projector allowance are scaled by the
positive selected rank and the clearing denominator. They pay for
the norm observation and the final ceiling even at rank one. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open TerminalRateProjectionAllowance (sourceAllowance)
open LeanProofs.IPRA.Analysis
open Products (fact)
open FinalLevelPlaceCount (fullCount)
open FinalLevelTargetPower (levelPower)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces totalPlaceCount)
open PrimeRemainderCofinalPrincipalLevel (cutoffWithPrincipal)
open PrimeRemainderHarmonicBound (logNum)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open TerminalCorrectedPrice (demandAt)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalGainCopies (copies)
open TerminalJoinNearBound (baseLogDen)
open TerminalRateClearing (denominator exact_scale)
open TerminalRateDirectionBalance (diagram branch)
open TerminalSourceCredit (count)

variable {Γ : List (Fm PTm 1)}

private theorem rounded_column (K r E F R O X debit : PTm 1) (C : ZT 1)
    (hr : Γ ⊢[PRAAx] le one r) (hK : Γ ⊢[PRAAx] le one K)
    (col : Γ ⊢[PRAAx] zle (ZT.ofNat (E*F)*C)
      (ZT.ofNat K*(ZT.ofNat (R+E*O)-ZT.ofNat debit))) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (E*F)*(ZT.ofNat r*(C+ZT.ofNat (K*X))+ZT.ofNat two))
      (ZT.ofNat (K*r)*(ZT.ofNat (R+E*(O+F*(X+two)))-ZT.ofNat debit)) := by
  have pos := Common.one_le_mul _ _ hK hr
  ipra_zle 𝔞 r*zsl col + 2*𝔞 (E*F)*sl pos

theorem chart_covolume_of_column (s : Inputs) (t B I r v A h : PTm 1) (Y : ZB)
    (extra : PTm 1) (C : ZT 1)
    (left : s.leftModulus = num 18480) (right : s.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (hB : Γ ⊢[PRAAx] le one B) (hr : Γ ⊢[PRAAx] le one r)
    (bounds : Γ ⊢[PRAAx] le one I ⋏ le I (TerminalRateSelected.limit s cutoffCoordinate)) :
    let x := cutoffCoordinate
    let p := level s x t I
    let z := data s x t B p
    let c := principalPrice s t B I A h r Y extra
    let M := c.mesh
    let L := c.horizon
    let f := fullCount s.leftModulus x
    let E := levelPower f
    let F := fact L
    let K := denominator s x t B
    let P := logNum M F p
    let R := diagram s x t B I M L
    let O := branch x z.lifts f F P+sourceAllowance f (x*z.base) (logNum M F z.base)
    let debit := E*(x*z.base)*totalPlaceCount x*P
    (Γ ⊢[PRAAx] zle (ZT.ofNat (E*F)*C)
      (ZT.ofNat K*(ZT.ofNat (R+E*O)-ZT.ofNat debit))) →
    (Γ ⊢[PRAAx] zle
      (ZT.ofNat (E*F)*(ZT.ofNat r*(C+ZT.ofNat (K*pw x (num 99)))+ZT.ofNat two))
      (chartGeometry s t B I M L r v).covolume) := by
  intro x p z c M L f E F K P R O debit col
  have principal : Γ ⊢[PRAAx] le (cutoffWithPrincipal s t) x := le_trans (le_add_right _ _) large
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x := le_trans (le_add_right _ _) principal
  have hK := (exact_scale s x t B sources.andE₁ sources.andE₂ places hB).andE₁
  let N := count z+extra
  let J := factor s t*baseLogDen s x t B
  let r' := rank s t B (clearing z A*h*r)
  let Y' := copies (correction z A r Y) (J*h)
  let demand := demandAt z Y' r' one K N
  let d := ZT.ofNat r*(C+ZT.ofNat (K*pw x (num 99)))+ZT.ofNat two
  exact TerminalRateVolumeDiagram.rounded_at_price s t B I demand N r d left right sources
    large div hB bounds (rounded_column K r E F R O (pw x (num 99)) debit C hr hK col)

#print axioms chart_covolume_of_column

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
