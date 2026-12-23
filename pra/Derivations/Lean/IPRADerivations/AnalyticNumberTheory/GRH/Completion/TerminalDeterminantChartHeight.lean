import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantCombinedPrice
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateGeometryProduct

/-! # The largest integer height allowed by the joint chart test

Set the mesh and horizon independently of the chart. Keep the two
rounded charges in the joint test and round its total allowance only
once. The index has a separate allowance. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Foundations.SignedFloor (zfloor zfloor_bounds le_zfloor)
open FinalLevelPlaceCount (fullCount)
open FinalLevelTargetPower (levelPower)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderCofinalPlaces (totalPlaceCount)
open PrimeRemainderHarmonicBound (logNum)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalGainCofinalSource (data)
open TerminalJoinNearBound (loss)
open TerminalLocalHeight (Chart Budget)
open TerminalLongFormBudget (completionCost)
open TerminalRateAccount (Geometry)
open TerminalRateClearing (denominator)
open TerminalRateDiagramLower (main)
open TerminalRateDirection (amount)
open TerminalRateExactFees (Arch)
open TerminalRateVolumeBalance (estimates indexAt)
open TerminalRateVolumeCancellation (combined)

variable {Γ : List (Fm PTm 1)}

def chartGeometry (s : Inputs) (t B I M L r v : PTm 1) : Geometry :=
  let x := cutoffCoordinate
  let p := TerminalGainArchCofinal.level s x t I
  let z := data s x t B p
  let D := denominator s x t B
  let ℓ := TerminalAmountReserve.level s x t B
  let E := levelPower (fullCount s.leftModulus x)
  let F := fact L
  let S := fact z.far
  let debit := E*(x*z.base)*totalPlaceCount x*logNum M F p
  ⟨S,E,F,
    ZT.ofNat (D*r)*(ZT.ofNat (main s x t B I M L)-ZT.ofNat debit)+ZT.ofNat (E*F*(two*(r*ℓ))),
    D*v*z.lifts*z.rank*amount s x t B I M L,S*E*F*v*(ℓ+loss s x t B),
    completionCost z.far z.base ℓ r v⟩

variable (a : Chart) (N D M L : PTm 1) (g : Geometry)

def chartCap :=
  zfloor g.available g.weight -
    (stackPrice a N D M L a.volume + ZT.ofNat a.auxiliary*stackPrice a N D M L a.gamma)

/-- A convenient allocation of the aggregate archimedean price. -/
def chartQuote : Arch :=
  ⟨chartCap a N D M L g,ZT.ofNat zero,ZT.ofNat zero,ZT.ofNat zero⟩

theorem quote_joint (hw : Γ ⊢[PRAAx] le one g.weight) :
    Γ ⊢[PRAAx] g.joint (chartStackBudget a N D M L (chartQuote a N D M L g)) a.auxiliary := by
  have h := (zfloor_bounds g.available g.weight hw).andE₁
  unfold Geometry.joint TerminalRateVolumeCancellation.joint
  ipra_zle [combined,chartStackBudget,chartQuote,chartCap,Geometry.available,Geometry.weight] zsl h

theorem le_chart_cap (b : Arch) (hw : Γ ⊢[PRAAx] le one g.weight)
    (price : Γ ⊢[PRAAx] g.joint (chartStackBudget a N D M L b) a.auxiliary) :
    Γ ⊢[PRAAx] zle ((chartStackBudget a N D M L b).arch a.auxiliary) (chartCap a N D M L g) := by
  let k := chartStackBudget a N D M L b
  have h := le_zfloor (combined k a.auxiliary) g.available g.weight hw (by
    unfold Geometry.joint TerminalRateVolumeCancellation.joint at price
    ipra_zle [Geometry.available,Geometry.weight,k] zsl price)
  ipra_zle [combined,k,Budget.arch,chartStackBudget,chartCap] zsl h

theorem chart_rates (s : Inputs) (t B I r v d : PTm 1)
    (hw : Γ ⊢[PRAAx] le one (chartGeometry s t B I M L r v).weight)
    (idx : Γ ⊢[PRAAx] zle (stackPrice a N (denominator s cutoffCoordinate t B) M L a.index)
      (ZT.ofNat (indexAt s t B v d))) :
    let K := denominator s cutoffCoordinate t B
    let b := chartQuote a N K M L (chartGeometry s t B I M L r v)
    Γ ⊢[PRAAx] estimates s t B I M L r v d (chartStackBudget a N K M L b) a.auxiliary :=
  .andI (quote_joint a N _ M L _ hw) idx

#print axioms quote_joint
#print axioms le_chart_cap
#print axioms chart_rates

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
