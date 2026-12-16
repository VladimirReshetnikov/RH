import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantValuationModels

/-! The local stack bounds need only price one majorant at the norm's own
schedule. Combine this estimate with the archimedean, room and period bounds. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 7600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend)
open PolynomialBisection (zle_trans zle_scale)
open Products (fact)
open FinalLevelPlaceCount (fullCount)
open FinalLevelTargetPower (levelPower)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderCofinalPlaces (totalPlaceCount)
open PrimeRemainderHarmonicBound (logNum)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalAmountReserve (level)
open TerminalGainArchScaledJet (jet)
open TerminalGainCofinalSource (data)
open TerminalGainFold (weighted)
open TerminalGainWeight (column)
open TerminalJoinNearBound (loss)
open TerminalRateClearing (denominator)
open TerminalRateDirection (periodAt)
open TerminalSourceCredit (count)
open RationalSupMetric (denominatorOf)

variable (s : Inputs) (t B I Q h r v : PTm 1) (arch : ZT 1)

/-- The actual height exponent, the weighted majorant, their joint budget,
and the lower estimate for the period use one common mesh and horizon. -/
def stackBudget (Ω : Set (Fm PTm 1))
    (rows : TerminalOriginalPrimeExponent.SourceData → PTm 1 → ZB → Prop) : Prop :=
  let x := cutoffCoordinate
  let p := TerminalGainArchCofinal.level s x t I
  let z := data s x t B p
  let A := valuationClearing z h
  let R := valuationRow z Q h r
  let extra := succ (denominatorOf Q)
  let N := count z+extra
  let fee := principalPrice s t B I A h r R extra
  let M := fee.mesh
  let L := fee.horizon
  let E := levelPower (fullCount s.leftModulus x)
  let H := jet M L E (periodAt s x t I M L) (x*z.base)
  let D := denominator s x t B
  let c := totalPlaceCount x
  ∃ (U : ZB) (a b g : ZT 1),
    rows z N U ∧
    zle arch a ∈ Ω ∧
    zle (ZT.ofNat D*(weighted U (column M L)).sum N (var 0))
      (ZT.ofNat (clearing z A*fact L)*b) ∈ Ω ∧
    zle (ZT.ofNat E*(a+b-ZT.ofNat (perCopy r v (level s x t B) (loss s x t B)))) g ∈ Ω ∧
    zle (ZT.ofNat (fact L)*g) (ZT.ofNat (D*r)*
      (ZT.ofNat (z.lifts*c*H)-ZT.ofNat (E*(x*z.base)*c*logNum M (fact L) p))) ∈ Ω

def stackEstimates (Ω : Set (Fm PTm 1)) : Prop :=
  stackBudget s t B I Q h r v arch Ω (fun z N U => localStacks z Q h r N U Ω)

theorem principal_net_of_stacks {M : PRAModel} {y : M.V} (gen : Generated M y)
    (bounds : stackEstimates s t B I Q h r v arch (theory M y)) :
    let z := data s cutoffCoordinate t B (TerminalGainArchCofinal.level s cutoffCoordinate t I)
    principalNet s t B I (valuationClearing z h) h r (valuationRow z Q h r)
      (succ (denominatorOf Q)) v arch ∈ theory M y := by
  intro z
  obtain ⟨U,a,b,g,hrows,ha,hb,room,period⟩ := bounds
  have hw := valuation_residual_le gen s t B I Q h r U hrows
  have use := prepend ha (prepend hw (prepend hb (prepend room (prepend period
    (by simp [Uses] : Uses (theory M y) [])))))
  refine close (maximal M y) use ?_
  let D := denominator s cutoffCoordinate t B
  exact net_of_split _ _ D _ _ _ _ _ _ _ _ _ _ arch _ a b g Prf.hyp0
    (zle_trans (zle_scale D Prf.hyp1) Prf.hyp2) Prf.hyp3 Prf.hyp3.wk

#print axioms principal_net_of_stacks

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
