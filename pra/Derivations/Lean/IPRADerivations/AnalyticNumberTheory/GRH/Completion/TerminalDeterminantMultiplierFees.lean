import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantChartSlots
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexMultiplierLattice

/-! # Signed chart fees from two counts and a lift family

Put the cost of each rational multiplier into the corresponding fee
column. The local fee comparisons then follow from the column sums.
The real estimates also give both nonvanishing conditions needed for
the local valuation tests. -/

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 44000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis
open Products (fact)
open RationalLogarithmRate (scalarFactors)
open RationalPrimeValuation (integralFactors nonzero)
open RationalScalarPowerGaussianEmbedding renaming power → scalarPower
open RationalSupMetric (denominatorOf)
open SignedPrimeHeight (LiftComparison dyadicFamily indexed normColumn_bounds squareRow)
open FinalLevelPlaceCount (fullCount)
open FinalLevelTargetPower (levelPower)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderCofinalPrincipalLevel (cofinalBase farCutoff)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open TerminalCorrectedGram (Data)
open TerminalGainCofinalSource (data)
open TerminalGainWeight (column)
open TerminalIndexNorm (multiplierInput)
open TerminalOriginalGainTranspose (allUnits)
open TerminalRateClearing (denominator exact_scale)
open TerminalRateDirection (jets)
open TerminalRateHeckeBudget (Parts ProductData budget pairs slot_inputs_at)
open TerminalSourceCredit (count)

variable {Γ : List (Fm PTm 1)}

theorem chart_fees_of_multipliers (s : Inputs) (t B I P τ d r X : PTm 1)
    (a : Data 1) (basis : PTm 2) (U : LiftComparison)
    (parts : Parts) (cost rows : ZB) (q₁ q₂ n j : PTm 1)
    (left : s.leftModulus = num 18480) (right : s.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (bounds : Γ ⊢[PRAAx] le one I ⋏ le I (TerminalRateSelected.limit s cutoffCoordinate))
    (hv : Γ ⊢[PRAAx] le one a.columnCount) (he : Γ ⊢[PRAAx] le one a.degree)
    (hq : Γ ⊢[PRAAx] le two q₁) (hp : Γ ⊢[PRAAx] le two q₂)
    (qwin : Γ ⊢[PRAAx] le q₁ (pw (cofinalBase s cutoffCoordinate t) (num 11)))
    (pwin : Γ ⊢[PRAAx] le q₂ (pw (cofinalBase s cutoffCoordinate t) (num 11)))
    (funded : Γ ⊢[PRAAx] le (slotMeshBudget a.columnCount q₁ q₂ n j U) B) :
    let x := cutoffCoordinate
    let p := TerminalGainArchCofinal.level s x t I
    let z := data s x t B p
    let D := denominator s x t B
    let v := a.columnCount
    let h := a.degree*P
    let Q := scalarPower X P
    let extra := succ (denominatorOf Q)
    let N := count z+extra
    let c := principalPrice s t B I (valuationClearing z h) h r (valuationRow z Q h r) extra
    let M := c.mesh
    let L := c.horizon
    let W := U.withOrders q₁ q₂
    let R := dyadicFamily D (monus (farCutoff s x t) two) h
    let A : ProductData := ⟨R,n,parts,cost,rows⟩
    let g := (W.ratios.auxiliary j).multiplier j
    let v₀ := (W.correction n).q v z.lifts
    let f := multiplierInput z P τ d a (squareRow R j) (A.table z v) g v₀ basis
    let b := f.chart r
    let E := levelPower (fullCount s.leftModulus x)
    let T := fact z.far*E*fact L
    let S := chartScale b z N D E M L
    let k := z.rank
    let β := budget D T z.lifts k (TerminalAmountReserve.level s x t B)
    let J := fact z.far*jets s x t B I M L
    let Y := E*allUnits z (column M L) z.far (var 0)
    (Γ ⊢[PRAAx] le n (pairs z.lifts (auxiliaryRank x))) →
    (Γ ⊢[PRAAx] le j (pairs z.lifts (auxiliaryRank x))) →
    (indexed Γ z.lifts ⊢[PRAAx] parts.tests S cost rows T z.placeCount z.lifts z.base z.far
      (auxiliaryRank x) β (quo k two) J Y v) →
    (Γ ⊢[PRAAx] scalarFactors U.L.factor cost z.lifts U.u D (var 0)) →
    (Γ ⊢[PRAAx] integralFactors U.L.factor z.lifts U.u N) →
    (Γ ⊢[PRAAx] nonzero g ⋏ nonzero v₀ ⋏ chartFees s t B I v N M L b (ZT.ofNat zero) (ZT.ofNat zero)) := by
  intro x p z D v h Q extra N c M L W R A g v₀ f b E T S k β J Y hn hj lifted factors tail
  have high : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) large)
  have hB : Γ ⊢[PRAAx] le one B := le_trans (Common.one_le_succ _) funded
  have hd := (exact_scale s x t B sources.andE₁ sources.andE₂ high hB).andE₁
  have first := slot_inputs_at s x t B p E M L n q₁ q₂ N b U.ratios
    sources.andE₁ sources.andE₂ high hB hq hp qwin pwin hn
  have second := slot_inputs_at s x t B p E M L j q₁ q₂ N b U.ratios
    sources.andE₁ sources.andE₂ high hB hq hp qwin pwin hj
  let aux := W.ratios.auxiliary j
  have pay := chart_transfer_meshes s t B I Q r v b A W R j aux sources high hv funded
  have square := aux.under_multiplier (A := R) (n := j) hd second.andE₂.andE₁
  have base := W.ratios.real (A := R) (k := n) hd first.andE₂.andE₁
  have vol := RationalChainVolume.under_multiplier v hd base factors
  refine .andI square.andE₁.andE₁ (.andI vol.andE₁.andE₁ ?_)
  let O := ZT.ofNat (zero : PTm 1)
  exact chart_fees_of_local_bounds s t B I Q r v b (columnArch s t B r O O O) A W R j aux
    left right sources large div hB bounds (.andI (le_refl _) (le_refl _))
    first.andE₁ lifted first.andE₂.andE₁ first.andE₂.andE₂ factors tail
    (normColumn_bounds (A.table z v) v₀ h a.degree N he) pay.andE₂
    second.andE₁ second.andE₂.andE₁ second.andE₂.andE₂
    (normColumn_bounds (squareRow R j) g h a.degree N he) pay.andE₁

#print axioms chart_fees_of_multipliers

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
