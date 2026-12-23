import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantChartColumn
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantChartMesh
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeAlgebraic

/-! # Algebraic Hecke values on the principal determinant mesh

Two lists of cleared slot evaluations give the local comparisons. The
same pair of level primes supplies integer scalar corrections on both
lists. Only the compression energy and tail are needed for the lift.
-/

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 44000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Analysis.RationalSupMetric (denominatorOf)
open LeanProofs.IPRA.Analysis.RationalPrimeValuation (nonzero)
open LeanProofs.IPRA.Analysis.RationalScalarPowerGaussianEmbedding renaming power → scalarPower
open SignedPrimeHeight (LiftComparison indexed)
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
open TerminalCorrectedProducer (Input)
open TerminalGainCofinalSource (data)
open TerminalGainWeight (column)
open TerminalLocalHeight (Chart)
open TerminalOriginalGainTranspose (allUnits)
open TerminalRateAccount (rates)
open TerminalRateClearing (denominator)
open TerminalRateDirection (jets)
open TerminalRateExactFees (Arch)
open TerminalRateHeckeBudget (HeckeSlots Parts ProductData algebraicFamily budget gammaRow
  pairs slot_inputs_at volumeRow)
open TerminalSourceCredit (count)

variable {Γ : List (Fm PTm 1)}

/-- The requested outer precision uses the list lengths and the full
target dimension, before choosing a rank or completing the basis. -/
def slotMeshBudget (v q₁ q₂ n j : PTm 1) (U : LiftComparison) :=
  let W := U.withOrders q₁ q₂
  chartMeshBudget v n W j (W.ratios.auxiliary j)

theorem chart_fees_of_slots (s : Inputs) (t B I Q r v : PTm 1) (a : Chart) (b : Arch)
    (U : LiftComparison) (Z : PTm 2) (u w : ZB) (F G : HeckeSlots) (parts : Parts)
    (cost rows : ZB) (q₁ q₂ : PTm 1)
    (left : s.leftModulus = num 18480) (right : s.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (bounds : Γ ⊢[PRAAx] le one I ⋏ le I (TerminalRateSelected.limit s cutoffCoordinate))
    (hv : Γ ⊢[PRAAx] le one v)
    (hq : Γ ⊢[PRAAx] le two q₁) (hp : Γ ⊢[PRAAx] le two q₂)
    (qwin : Γ ⊢[PRAAx] le q₁ (pw (cofinalBase s cutoffCoordinate t) (num 11)))
    (pwin : Γ ⊢[PRAAx] le q₂ (pw (cofinalBase s cutoffCoordinate t) (num 11)))
    (funded : Γ ⊢[PRAAx] le (slotMeshBudget v q₁ q₂ F.count G.count U) B)
    (norm : Γ ⊢[PRAAx] zle b.volume (ZT.ofNat zero) ⋏ zle b.gamma (ZT.ofNat zero)) :
    let x := cutoffCoordinate
    let p := TerminalGainArchCofinal.level s x t I
    let z := data s x t B p
    let D := denominator s x t B
    let h := a.clearing
    let extra := succ (denominatorOf Q)
    let N := count z+extra
    let c := principalPrice s t B I (valuationClearing z h) h r (valuationRow z Q h r) extra
    let M := c.mesh
    let L := c.horizon
    let E := levelPower (fullCount s.leftModulus x)
    let T := fact z.far*E*fact L
    let V := chartScale a z N D E M L
    let k := z.rank
    let β := budget D T z.lifts k (TerminalAmountReserve.level s x t B)
    let J := fact z.far*jets s x t B I M L
    let P := E*allUnits z (column M L) z.far (var 0)
    (Γ ⊢[PRAAx] le F.count (pairs z.lifts (auxiliaryRank x))) →
    (Γ ⊢[PRAAx] le G.count (pairs z.lifts (auxiliaryRank x))) →
    (indexed Γ z.lifts ⊢[PRAAx] parts.tests V cost rows T z.placeCount z.lifts z.base z.far
      (auxiliaryRank x) β (quo k two) J P v) →
    (Γ ⊢[PRAAx] U.L.energies Z u w cost z.lifts U.u D (var 0)) →
    (Γ ⊢[PRAAx] U.L.tailTests z.lifts U.u N) →
    (Γ ⊢[PRAAx] U.matrices (volumeRow a) rows v z.lifts h N
      (F.evaluation.chainSlots F.action F.exponents F.values U.X U.Y q₁ q₂ z.lifts F.count h)) →
    (Γ ⊢[PRAAx] G.evaluation.squareSlots G.action G.exponents (gammaRow a) G.values
      q₁ q₂ G.count h N) →
    (Γ ⊢[PRAAx] chartFees s t B I v N M L a b.gamma b.volume) := by
  intro x p z D h extra N c M L E T V k β J P fsize gsize lifted energy tail places square
  have high : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) large)
  have hB : Γ ⊢[PRAAx] le one B := le_trans (Common.one_le_succ _) funded
  let W := U.withOrders q₁ q₂
  let g := W.ratios.auxiliary G.count
  let R := algebraicFamily s x t B a
  let A : ProductData := ⟨R,F.count,parts,cost,rows⟩
  have pay := chart_transfer_meshes s t B I Q r v a A W R G.count g sources high hv funded
  have first := slot_inputs_at s x t B p E M L F.count q₁ q₂ N a U.ratios
    sources.andE₁ sources.andE₂ high hB hq hp qwin pwin fsize
  have second := slot_inputs_at s x t B p E M L G.count q₁ q₂ N a U.ratios
    sources.andE₁ sources.andE₂ high hB hq hp qwin pwin gsize
  have chain := U.chain_of_slots (K := D) (J := monus (farCutoff s x t) two)
    F.evaluation F.action F.exponents first.andE₂.andE₁ places
  have aux := G.evaluation.local_of_slots G.action G.exponents U.ratios D
    (monus (farCutoff s x t) two) hq hp square
  exact chart_fees_of_comparisons s t B I Q r v a b A W Z u w R G.count g left right sources large
    div hB bounds norm first.andE₁ lifted first.andE₂.andE₁ first.andE₂.andE₂ energy tail chain
    pay.andE₂ second.andE₁ second.andE₂.andE₁ second.andE₂.andE₂ aux pay.andE₁

/-- Apply the algebraic comparisons and the projected-column estimate to
the same power of the same Gram norm. -/
theorem chart_of_slots (s : Inputs) (t B I r : PTm 1) (f : Input) (C γ V : ZT 1)
    (U : LiftComparison) (Z : PTm 2) (u w : ZB) (F G : HeckeSlots) (parts : Parts)
    (cost rows : ZB) (q₁ q₂ : PTm 1)
    (left : s.leftModulus = num 18480) (right : s.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (hr : Γ ⊢[PRAAx] le one r)
    (bounds : Γ ⊢[PRAAx] le one I ⋏ le I (TerminalRateSelected.limit s cutoffCoordinate))
    (hv : Γ ⊢[PRAAx] le one f.field.columnCount)
    (hm : Γ ⊢[PRAAx] le one f.field.degree) (hp : Γ ⊢[PRAAx] le one f.power)
    (nz : Γ ⊢[PRAAx] nonzero (f.field.q r))
    (hq₁ : Γ ⊢[PRAAx] le two q₁) (hq₂ : Γ ⊢[PRAAx] le two q₂)
    (win₁ : Γ ⊢[PRAAx] le q₁ (pw (cofinalBase s cutoffCoordinate t) (num 11)))
    (win₂ : Γ ⊢[PRAAx] le q₂ (pw (cofinalBase s cutoffCoordinate t) (num 11)))
    (funded : Γ ⊢[PRAAx] le (slotMeshBudget f.field.columnCount q₁ q₂ F.count G.count U) B)
    (norm : Γ ⊢[PRAAx] zle V (ZT.ofNat zero) ⋏ zle γ (ZT.ofNat zero)) :
    let x := cutoffCoordinate
    let z := data s x t B (TerminalGainArchCofinal.level s x t I)
    let D := denominator s x t B
    let v := f.field.columnCount
    let a := f.chart r
    let h := a.clearing
    let Q := scalarPower (f.field.q r) f.power
    let extra := succ (denominatorOf Q)
    let N := count z+extra
    let c := principalPrice s t B I (valuationClearing z h) h r (valuationRow z Q h r) extra
    let M := c.mesh
    let L := c.horizon
    let b := columnArch s t B r C γ V
    let E := levelPower (fullCount s.leftModulus x)
    let T := fact z.far*E*fact L
    let S := chartScale a z N D E M L
    let k := z.rank
    let β := budget D T z.lifts k (TerminalAmountReserve.level s x t B)
    let J := fact z.far*jets s x t B I M L
    let P := E*allUnits z (column M L) z.far (var 0)
    (Γ ⊢[PRAAx] f.field.norms r (rates b D v)) →
    (Γ ⊢[PRAAx] columnPrice s t B I M L C) →
    (Γ ⊢[PRAAx] le F.count (pairs z.lifts (auxiliaryRank x))) →
    (Γ ⊢[PRAAx] le G.count (pairs z.lifts (auxiliaryRank x))) →
    (indexed Γ z.lifts ⊢[PRAAx] parts.tests S cost rows T z.placeCount z.lifts z.base z.far
      (auxiliaryRank x) β (quo k two) J P v) →
    (Γ ⊢[PRAAx] U.L.energies Z u w cost z.lifts U.u D (var 0)) →
    (Γ ⊢[PRAAx] U.L.tailTests z.lifts U.u N) →
    (Γ ⊢[PRAAx] U.matrices (volumeRow a) rows v z.lifts h N
      (F.evaluation.chainSlots F.action F.exponents F.values U.X U.Y q₁ q₂ z.lifts F.count h)) →
    (Γ ⊢[PRAAx] G.evaluation.squareSlots G.action G.exponents (gammaRow a) G.values
      q₁ q₂ G.count h N) →
    (Γ ⊢[PRAAx] nonzero Q ⋏ chartHeightTest s t B I Q r v a) := by
  intro x z D v a h Q extra N c M L b E T S k β J P norms col fsize gsize lifted energy tail
    places square
  have hB : Γ ⊢[PRAAx] le one B := le_trans (Common.one_le_succ _) funded
  have fees := chart_fees_of_slots s t B I Q r v a b U Z u w F G parts cost rows q₁ q₂ left right
    sources large div bounds hv hq₁ hq₂ win₁ win₂ funded norm fsize gsize lifted energy tail places square
  exact chart_of_column s t B I r f C γ V left right sources large div hB hr bounds hv hm hp nz
    norms col fees

#print axioms chart_fees_of_slots
#print axioms chart_of_slots

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
