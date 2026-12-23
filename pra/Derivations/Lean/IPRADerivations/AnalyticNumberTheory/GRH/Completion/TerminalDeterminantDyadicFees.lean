import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalScalarLiftFactors
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalDyadicRounding
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantMultiplierFees
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeResidualRows
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeAllIndices
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeScalarCharges

/-! # Two determinant fees from dyadic upper bounds on the lift factors

Use all ordered pairs for both scalar corrections. For each lift,
round a positive rational bound upwards and charge the rounding to
the real allowance in the two constant families. These also supply
the target dimension times the far cutoff in the comparison, after
subtracting the three remaining families. -/

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 44000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis
open Products (fact)
open RationalDyadicRounding (integral_factors price_factors)
open RationalGaussianEmbedding (scalarOne)
open RationalLiftCompression (Lift)
open RationalLogarithmRate (under)
open RationalPrimeValuation (nonzero)
open RationalScalarPowerGaussianEmbedding renaming power → scalarPower
open RationalSupMetric (denominatorOf denominatorOf_positive)
open SignedPrimeHeight (LiftComparison ScalarLevel Scale allIndices atIndex balancedBudget
  dyadicFamily indexed of_allIndices row squareRow)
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
open TerminalJoinNearBound (far_cutoff_and_base)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalOriginalGainTranspose (allUnits)
open TerminalRateClearing (denominator exact_scale)
open TerminalRateDirection (jets)
open TerminalRateHeckeBudget (ProductData ResidualRows budget pairs)
open TerminalSourceCredit (count)

variable {Γ : List (Fm PTm 1)}

structure DyadicLift where
  top : PTm 2
  bottom : PTm 2
  u : PTm 1
  cost : ZB
  rows : ZB
  residual : ResidualRows

namespace DyadicLift

variable (F : DyadicLift)

def comparison : LiftComparison :=
  let X : ScalarLevel := ⟨one,scalarOne,scalarOne,zero⟩
  X.comparison (Lift.scalar (RationalDyadicRounding.scalar F.top F.bottom)) F.u

def prices (m D : PTm 1) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    under (inst2 F.top (var 0) (Syn.shift F.u)) (inst2 F.bottom (var 0) (Syn.shift F.u))
      (Syn.shift D) (F.cost.val (var 0) (var 1)-ZT.ofNat (Syn.shift D)))

def terms (z : SourceData) (S : Scale) (v : PTm 1) :=
  let n := quo z.rank two
  F.residual.balancedParts S F.cost F.rows z.far n v

def tests (z : SourceData) (S : Scale) (β J Y v : PTm 1) :=
  let n := quo z.rank two
  let r := auxiliaryRank cutoffCoordinate
  let h := ResidualRows.comparisonPrice S z.placeCount z.lifts z.base r β v
  let A := F.residual
  allIndices z.lifts (A.tests S.index (atIndex n) (atIndex β) (atIndex J) (atIndex Y) ⋏
    balancedBudget S.index (A.adjusted S F.cost z.far n v)
      (row F.rows one) (A.primeSum (atIndex n)) (atIndex v) h)

theorem parts (z : SourceData) (S : Scale) (β J Y v : PTm 1)
    (hv : Γ ⊢[PRAAx] le one v) (hf : Γ ⊢[PRAAx] le one z.far)
    (h : Γ ⊢[PRAAx] F.tests z S β J Y v) :
    indexed Γ z.lifts ⊢[PRAAx] (F.terms z S v).tests S F.cost F.rows (S.U*S.F)
      z.placeCount z.lifts z.base z.far (auxiliaryRank cutoffCoordinate) β (quo z.rank two) J Y v := by
  have indexedTests := of_allIndices h
  exact F.residual.parts_of_balance S F.cost F.rows z.placeCount z.lifts z.base z.far
    (auxiliaryRank cutoffCoordinate) β (quo z.rank two) J Y v hv hf
    indexedTests.andE₁ indexedTests.andE₂

end DyadicLift

theorem chart_fees_of_dyadic (s : Inputs) (t B I P τ d r X : PTm 1)
    (a : Data 1) (basis : PTm 2) (F : DyadicLift) (q₁ q₂ : PTm 1)
    (left : s.leftModulus = num 18480) (right : s.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (bounds : Γ ⊢[PRAAx] le one I ⋏ le I (TerminalRateSelected.limit s cutoffCoordinate))
    (hv : Γ ⊢[PRAAx] le one a.columnCount) (he : Γ ⊢[PRAAx] le one a.degree)
    (hq : Γ ⊢[PRAAx] le two q₁) (hp : Γ ⊢[PRAAx] le two q₂)
    (qwin : Γ ⊢[PRAAx] le q₁ (pw (cofinalBase s cutoffCoordinate t) (num 11)))
    (pwin : Γ ⊢[PRAAx] le q₂ (pw (cofinalBase s cutoffCoordinate t) (num 11))) :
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
    let j := pairs z.lifts (auxiliaryRank x)
    let W := F.comparison.withOrders q₁ q₂
    let E := levelPower (fullCount s.leftModulus x)
    let S : Scale := ⟨D,fact z.far*E,fact L,h,N,column M L⟩
    let R := dyadicFamily D (monus (farCutoff s x t) two) h
    let A : ProductData := ⟨R,j,F.terms z S v,F.cost,F.rows⟩
    let g := (W.ratios.auxiliary j).multiplier j
    let v₀ := (W.correction j).q v z.lifts
    let f := multiplierInput z P τ d a (squareRow R j) (A.table z v) g v₀ basis
    let β := budget D (S.U*S.F) z.lifts z.rank (TerminalAmountReserve.level s x t B)
    let J := fact z.far*jets s x t B I M L
    let Y := E*allUnits z (column M L) z.far (var 0)
    (Γ ⊢[PRAAx] le (slotMeshBudget v q₁ q₂ j j F.comparison) B) →
    (Γ ⊢[PRAAx] F.prices z.lifts D) →
    (Γ ⊢[PRAAx] F.tests z S β J Y v) →
    (Γ ⊢[PRAAx] nonzero g ⋏ nonzero v₀ ⋏
      chartFees s t B I v N M L (f.chart r) (ZT.ofNat zero) (ZT.ofNat zero)) := by
  intro x p z D v h Q extra N c M L j W E S R A g v₀ f β J Y funded prices tests
  have high : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) large)
  have hB : Γ ⊢[PRAAx] le one B := le_trans (Common.one_le_succ _) funded
  have hd := (exact_scale s x t B sources.andE₁ sources.andE₂ high hB).andE₁
  have hf := (far_cutoff_and_base s x t B sources.andE₁ sources.andE₂ high hB).andE₁
  have hn : Γ ⊢[PRAAx] lt two N := by
    have hc : Γ ⊢[PRAAx] le one (count z) := Common.one_le_succ _
    have hq' : Γ ⊢[PRAAx] le one (denominatorOf Q) := denominatorOf_positive _
    change Γ ⊢[PRAAx] le (succ two) (count z + succ (denominatorOf Q))
    exact le_congr (by ipra_ring) (.eqRefl _) (add_le_add₂ hc (Common.succ_le_succ hq'))
  exact chart_fees_of_multipliers s t B I P τ d r X a basis F.comparison (F.terms z S v)
    F.cost F.rows q₁ q₂ j j left right sources large div bounds hv he hq hp qwin pwin funded
    (le_refl _) (le_refl _) (F.parts z S β J Y v hv hf tests)
    (Lift.scalarFactors_of_scalar (price_factors F.top F.bottom z.lifts F.u (var 0) F.cost hd prices))
    (Lift.integralFactors_of_scalar (integral_factors F.top F.bottom z.lifts F.u hn))

#print axioms DyadicLift.parts
#print axioms chart_fees_of_dyadic

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
