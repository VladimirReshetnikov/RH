import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryFramedLift
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQuerySignedModels
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantChartColumn
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleColumn

/-! # The determinant height on the ordinary translated basis

The observation grid is free once the fixed tables and rates are known.
The price for the column and the two signed rows is fixed by the powered
determinant on those tables, at the field discriminant of the query.
-/

set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 44000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open RationalPrimeValuation (nonzero)
open RationalScalarPowerGaussianEmbedding renaming power → scalarPower
open RationalSupMetric (denominatorOf)
open SpreadRamifiedIndex (OrbitWitness)
open TerminalDeterminantProduct (valuationClearing valuationRow principalPrice columnArch
  columnPrice chartFees chart_of_column chartHeightTest)
open TerminalLatticeSample (Margins sampleColumn of_sample_column)
open TerminalRateClearing (denominator exact_scale)
open TerminalSourceCredit (count)

variable {M : PRAModel} {x : M.V}

def columnObservations (q : Request) (w : OrbitWitness) (J : LiftRows) (C γ V : ZT 1)
    (m : Margins) (u : PTm 1) :=
  let s := q.movingInputs
  let t := movingOrder q.tailOrder
  let I := fieldDiscriminant s
  let r := w.selectedRank s t I
  let frame := (w.withBasis s t I).frame
  let f := orbitLiftInput q w J
  let a := f.chart r
  let h := a.clearing
  let Q := scalarPower (f.field.q r) f.power
  let z := principalData q q.tailOrder w.M
  let extra := succ (denominatorOf Q)
  let c := principalPrice s t w.M I (valuationClearing z h) h r (valuationRow z Q h r) extra
  let D := denominator s cutoffCoordinate t w.M
  let b := columnArch s t w.M r C γ V
  sampleColumn frame.trace frame.cut r D b m u ⋏
    columnPrice s t w.M I c.mesh c.horizon C ⋏
    chartFees s t w.M I w.frame.trace.columns (count z+extra) c.mesh c.horizon a γ V

theorem height_of_column_observations (q : Request) (w : OrbitWitness) (J : LiftRows)
    (C γ V : ZT 1) (m : Margins) (u : PTm 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : q.supplyGuard q.tailOrder ∈ theory M x)
    (ranks : liftRanks q w ∈ theory M x)
    (obs : columnObservations q w J C γ V m u ∈ theory M x) :
    let s := q.movingInputs
    let t := movingOrder q.tailOrder
    let I := fieldDiscriminant s
    let r := w.selectedRank s t I
    let f := orbitLiftInput q w J
    let Q := scalarPower (f.field.q r) f.power
    (nonzero Q ⋏ chartHeightTest s t w.M I Q r w.frame.trace.columns (f.chart r)) ∈ theory M x := by
  intro s t I r f Q
  let frame := (w.withBasis s t I).frame
  let D := denominator s cutoffCoordinate t w.M
  let b := columnArch s t w.M r C γ V
  have src := of_derivation (ipra_uses [guard]) (q.supply_sources q.tailOrder)
  have disc := of_derivation (ipra_uses [guard]) (field_of_supply q q.tailOrder hN)
  ipra_derive [src,disc,guard,ranks,obs]
  dsimp only [liftRanks] at ranks
  ipra_rcases ranks as ⟨hB,_,hr,rv,_,hp,_⟩
  have large := guard.andE₂.andE₂
  have places := le_trans (le_add_right (cutoffWithPlaces s t) _) (le_trans (le_add_right _ _) large)
  have hD := (exact_scale s cutoffCoordinate t w.M src.andE₁ src.andE₂ places hB).andE₁
  have fixed := of_sample_column frame.trace frame.cut r D b m u rv hD obs.andE₁
  exact chart_of_column s t w.M I r f C γ V (query_modulus q) (query_right_modulus q) src
    large guard.andE₂.andE₁ hB hr (.andI disc.andE₁ disc.andE₂.andE₁) (le_trans hr rv)
    obs.andE₁.andE₁.andE₁ hp fixed.andE₁ fixed.andE₂ obs.andE₂.andE₁ obs.andE₂.andE₂

#print axioms height_of_column_observations

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
