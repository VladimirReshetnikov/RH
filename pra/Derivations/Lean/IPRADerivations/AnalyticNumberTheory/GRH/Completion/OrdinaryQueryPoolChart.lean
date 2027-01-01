import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPoolNorms
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDirectHeightReserve

/-! # Height of the powered determinant of the two polynomial tables

The observed and fixed determinants agree at the mesh set by the fixed
one. The guard supplies the field, rank and clock conditions. The six
dyadic bounds cover the short columns at their actual multiplicity. -/

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 108000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable.PoolPlan

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.RationalDoubleCoset (codeRows codeIndex)
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory of_derivation)
open LeanProofs.IPRA.Foundations.GeneratedModels.FirstCover (Occupied)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open OrdinaryMovingTrace (Frame rankCount)
open RationalPrimeValuation (nonzero)
open TerminalDeterminantProduct (chartFees chartHeightTest chart_of_observed directRoom observed_short_of_caps)
open TerminalLatticeSource (integers)

variable {M : PRAModel} {z : M.V} (a : PoolPlan) (q : Request) (b : PTm 1)

def sizes :=
  let d := a.rows q b
  let h := a.heights q b
  let cap := pw two (directRoom q.movingInputs (movingOrder q.tailOrder) (succ a.grid))
  le d.rows cap ⋏ le d.classes cap ⋏ le d.coordinates cap ⋏ le d.group cap ⋏
    le h.entries cap ⋏ le h.filling cap

def fees :=
  let S := q.movingInputs
  let c := a.fee q b
  let J := (a.input q b).chart (a.rank q b)
  chartFees S (movingOrder q.tailOrder) (succ a.grid) (fieldDiscriminant S) (a.rows q b).columns
    (a.extent q b) c.mesh c.horizon J (ZT.ofNat zero) (ZT.ofNat zero)

def live := nonzero ((a.input q b).field.q (a.rank q b))

def heightTest :=
  let S := q.movingInputs
  let r := a.rank q b
  nonzero (a.value q b) ⋏ chartHeightTest S (movingOrder q.tailOrder) (succ a.grid)
    (fieldDiscriminant S) (a.value q b) r (a.rows q b).columns ((a.input q b).chart r)

theorem height_of_samples (extra refinement : PTm 1) (f : Frame)
    (gen : Generated M z) (hx : dominatesAt M z (var 0))
    (occupied : Occupied M z (rankComparison codeRows codeIndex)
      (inst1 (rankCount cutoffCoordinate) (var 0)) b (var 0))
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : q.supplyGuard q.tailOrder ∈ theory M z)
    (int : integers a.polynomial (succ a.degreeIndex) ∈ theory M z)
    (valid : TerminalEulerRank.test a.polynomial (succ a.degreeIndex) ∈ theory M z)
    (hs : le one a.support ∈ theory M z)
    (l : a.test q b extra refinement M z f a.left)
    (u : a.test q b extra refinement M z f a.right)
    (bounds : a.sizes q b ∈ theory M z) (cost : a.fees q b ∈ theory M z)
    (nz : a.live q b ∈ theory M z) : a.heightTest q b ∈ theory M z := by
  let S := q.movingInputs
  let t := movingOrder q.tailOrder
  let B := succ a.grid
  let D := fieldDiscriminant S
  let g := a.sampled q b extra refinement
  let r := a.rank q b
  have get : ∀ {φ : Fm PTm 1}, ([q.supplyGuard q.tailOrder] ⊢[PRAAx] φ) → φ ∈ theory M z :=
    fun {_} h => of_derivation (ipra_uses [guard]) h
  have supply : [q.supplyGuard q.tailOrder] ⊢[PRAAx] q.supplyGuard q.tailOrder := Prf.hyp0
  have disc := field_of_supply q q.tailOrder hN
  have ranks := (framed_lift_ranks q a.grid a.powerIndex a.degreeIndex zero (a.profile q b) hN).andE₁
  have hr := get ranks.andE₂.andE₂.andE₁
  have rv := get ranks.andE₂.andE₂.andE₂.andE₁
  have eq := a.observed_value q b extra refinement hx int valid rv
  have norm := a.observed_bounds q b extra refinement f gen hx occupied hN guard int valid hs l u
  have src := get (q.supply_sources q.tailOrder)
  have large := get supply.andE₂.andE₂
  have div := get supply.andE₂.andE₁
  have field := get (.andI disc.andE₁ disc.andE₂.andE₁)
  ipra_derive [src,large,div,field,hr,rv,eq,norm,bounds,cost,nz]
  have right := query_right_modulus q
  refine chart_of_observed S t B D r (a.input q b) g (a.budget q b) rfl rfl
    (query_modulus q) right src large div (Common.one_le_succ a.grid) hr field (le_trans hr rv)
    (Common.one_le_succ _) (Common.one_le_succ _) nz eq ?_ norm cost
  unfold sizes at bounds
  ipra_rcases bounds as ⟨rows,classes,coords,group,entries,filling⟩
  exact observed_short_of_caps S t B (g.auxiliary r) (a.rows q b) (a.heights q b)
    right src (le_trans (le_add_right _ _) (le_trans (le_add_right _ _) large)) (Common.one_le_succ a.grid)
    rows classes coords group entries filling

#print axioms height_of_samples

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable.PoolPlan
