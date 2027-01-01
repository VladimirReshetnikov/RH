import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryEdgeLibrary

/-! # Seed and edge tests on the ordinary sample mesh

Read the actual observation at a support index. Its path has the
fixed diagram dimensions, so the local tests can be made against
the same list of polynomial matrices for every generator label. -/

set_option autoImplicit false
set_option maxHeartbeats 7600000
set_option maxRecDepth 120000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable.PoolPlan

open_ipra
open LeanProofs.IPRA.Analysis.RationalMonicMatrixTerms (paths_length)
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory of_derivation)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Foundations.Table (cell)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open OrdinaryMovingTrace (Frame)
open PrimeRemainderAdmissibleRanks (nearRank)
open PrincipalSlots (groupSize)
open TerminalLatticeSample (limit)
open TerminalLatticeSource (observed)
open TerminalLiftBranchCost (path_width_end path_width_read sourceRows)
open TerminalRateBudget (scale)

variable {M : PRAModel} {z : M.V} (a : PoolPlan) (q : Request) (b J extra refinement : PTm 1)
    (f : Frame) (y : PoolSide) (G V : PTm 1)

def edgeInputs (M : PRAModel) (z : M.V)
    (check : TerminalLiftKernel.Program → PTm 1 → PTm 1 → PTm 1 → PTm 1 → PTm 1 → Prop) :=
  let S := q.movingInputs
  let t := movingOrder q.tailOrder
  let D := fieldDiscriminant S
  let F := a.polynomial
  let μ := a.mesh q b extra refinement
  let T := a.requested q b extra
  let c := a.fee q b
  let d₀ := a.rows q b
  let w := framedOrbit q a.grid a.powerIndex a.degreeIndex zero
    {d₀ with generator := observed F d₀.degree μ}
  let d := w.frame.trace
  let x : PTm 1 := var 0
  let r := a.rank q b
  let v := monus d.columns r
  let X := y.fromEdges q b f F d.degree
  let R := (X.fromPaths q b f d.degree).fromSums q d.coordinates d.degree
  let A := ((R.withScalar q F J d.degree).table d r F μ).packets x d r
  let P := framed (y.program w S t (succ a.grid) D c.mesh c.horizon) f x b
  (∀ j, lt j r ∈ theory M z → lt (entry G j) (groupSize x) ∈ theory M z) ∧
  le (d.support*(two*limit F d.degree y.weights)) (pw two (a.charge q b).Y) ∈ theory M z ∧
  ∀ i, lt i d.degree ∈ theory M z → ∀ j, lt j r ∈ theory M z → ∀ h, lt h (rowCount b x) ∈ theory M z →
    ∀ τ, lt τ (groupSize x) ∈ theory M z → ∀ l, lt l d.support ∈ theory M z →
      let o := sourceInput S t (succ a.grid) D c.mesh c.horizon v d A T (cell A h j) i j h τ l
      let index := responseClass b x b G h j τ
      let k := entry (entry (entry V j) index) l
      lt index (liftCount b x) ∈ theory M z →
      lt k (length y.values) ∈ theory M z ∧
      ∀ u, lt u (pathCount f b) ∈ theory M z →
        check P.program o i j k u

def edgeTest (M : PRAModel) (z : M.V) :=
  a.edgeInputs q b J extra refinement f y G V M z fun P o i _ k u =>
    P.edgeChecks o u a.polynomial (succ a.degreeIndex) (widths q) (nearRank cutoffCoordinate)
      y.values k (a.edgePrecision q b f y) (a.mesh q b extra refinement) i M z

theorem paths_of_edges
    (gen : Generated M z) (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : q.supplyGuard q.tailOrder ∈ theory M z)
    (rank : TerminalEulerRank.test a.polynomial (succ a.degreeIndex) ∈ theory M z)
    (fine : le (a.edgeCost q b f y) refinement ∈ theory M z)
    (checks : a.edgeTest q b J extra refinement f y G V M z) :
    a.pathTest q b J extra refinement M z f (y.fromEdges q b f a.polynomial (succ a.degreeIndex)) G V := by
  obtain ⟨shifts,paid,near⟩ := checks
  refine ⟨shifts,paid,?_⟩
  intro i hi j hj h hh τ hτ l hl o index k low
  obtain ⟨hk,steps⟩ := near i hi j hj h hh τ hτ l hl low
  let F := a.polynomial
  let m := succ a.degreeIndex
  let x := cutoffCoordinate
  let n := nearRank x
  constructor
  · ipra_derive [hk]
    exact le_congr (.eqRefl _) (paths_length F m (widths q) n y.values (pathCount f b)).eqSymm hk
  intro u hu
  let S := q.movingInputs
  let t := movingOrder q.tailOrder
  let D := fieldDiscriminant S
  let μ := a.mesh q b extra refinement
  let T := a.requested q b extra
  let c := a.fee q b
  let d₀ := a.rows q b
  let d' := {d₀ with generator := observed F d₀.degree μ}
  let w := framedOrbit q a.grid a.powerIndex a.degreeIndex zero d'
  let d := w.frame.trace
  let r := a.rank q b
  let v := monus d.columns r
  let X := y.fromEdges q b f F m
  let R := (X.fromPaths q b f m).fromSums q d.coordinates m
  let A := ((R.withScalar q F J m).table d r F μ).packets (var 0) d r
  let P := framed (y.program w S t (succ a.grid) D c.mesh c.horizon) f (var 0) b
  let p := a.charge q b
  have mesh : le (a.edgeCost q b f y) μ ∈ theory M z :=
    ipra_fact [fine] => le_trans fine (le_add_left _ _)
  have src := q.supply_sources q.tailOrder
  have big := q.supply_large q.tailOrder
  have hw := (framed_source q a.grid a.powerIndex a.degreeIndex zero d' hN).andE₁
  have get : ∀ {φ : Fm PTm 1}, ([q.supplyGuard q.tailOrder] ⊢[PRAAx] φ) → φ ∈ theory M z :=
    fun {_} h => of_derivation (ipra_uses [guard]) h
  have last := get (path_width_end S x t src.andE₁ (modulus_six q) big)
  refine P.program.path_at_address o u F m (widths q) n y.values (pathCount f b) k (a.edgePrecision q b f y)
    μ i (sourceRows S x t) gen (a.edgePrecision_pos q b f y guard) rank mesh hi hk hu ?_ last (steps u hu)
  intro e he
  ipra_derive [src := get src,big := get big,six := get (modulus_six q),hw := get hw,he]
  exact path_width_read S x t src.andE₁ six big (succ a.grid) D c.mesh c.horizon
    w.sourceWidth τ l (scale p.H v) (p.E*p.F) i j h (cell A h j) d A T e hw he

#print axioms paths_of_edges

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable.PoolPlan
