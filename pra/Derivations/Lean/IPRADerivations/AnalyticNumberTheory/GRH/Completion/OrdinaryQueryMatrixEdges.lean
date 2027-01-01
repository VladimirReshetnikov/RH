import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryEdgeSeeds

/-! # The ordinary edge tests with computed initial columns

An address records the output column that uses it. Checking this
label and the matrices on each edge suffices for the entire path.
The column and copy selectors give the initial comparison exactly. -/

set_option autoImplicit false
set_option maxHeartbeats 7800000
set_option maxRecDepth 125000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable.PoolPlan

open_ipra
open LeanProofs.IPRA.Analysis.RationalConstantEvaluation (subst_evaluated)
open LeanProofs.IPRA.Analysis.RationalMonicMatrixTerms (loopPrecision loopPrecision_pos)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.Table (cell)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open OrdinaryMovingTrace (Frame)
open PrimeRemainderAdmissibleRanks (nearRank)
open TerminalLatticeSample.Pairing (root)
open TerminalLatticeSource (observed radius)
open TerminalLiftBranchCost (path_width_start)
open TerminalLiftResidual (subst_close)

variable {M : PRAModel} {z : M.V} (a : PoolPlan) (q : Request) (b J extra refinement : PTm 1)
    (f : Frame) (y : PoolSide) (G V : PTm 1)

def fromMatrices : PoolPlan :=
  let w := a.initial q b
  {a with left := a.left.fromMatrices q b f w, right := a.right.fromMatrices q b f w}

def matrixTest (M : PRAModel) (z : M.V) :=
  let Y := y.fromMatrices q b f (a.initial q b)
  a.edgeInputs q b J extra refinement f Y G V M z fun P o i j k u =>
    (fstT (entry y.values k) ≐ j) ∈ theory M z ∧
    P.matrixChecks o u a.polynomial (succ a.degreeIndex) (widths q) (nearRank cutoffCoordinate)
      Y.values k (a.edgePrecision q b f Y) (a.mesh q b extra refinement) i M z

theorem edges_of_matrices (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : q.supplyGuard q.tailOrder ∈ theory M z)
    (checks : a.matrixTest q b J extra refinement f y G V M z) :
    a.edgeTest q b J extra refinement f (y.fromMatrices q b f (a.initial q b)) G V M z := by
  obtain ⟨shifts,paid,near⟩ := checks
  refine ⟨shifts,paid,?_⟩
  intro i hi j hj h hh τ hτ l hl o index k low
  obtain ⟨hk,steps⟩ := near i hi j hj h hh τ hτ l hl low
  refine ⟨hk,?_⟩
  intro u hu
  obtain ⟨label,matrices⟩ := steps u hu
  refine ⟨?_,matrices⟩
  let S := q.movingInputs
  let t := movingOrder q.tailOrder
  let F := a.polynomial
  let m := succ a.degreeIndex
  let μ := a.mesh q b extra refinement
  let T := a.requested q b extra
  let c := a.fee q b
  let d₀ := a.rows q b
  let d' := {d₀ with generator := observed F m μ}
  let w := framedOrbit q a.grid a.powerIndex a.degreeIndex zero d'
  let d := w.frame.trace
  let Y := y.fromMatrices q b f w
  let X := Y.fromEdges q b f F m
  let R := (X.fromPaths q b f m).fromSums q d.coordinates m
  let r := a.rank q b
  let A := ((R.withScalar q F J m).table d r F μ).packets (var 0) d r
  let E := a.edgePrecision q b f Y
  let data := entry (entry Y.values k) u
  let Q := loopPrecision F m (widths q) (fstT data) (sndT data) (radius F m) (nearRank cutoffCoordinate) E zero
  have src := q.supply_sources q.tailOrder
  have big := q.supply_large q.tailOrder
  have hw := (framed_source q a.grid a.powerIndex a.degreeIndex zero d' hN).andE₁
  have start := path_width_start S cutoffCoordinate t src.andE₁ (modulus_six q) big
  have get : ∀ {φ : Fm PTm 1}, ([q.supplyGuard q.tailOrder] ⊢[PRAAx] φ) → φ ∈ theory M z :=
    fun {_} h => of_derivation (ipra_uses [guard]) h
  ipra_derive [hk,hu,label,hw := get hw,sz := get start,pos := a.edgePrecision_pos q b f Y guard]
  have key := le_congr (.eqRefl _) (y.matrix_length q b f w) hk
  have hq : _ ⊢[PRAAx] le one Q := loopPrecision_pos _ _ _ _ _ _ _ _ _ pos
  have init := y.seed_close q b f w (succ a.grid) c.mesh c.horizon A T (cell A h j) i j h τ l k u
    (root F m μ i) Q hw (Common.one_le_succ a.degreeIndex) hq key hu label
  change _ ⊢[PRAAx] entry (widths q) zero ≐ one at sz
  ipra_rw [sz] using [subst_close,subst_evaluated]
  exact init

#print axioms edges_of_matrices

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable.PoolPlan
