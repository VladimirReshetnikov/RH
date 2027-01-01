import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryMatrixEdges
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQuerySquareLibrary
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftMatrixQuadrature

/-! # Testing square quadrature matrices at the generator samples

The path precision is computed after restricting the polynomials and
installing the seed. Only the square part of each edge must be compared
at the sampled root. -/

set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option maxRecDepth 125000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable.PoolPlan

open_ipra
open LeanProofs.IPRA.Analysis.RationalMonicMatrixTerms (loopPrecision loopPrecision_pos matrixAt)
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
open TerminalLiftCredit (edgeWidth squarePrecision)
open TerminalLiftTuple (edge)
open TerminalRateBudget (scale)
open TerminalRowGramVariation (entriesClose)

variable {M : PRAModel} {z : M.V} (a : PoolPlan) (q : Request) (b J extra refinement : PTm 1)
    (f : Frame) (y : PoolSide) (G V : PTm 1)

def fromSquares : PoolPlan :=
  let m := succ a.degreeIndex
  {a with left := a.left.fromSquares q b f m, right := a.right.fromSquares q b f m}

def squareTest (M : PRAModel) (z : M.V) :=
  let S := q.movingInputs
  let t := movingOrder q.tailOrder
  let x := cutoffCoordinate
  let F := a.polynomial
  let m := succ a.degreeIndex
  let Y := (y.fromSquares q b f m).fromMatrices q b f (a.initial q b)
  let D := a.edgePrecision q b f Y
  let μ := a.mesh q b extra refinement
  a.edgeInputs q b J extra refinement f Y G V M z fun P o i j k u =>
    let data := entry (entry Y.values k) u
    let precision := loopPrecision F m (widths q) (fstT data) (sndT data) (radius F m) (nearRank x) D
    (fstT (entry y.values k) ≐ j) ∈ theory M z ∧
    ∀ e, lt e (nearRank x) ∈ theory M z →
      let r := edgeWidth S x t e
      let X := y.samples.square S x t (fieldDiscriminant S) e (edge P.radix o u e) o
      entriesClose (matrixAt (y.squareAt k u e) r r m (root F m μ i)) X r r one
        (squarePrecision S x t e (precision e)) ∈ theory M z

theorem matrices_of_squares (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : q.supplyGuard q.tailOrder ∈ theory M z)
    (checks : a.squareTest q b J extra refinement f y G V M z) :
    a.matrixTest q b J extra refinement f (y.fromSquares q b f (succ a.degreeIndex)) G V M z := by
  obtain ⟨shifts,paid,near⟩ := checks
  refine ⟨shifts,paid,?_⟩
  intro i hi j hj h hh τ hτ l hl o index k low
  obtain ⟨hk,steps⟩ := near i hi j hj h hh τ hτ l hl low
  refine ⟨hk,?_⟩
  intro u hu
  obtain ⟨label,matrices⟩ := steps u hu
  let S := q.movingInputs
  let t := movingOrder q.tailOrder
  let x := cutoffCoordinate
  let D := fieldDiscriminant S
  let F := a.polynomial
  let m := succ a.degreeIndex
  let μ := a.mesh q b extra refinement
  let T := a.requested q b extra
  let c := a.fee q b
  let d₀ := a.rows q b
  let d' := {d₀ with generator := observed F m μ}
  let w := framedOrbit q a.grid a.powerIndex a.degreeIndex zero d'
  let d := w.frame.trace
  let H := y.fromSquares q b f m
  let Y := H.fromMatrices q b f w
  let X := Y.fromEdges q b f F m
  let R := (X.fromPaths q b f m).fromSums q d.coordinates m
  let r := a.rank q b
  let A := ((R.withScalar q F J m).table d r F μ).packets (var 0) d r
  let P := framed (Y.program w S t (succ a.grid) D c.mesh c.horizon) f (var 0) b
  let v := monus d.columns r
  let p := a.charge q b
  have key := ipra_fact [hk] =>
    le_congr (.eqRefl _) ((H.matrix_length q b f w).eqTrans (y.square_length q b f m)) hk
  refine ⟨ipra_fact [key,label] => (y.square_label q b f m k key).eqTrans label,?_⟩
  intro e he
  let data := entry (entry Y.values k) u
  let E := loopPrecision F m (widths q) (fstT data) (sndT data) (radius F m) (nearRank x)
    (a.edgePrecision q b f Y) e
  have src := q.supply_sources q.tailOrder
  have big := q.supply_large q.tailOrder
  have hw := (framed_source q a.grid a.powerIndex a.degreeIndex zero d' hN).andE₁
  have get : ∀ {φ : Fm PTm 1}, ([q.supplyGuard q.tailOrder] ⊢[PRAAx] φ) → φ ∈ theory M z :=
    fun {_} h => of_derivation (ipra_uses [guard]) h
  ipra_derive [key,hu,he,src := get src,big := get big,six := get (modulus_six q),hw := get hw,
    pos := a.edgePrecision_pos q b f Y guard,sample := matrices e he]
  have hE : _ ⊢[PRAAx] le one E := loopPrecision_pos _ _ _ _ _ _ _ _ _ pos
  exact y.samples.matrix_close S x t D emptyProgram (succ a.grid) c.mesh c.horizon w.sourceWidth
    τ l (scale p.H v) (p.E*p.F) i j h (cell A h j) d A T u e _ _ m (root F m μ i) E P.program.radix
    src.andE₁ src.andE₂ six big hw he (Common.one_le_succ a.degreeIndex) hE
    (y.restricted_at q b f w k u e key hu he) sample

#print axioms matrices_of_squares

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable.PoolPlan
