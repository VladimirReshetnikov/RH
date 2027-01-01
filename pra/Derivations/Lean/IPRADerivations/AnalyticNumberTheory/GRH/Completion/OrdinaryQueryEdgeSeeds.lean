import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryEdgeTests
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftPolynomialSeeds

/-! # Initial columns of the ordinary matrix paths

The source selector is computed before sampling. Read the column
label from the address record and the class and copy from the first
digit, exactly as in the framed program. -/

set_option autoImplicit false
set_option maxHeartbeats 5700000
set_option maxRecDepth 99000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable.PoolSide

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open OrdinaryMovingTrace (Frame)
open RationalConstantEvaluation (evaluated)
open SpreadColumnBasis (allColumns)
open SpreadRamifiedIndex (OrbitWitness interior)
open SpreadRamifiedIndex.OrbitWitness (reduced)
open TerminalLiftCredit (adjusted)
open TerminalLiftPayload.Family (seeded seeded_length seeded_source)
open TerminalLiftResidual (close)
open TerminalRateBudget (scale)

variable {Γ : List (Fm PTm 1)} (y : PoolSide) (q : Request) (b : PTm 1) (f : Frame) (w : OrbitWitness)

def fromMatrices : PoolSide :=
  let S := q.movingInputs
  let t := movingOrder q.tailOrder
  let D := fieldDiscriminant S
  let a := w.src
  let Y := allColumns a.shape a.rows a.cell a.size (w.sourcePlaces S t D)
    (interior S cutoffCoordinate t D) a.classes w.maps.width
  let g := reduced y.classIndex a.classes
  let u := reduced y.copyIndex (w.repeats S t D)
  let H := seeded (Syn.shift Y) (w.sourceSelector S t D) (Syn.shift (w.repeats S t D)) g u
    (classRadix f b (var 0)) y.values (pathCount f b) (var 0) one w.frame.trace.degree
  {y with values := H}

theorem matrix_length :
    Γ ⊢[PRAAx] length (y.fromMatrices q b f w).values ≐ length y.values :=
  seeded_length _ _ _ _ _ _ _ _ _ _ _

theorem seed_close (B K L A T U i j h τ a k p z E : PTm 1)
    (hw : Γ ⊢[PRAAx] w.sourceWidth ≐ one) (hm : Γ ⊢[PRAAx] le one w.frame.trace.degree)
    (he : Γ ⊢[PRAAx] le one E) (hk : Γ ⊢[PRAAx] lt k (length y.values))
    (hp : Γ ⊢[PRAAx] lt p (pathCount f b)) (hj : Γ ⊢[PRAAx] fstT (entry y.values k) ≐ j) :
    let S := q.movingInputs
    let t := movingOrder q.tailOrder
    let D := fieldDiscriminant S
    let d := w.frame.trace
    let v := monus d.columns (w.selectedRank S t D)
    let P := framed (y.program w S t B D K L) f (var 0) b
    let o := sourceInput S t B D K L v d A T U i j h τ a
    let H := sndT (entry (entry (y.fromMatrices q b f w).values k) p)
    Γ ⊢[PRAAx] close (evaluated H one d.degree z) (P.program.start o p) one zero zero one E := by
  intro S t D d v P o H
  let price := adjusted S cutoffCoordinate t B D K L
  let J := scale price.H v
  let R := price.E*price.F
  let s := TerminalLiftBranchCost.projected S cutoffCoordinate t B D K L v y.sign w.sourceWidth d.rows emptyProgram
  let side := sampledSide w S t D y.samples s
  let src := w.src
  let Y := allColumns src.shape src.rows src.cell src.size (w.sourcePlaces S t D)
    (interior S cutoffCoordinate t D) src.classes w.maps.width
  have size := (w.sized_zero (Γ := Γ) side d A T τ a cutoffCoordinate J R price.y i j h U).eqTrans hw
  exact seeded_source (w.sized side) (Syn.shift Y) (w.sourceSelector S t D) (Syn.shift (w.repeats S t D))
    (reduced y.classIndex src.classes) (reduced y.copyIndex (w.repeats S t D))
    (classRadix f b (var 0)) y.values (pathCount f b) (var 0) one d.degree k p
    d A T τ a cutoffCoordinate J R price.y i j h U z E size hm he hk hp hj

#print axioms matrix_length
#print axioms seed_close

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable.PoolSide
