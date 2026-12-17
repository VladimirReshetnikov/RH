import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceGraphChecks
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceDiagramSlice

/-! # Recover the two integral lifts on their respective graphs -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram

open_ipra
open RationalStarAlgebraTraceForm (basisTraceGram)
open TraceProgram (positive)

variable {n : ℕ} {Γ : List (Fm PTm n)} {d : TraceDiagram n} {r : PairRow n}

def onGraph (l : TraceLift n) (z : FrameModel n) (T g X u h : PTm n) :=
  let k := g*h
  let d := u*h
  let r := z.blocks*h
  l.graph (z.constraints k h d) (z.projected k h d) (z.traceHead T k h d) (z.traceImage T k h d)
    (TraceProgram.generatorMap z X g u h l.m) (r+r) ((g+one)*h) (two*h) d k

def withGraphs (d : TraceDiagram n) (v w : FrameModel n) (X Y u h : PTm n) :=
  let T := basisTraceGram d.E d.C h
  {d with
    left := onGraph d.left v T d.g X u h
    right := onGraph d.right w T d.g Y u h}

def graphData (d : TraceDiagram n) (mix : Bool) (r : PairRow n) (w : Witness n) (X Y : PTm n) :=
  let t := d.withGraphs w.firstModel w.secondModel X Y w.u (two*r.f)
  let p := t.atRow mix r
  let V := if mix then d.V else d.U
  let z := t.frames mix r w
  p.graphTests d.left (keys r).left w.left w.firstModel w.pair.back d.U z.O w.u r.N r.f X ⋏
    p.graphTests d.right (keys r).right w.right w.secondModel w.pair.forward V z.O w.u r.N r.f Y ⋏
    t.jointData mix r w

theorem graph_lifts {w : Witness n} {mix : Bool} {X Y : PTm n}
    (pos : Γ ⊢[PRAAx] positive r)
    (fit : Γ ⊢[PRAAx] d.fits r w.u)
    (ok : Γ ⊢[PRAAx] d.graphData mix r w X Y) :
    let h := two*r.f
    let t := d.withGraphs w.firstModel w.secondModel X Y w.u h
    let p := t.atRow mix r
    (Γ ⊢[PRAAx] p.orderData r.f w.dualFrame w.dualRows w.dualScale w.imaginary) →
    (Γ ⊢[PRAAx] t.scales r.f) → (Γ ⊢[PRAAx] t.weights r) →
    (Γ ⊢[PRAAx] p.weightedGraph w.firstModel w.u r.N h ⋏ p.weightedGraph w.secondModel w.u r.N h ⋏
      t.left.testRows (p.moving t.U r.N h) (p.metric r.N h) r.f w.left.test ⋏
      t.right.testRows (p.moving (if mix then t.V else t.U) r.N h) (p.metric r.N h) r.f w.right.test ⋏
      t.bothLifted mix r w) := by
  intro h t p order scale weights
  dsimp only [graphData] at ok
  ipra_rcases ok as ⟨gl,gr,joint⟩
  ipra_rcases TraceProgram.of_order r.N order as ⟨field,top,real⟩
  have hn := pos.andE₂.andE₂
  have pair := Prf.andI joint.andE₁ joint.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂
  have cols := TraceProgram.frame_columns pair
  have left := TraceProgram.graph_checks (x := (keys r).left) (l := d.left)
    pos.andE₁ hn field top real cols.andE₁ scale.andE₁ (.eqRefl _) fit.andE₁ gl
  have right := TraceProgram.graph_checks (x := (keys r).right) (l := d.right)
    pos.andE₁ hn field top real cols.andE₂ scale.andE₂ (right_clearing mix weights) fit.andE₂ gr
  exact .andI left.andE₁ (.andI right.andE₁
    (.andI left.andE₂.andE₂.andE₂.andE₁ (.andI right.andE₂.andE₂.andE₂.andE₁
      (lifts_of_checks pos weights joint field top left.andE₂ right.andE₂))))

#print axioms graph_lifts

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram
