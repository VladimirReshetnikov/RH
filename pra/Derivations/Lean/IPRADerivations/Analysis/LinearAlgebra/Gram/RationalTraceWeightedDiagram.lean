import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceWeightedChecks
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceDiagramSlice

/-! # Install two weighted frames and recover both trace lifts -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram

open_ipra
open RationalStarAlgebraTraceForm (basisTraceGram)
open TraceProgram (positive)

variable {n : ℕ} {Γ : List (Fm PTm n)} {d : TraceDiagram n} {r : PairRow n}

def withWeighted (d : TraceDiagram n) (v w : FrameModel n) (u h : PTm n) :=
  let T := basisTraceGram d.E d.C h
  {d with
    left := d.left.fromWeighted v T d.g u h
    right := d.right.fromWeighted w T d.g u h}

def weightedData (d : TraceDiagram n) (mix : Bool) (r : PairRow n) (w : Witness n) :=
  let t := d.withWeighted w.firstModel w.secondModel w.u (two*r.f)
  let p := t.atRow mix r
  let V := if mix then d.V else d.U
  let z := t.frames mix r w
  p.weightedTests d.left (keys r).left w.left w.firstModel w.pair.back d.U z.O w.u r.N r.f ⋏
    p.weightedTests d.right (keys r).right w.right w.secondModel w.pair.forward V z.O w.u r.N r.f ⋏
    t.jointData mix r w

theorem weighted_lifts {w : Witness n} {mix : Bool}
    (pos : Γ ⊢[PRAAx] positive r)
    (fit : Γ ⊢[PRAAx] d.fits r w.u)
    (ok : Γ ⊢[PRAAx] d.weightedData mix r w) :
    let h := two*r.f
    let t := d.withWeighted w.firstModel w.secondModel w.u h
    let p := t.atRow mix r
    (Γ ⊢[PRAAx] p.orderData r.f w.dualFrame w.dualRows w.dualScale w.imaginary) →
    (Γ ⊢[PRAAx] t.scales r.f) → (Γ ⊢[PRAAx] t.weights r) →
    (Γ ⊢[PRAAx] p.weightedGraph w.firstModel w.u r.N h ⋏ p.weightedGraph w.secondModel w.u r.N h ⋏
      t.left.testRows (p.moving t.U r.N h) (p.metric r.N h) r.f w.left.test ⋏
      t.right.testRows (p.moving (if mix then t.V else t.U) r.N h) (p.metric r.N h) r.f w.right.test ⋏
      t.bothLifted mix r w) := by
  intro h t p order scale weights
  dsimp only [weightedData] at ok
  ipra_rcases ok as ⟨gl,gr,joint⟩
  ipra_rcases TraceProgram.of_order r.N order as ⟨field,top,real⟩
  have hn := pos.andE₂.andE₂
  have pair := Prf.andI joint.andE₁ joint.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂
  have cols := TraceProgram.frame_columns pair
  have left := TraceProgram.weighted_checks (x := (keys r).left) (l := d.left)
    pos.andE₁ hn field top real cols.andE₁ scale.andE₁ (.eqRefl _) fit.andE₁ gl
  have right := TraceProgram.weighted_checks (x := (keys r).right) (l := d.right)
    pos.andE₁ hn field top real cols.andE₂ scale.andE₂ (right_clearing mix weights) fit.andE₂ gr
  exact .andI left.andE₁ (.andI right.andE₁
    (.andI left.andE₂.andE₂.andE₂.andE₁ (.andI right.andE₂.andE₂.andE₂.andE₁
      (lifts_of_checks pos weights joint field top left.andE₂ right.andE₂))))

#print axioms weighted_lifts

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram
