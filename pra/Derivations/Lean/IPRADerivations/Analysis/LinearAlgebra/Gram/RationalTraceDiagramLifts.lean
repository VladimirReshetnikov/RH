import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceDiagramWeights
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceBoundedOrder
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceDiagramScale
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceFrameGeometry

/-! # Construct the two frame sides from the original block matrices -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram

open_ipra
open RationalBlockAlgebraDeterminant (isBlockAlgMat)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalMatrixAlgebra (matEq)
open RationalStarAlgebraTraceForm (traceForm basisTraceGram)
open RationalSymmetricFactorization (symmetric positivePivots)
open TraceProgram (positive)

variable {n : ℕ} {Γ : List (Fm PTm n)} {d : TraceDiagram n} {r : PairRow n}

structure Witness (n : ℕ) where
  u : PTm n
  dualFrame : PTm n
  dualRows : PTm n
  dualScale : PTm n
  imaginary : PTm n
  pair : FramePair n
  firstModel : FrameModel n
  secondModel : FrameModel n
  left : TraceLift.Corrections n
  right : TraceLift.Corrections n

def frames (d : TraceDiagram n) (mix : Bool) (r : PairRow n) (w : Witness n) :=
  let h := two*r.f
  let V := if mix then d.V else d.U
  let p := d.atRow mix r
  w.pair.frames (p.side p.left d.U r.N h) (p.side p.right V r.N h) ((d.g+one)*h) d.width (w.u*h)

def jointEquations (d : TraceDiagram n) (mix : Bool) (r : PairRow n) (w : Witness n) :=
  let h := two*r.f
  let j := d.blocks*h
  let V := if mix then d.V else d.U
  let p := d.atRow mix r
  let H := p.metric r.N h
  let J := p.joint h
  let z := d.frames mix r w
  let X := p.side p.left d.U r.N h
  let Y := p.side p.right V r.N h
  isBlockAlgMat d.E d.a d.blocks d.blocks h d.form ⋏ integerMatrix d.form j ⋏
    isBlockAlgMat d.E d.a d.blocks (d.g+one) h z.O ⋏ symmetric J j ⋏ positivePivots J j ⋏
    w.pair.equations X Y H d.U V ((d.g+one)*h) j d.width (two*h) (w.u*h)

def jointData (d : TraceDiagram n) (mix : Bool) (r : PairRow n) (w : Witness n) :=
  w.pair.reductions r.M (w.u*(two*r.f)) ⋏ d.jointEquations mix r w

def latticeData (d : TraceDiagram n) (mix : Bool) (r : PairRow n) (w : Witness n) :=
  let V := if mix then d.V else d.U
  let p := d.atRow mix r
  let z := d.frames mix r w
  p.geometric d.left (keys r).left w.left w.firstModel w.pair.back d.U z.O w.u r.N r.f ⋏
    p.geometric d.right (keys r).right w.right w.secondModel w.pair.forward V z.O w.u r.N r.f ⋏
    d.jointData mix r w

def geometry (d : TraceDiagram n) (mix : Bool) (r : PairRow n) (w : Witness n) :=
  (d.atRow mix r).orderData r.f w.dualFrame w.dualRows w.dualScale w.imaginary ⋏
    d.scales r.f ⋏ d.weights r ⋏ d.latticeData mix r w

def bothLifted (d : TraceDiagram n) (mix : Bool) (r : PairRow n) (w : Witness n) :=
  let h := two*r.f
  let b := (d.g+one)*h
  let V := if mix then d.V else d.U
  let p := d.atRow mix r
  let z := d.frames mix r w
  let lifted := fun (l : TraceLift n) (x : Side n) τ =>
      x.lifted (p.target r.N h) (p.metric r.N h) d.U V (p.joint h) z.O b (d.blocks*h)
        d.width (two*h) τ p.clearing r.M r.N r.f l.kernel (l.image b) l.a (l.m+l.k)
  p.action r.N h V ⋏ p.frames r z V (w.u*h) ⋏
      lifted d.left (p.side p.left d.U r.N h) z.τ ⋏ lifted d.right (p.side p.right V r.N h) z.σ

theorem lifts_of_checks {w : Witness n} {mix : Bool} (pos : Γ ⊢[PRAAx] positive r)
    (weights : Γ ⊢[PRAAx] d.weights r)
    (joint : Γ ⊢[PRAAx] d.jointData mix r w) :
    let h := two*r.f
    let V := if mix then d.V else d.U
    let p := d.atRow mix r
    let z := d.frames mix r w
    let checked := fun (l : TraceLift n) (x : CutData n) (c : TraceLift.Corrections n)
        (s : FrameInput n) U =>
      p.action r.N h U ⋏ l.checks x (p.moving U r.N h) c (p.metric r.N h) (p.joint h)
        z.O (d.blocks*h) d.width (s.index (w.u*h)) p.clearing r.N r.f
    (Γ ⊢[PRAAx] p.fieldData h) → (Γ ⊢[PRAAx] RationalMetricGraph.unitTop p.E h) →
    (Γ ⊢[PRAAx] checked d.left (keys r).left w.left w.pair.back d.U) →
    (Γ ⊢[PRAAx] checked d.right (keys r).right w.right w.pair.forward V) →
    (Γ ⊢[PRAAx] d.bothLifted mix r w) := by
  intro h V p z checked field top left right
  dsimp only [jointData,jointEquations] at joint
  ipra_rcases joint as ⟨red,alg,int,embed,sym,piv,pair⟩
  have hn := pos.andE₂.andE₂
  have checks := right.andE₂
  unfold TraceLift.checks at checks
  ipra_rcases checks as ⟨_,_,_,_,index,_⟩
  have weight : Γ ⊢[PRAAx] le one d.left.weight :=
    le_congr (.eqRefl _) weights.andE₁.eqSymm index
  have first := left.andE₁
  have second := right.andE₁
  have metric := (TraceProgram.metrics hn field).andE₂.andE₂
  have x := d.left.lifted (keys r).left (p.moving d.U r.N h) w.left pos.andE₁ pos.andE₂.andE₁
    (TraceProgram.of_action hn field first).andE₁ first.andE₁ second.andE₁ left.andE₂ metric.andE₁ metric.andE₂
  have y := d.right.lifted (keys r).right (p.moving V r.N h) w.right pos.andE₁ pos.andE₂.andE₁
    (TraceProgram.of_action hn field second).andE₁ first.andE₁ second.andE₁ right.andE₂ metric.andE₁ metric.andE₂
  have moves := FramePair.valid (x := p.side p.left d.U r.N h) (y := p.side p.right V r.N h)
    (p := w.pair) x.andE₂.andE₁ y.andE₂.andE₁ (.andI red pair)
  have rest := Prf.andI alg (.andI int (.andI embed (.andI sym (.andI piv
    (.andI moves.andE₁ (.andI moves.andE₂ weight))))))
  refine .andI second ?_
  exact .andI (.andI field (.andI top (.andI first
    (.andI x.andE₁.andE₂ (.andI y.andE₁.andE₂ rest))))) (.andI x.andE₂ y.andE₂)

theorem lifts {w : Witness n} {mix : Bool}
    (pos : Γ ⊢[PRAAx] positive r) (ok : Γ ⊢[PRAAx] d.geometry mix r w) :
    Γ ⊢[PRAAx] d.bothLifted mix r w := by
  dsimp only [geometry,latticeData] at ok
  ipra_rcases ok as ⟨order,scale,weights,gl,gr,joint⟩
  have pair := Prf.andI joint.andE₁ joint.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂
  have data := TraceProgram.of_order r.N order
  ipra_rcases data as ⟨field,top,real⟩
  have hn := pos.andE₂.andE₂
  have cols := TraceProgram.frame_columns pair
  have left := TraceProgram.lift_checks (x := (keys r).left) pos.andE₁ hn field real
    cols.andE₁ scale.andE₁ (.eqRefl _) gl
  have right := TraceProgram.lift_checks pos.andE₁ hn field real
    cols.andE₂ scale.andE₂ (right_clearing mix weights) gr
  exact lifts_of_checks pos weights joint field top left right

#print axioms lifts_of_checks
#print axioms lifts

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram
