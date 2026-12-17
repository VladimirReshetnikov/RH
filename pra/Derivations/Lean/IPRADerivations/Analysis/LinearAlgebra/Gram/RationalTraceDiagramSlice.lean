import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSlicedGeometry
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceDiagramLifts

/-! # Install the two computed lifts in a trace diagram -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 13000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram

open_ipra
open RationalBlockMatrices (subst_subMat subst_vcatMat)
open RationalIntegralSplitting (subst_head)
open RationalMatrixAlgebra (subst_matMul)
open RationalMetricGraph (Coordinates liftImage)
open RationalPositiveDefiniteInverse (subst_ratInv)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def withCharts (d : TraceDiagram n) (v w : FrameModel n) (u h : PTm n) :=
  {d with
    left := d.left.fromChart v d.g u h
    right := d.right.fromChart w d.g u h}

def sliceTests (d : TraceDiagram n) (mix : Bool) (r : PairRow n) (w : Witness n) :=
  let t := d.withCharts w.firstModel w.secondModel w.u (two*r.f)
  let p := t.atRow mix r
  let V := if mix then d.V else d.U
  let z := t.frames mix r w
  p.sliced d.left (keys r).left w.left w.firstModel w.pair.back d.U z.O w.u r.N r.f ⋏
    p.sliced d.right (keys r).right w.right w.secondModel w.pair.forward V z.O w.u r.N r.f ⋏
    t.jointData mix r w

theorem lattice_of_slices {d : TraceDiagram n} {mix : Bool} {r : PairRow n} {w : Witness n}
    (hn : Γ ⊢[PRAAx] le one r.N)
    (fit : Γ ⊢[PRAAx] d.fits r w.u)
    (ok : Γ ⊢[PRAAx] d.sliceTests mix r w) :
    let t := d.withCharts w.firstModel w.secondModel w.u (two*r.f)
    (Γ ⊢[PRAAx] (t.atRow mix r).fieldData (two*r.f)) →
    (Γ ⊢[PRAAx] t.latticeData mix r w) := by
  intro t field
  exact .andI (TraceProgram.geometric_of_sliced hn field fit.andE₁ ok.andE₁)
    (.andI (TraceProgram.geometric_of_sliced hn field fit.andE₂ ok.andE₂.andE₁) ok.andE₂.andE₂)

def readFrame (z : FrameModel 2) (w u : PTm n) : FrameModel n :=
  let get := fun a => inst2 a w u
  ⟨⟨get z.chart.pos, get z.chart.negPart, get z.chart.constraint, get z.chart.dual⟩,
    get z.metric, get z.motion, get z.blocks, get z.coords⟩

theorem read_chart (l : TraceLift 2) (z : FrameModel 2) (g m h : PTm 2) (w u : PTm n) :
    (l.fromChart z g m h).read w u =
      (l.read w u).fromChart (readFrame z w u) (inst2 g w u) (inst2 m w u) (inst2 h w u) := by
  simp [TraceLift.fromChart,TraceLift.slice,TraceLift.read,readFrame,FrameModel.constraints,
    FrameModel.projected,FrameModel.image,Coordinates.system,Coordinates.exchangeWith,
    Coordinates.compose,liftImage,inst2,one,subst_vcatMat,subst_matMul,subst_head,subst_subMat,
    subst_ratInv]

theorem read_charts (d : TraceDiagram 2) (x y : FrameModel 2) (m h : PTm 2) (w u : PTm n) :
    (d.withCharts x y m h).read w u = (d.read w u).withCharts
      (readFrame x w u) (readFrame y w u) (inst2 m w u) (inst2 h w u) := by
  simp only [withCharts,read,read_chart]

#print axioms lattice_of_slices
#print axioms read_charts

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram
