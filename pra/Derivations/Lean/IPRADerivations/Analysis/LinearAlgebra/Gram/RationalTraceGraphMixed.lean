import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceGraphRank
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceGraphComparison
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceGraphRead

/-! # A ranked mixed entry from the two graph lifts

Use the original weighted difference equation after projecting both
tail witnesses back to the original ambient dimension. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram.MotionPair

open_ipra
open RationalMatrixAlgebra (matEq)
open RationalStarAlgebraTraceForm (basisTraceGram)
open TraceProgram (positive generatorMap)

variable {n : ℕ} {Γ : List (Fm PTm n)} {d : TraceDiagram n} {r : PairRow n}
variable {z : MotionPair n} {s : Attachments n} {X q D i : PTm n}

theorem graph_ranked (pos : Γ ⊢[PRAAx] positive r)
    (fit : Γ ⊢[PRAAx] d.fits r z.u)
    (ok : Γ ⊢[PRAAx] d.graphData true r ((z.weightedFrame (two*r.f) s).witness X q D i) z.X z.Y) :
    let h := two*r.f
    let b := (d.g+one)*h
    let t := z.installGraphs d h
    let p := t.atRow true r
    (Γ ⊢[PRAAx] p.orderData r.f X q D i ⋏ t.scales r.f ⋏ t.weights r) →
    (Γ ⊢[PRAAx] matEq d.U d.V b b ⟶ (r.x.cut.term ≐ zero ⋎ r.y.cut.term ≐ zero)) →
    (Γ ⊢[PRAAx] (p.normalized r).rankedEntry) := by
  intro h b t p data off
  let a := z.u*h
  let k := d.g*h
  let j := z.blocks*h
  let g := z.blocks+z.blocks
  let v := z.weightedFrame h s
  let w := v.witness X q D i
  let y := w.firstModel
  let y' := w.secondModel
  let T := basisTraceGram d.E d.C h
  let H := p.metric r.N h
  let Z : TraceProgram.Lifts n :=
    ⟨t.frames true r w,d.V,z.u,g,g*h,z.G,y.projected k h a,y'.projected k h a,
      y.constraints k h a,y'.constraints k h a,y.traceFirst y' T H k h a,y.traceSecond y' T H k h a⟩
  have lifts := graph_lifts (w := w) pos fit ok data.andE₁ data.andE₂.andE₁ data.andE₂.andE₂
  ipra_rcases lifts as ⟨first,second,_,_,both⟩
  have field := (TraceProgram.of_order r.N data.andE₁).andE₁
  have step := transported z.transport z.Y ok.andE₂.andE₂.andE₁.andE₁.andE₁
  have cmp := TraceProgram.graph_comparison (z := v.base) (F := v.motion) (coords := v.coords)
    field ok.andE₁ ok.andE₂.andE₁ first second step
  ipra_rcases cmp as ⟨hb,hw,hs,link⟩
  have frame := ok.andE₁.andE₁
  dsimp only [TraceProgram.weightedFrame] at frame
  ipra_rcases frame as ⟨_,hg,ig,_⟩
  have rows : Γ ⊢[PRAAx] z.blocks*h+z.blocks*h ≐ (z.blocks+z.blocks)*h := by ipra_ring
  have tails := both.andE₂.andE₂
  refine TraceProgram.ranked_of_graphs (p := p) (z := Z) (m := d.left.m) (k := d.right.m)
    (L := generatorMap y z.X d.g z.u h d.left.m) (R := generatorMap y' z.Y d.g z.u h d.right.m)
    (a₁ := j+j) (a₂ := j+j) pos ?_
  refine .andI both.andE₂.andE₁ (.andI both.andE₁ (.andI hg (.andI ig (.andI hb (.andI hw
    (.andI hs (.andI tails.andE₁ (.andI rows (.andI tails.andE₂ (.andI rows (.andI link ?_)))))))))))
  change Γ ⊢[PRAAx] matEq d.U d.V _ _ ⟶
    (r.x.cut.term*d.left.scale ≐ zero ⋎ r.y.cut.term*d.right.scale ≐ zero)
  ipra_enter [eq] with [off]
  ipra_rcases off.impE eq as hx | hy
  · exact .orI₁ ((congrMul hx (.eqRefl _)).eqTrans (zero_mul _))
  · exact .orI₂ ((congrMul hy (.eqRefl _)).eqTrans (zero_mul _))

#print axioms graph_ranked

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram.MotionPair
