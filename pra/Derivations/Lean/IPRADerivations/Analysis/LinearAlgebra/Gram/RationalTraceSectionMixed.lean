import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSectionComparison
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceGraphRank
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceGraphRead

/-! # A mixed ranked row with independently chosen sections

The graph stores each section with its own generator count. After
both lifts are verified, the comparison only needs the two action
equations on the common ambient lattice. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 28000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockAlgebraDeterminant (isBlockAlgMat)
open RationalIntegralPlane (coordinates lattice)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (basisTraceGram traceForm)
open TraceProgram (positive generatorMap)

variable {n : ℕ} {Γ : List (Fm PTm n)} {d : TraceDiagram n} {r : PairRow n}

def onSection (l : TraceLift n) (z : FrameModel n) (V g X u h : PTm n) :=
  let k := g*h
  let d := u*h
  let r := z.blocks*h
  let B := z.projected k h d
  l.graph (z.constraints k h d) B V (matMul B V (k+h) d (k+h))
    (generatorMap z X g u h l.m) (r+r) ((g+one)*h) (two*h) d k

namespace MotionPair

variable {z : MotionPair n} {s : Attachments n} {X q D i P : PTm n}

def installSections (z : MotionPair n) (d : TraceDiagram n) (A B h : PTm n) :=
  {d with
    left := onSection d.left (z.integralModel z.X h zero) A d.g z.X z.u h
    right := onSection d.right (z.integralModel z.Y h zero) B d.g z.Y z.u h}

theorem section_ranked (A B : PTm n)
    (pos : Γ ⊢[PRAAx] positive r)
    (rank : Γ ⊢[PRAAx] le one d.g) (dim : Γ ⊢[PRAAx] z.u ≐ d.g+one+(z.blocks+z.blocks))
    (chart : z.chart = coordinates P r.N d.g z.blocks (two*r.f)) :
    let h := two*r.f
    let b := (d.g+one)*h
    let a := z.u*h
    let t := z.installSections d A B h
    let p := t.atRow true r
    let v := z.weightedFrame h s
    let w := v.witness X q D i
    let T := basisTraceGram d.E d.C h
    let G := lattice r.N d.g z.blocks h
    let W := traceForm T G z.u h
    (Γ ⊢[PRAAx] nonzero (determinant z.X a)) →
    (Γ ⊢[PRAAx] isBlockAlgMat d.E d.a one one h P) →
    (Γ ⊢[PRAAx] isBlockAlgMat d.E d.a z.u z.u h v.base.motion) →
    (Γ ⊢[PRAAx] isBlockAlgMat d.E d.a z.u z.u h v.motion) →
    (Γ ⊢[PRAAx] matEq (metricGram T P h h) (scaleMat (natCode r.N) T h h) h h) →
    (Γ ⊢[PRAAx] matEq (metricGram W v.base.motion a a) W a a) →
    w.firstModel.hasSection Γ d.U d.g z.u h →
    w.secondModel.hasSection Γ d.V d.g z.u h →
    (Γ ⊢[PRAAx] t.bothLifted true r w) →
    (Γ ⊢[PRAAx] matEq d.U d.V b b ⟶ (r.x.cut.term ≐ zero ⋎ r.y.cut.term ≐ zero)) →
    (Γ ⊢[PRAAx] (p.normalized r).rankedEntry) := by
  intro h b a t p v w T G W nx sim lin other norm iso first second both off
  let k := d.g*h
  let j := z.blocks*h
  let g := z.blocks+z.blocks
  let y := w.firstModel
  let y' := w.secondModel
  have step := transported z.transport z.Y nx
  obtain ⟨L,R,cmp⟩ := TraceProgram.section_comparison (p := p) (z := v.base)
    (F := v.motion) (coords := v.coords) (U := d.U) (V := d.V) (u := z.u)
    both.andE₂.andE₁.andE₁ pos.andE₂.andE₂ chart rank dim sim lin other first second norm iso step
  ipra_rcases cmp as ⟨hg,ig,hb,hw,hs,link⟩
  let Z : TraceProgram.Lifts n :=
    ⟨t.frames true r w,d.V,z.u,g,g*h,G,y.projected k h a,y'.projected k h a,
      y.constraints k h a,y'.constraints k h a,L,R⟩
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

#print axioms section_ranked

end MotionPair
end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram
