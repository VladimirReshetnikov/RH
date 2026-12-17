import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSectionJoint

/-! # Rank a mixed row from the two individual lift checks

Read the order once. Each side supplies its action, section and
lift checks at its own index. Compute both joint transitions before
applying the mixed comparison to the original lattice. -/

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 28000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram.MotionPair

open_ipra
open RationalBlockAlgebraDeterminant (isBlockAlgMat)
open RationalIntegralPlane (coordinates positiveAction lattice)
open RationalMatrixAlgebra (matEq)
open RationalMatrixTraceAndProjectors (metricGram)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (basisTraceGram traceForm)

variable {n : ℕ} {Γ : List (Fm PTm n)} {z : MotionPair n}
variable {d : TraceDiagram n} {r : PairRow n} {P A X q D i : PTm n}

theorem ranked_of_section_checks (L R : PTm n) (l m : TraceLift.Corrections n)
    (chart : z.chart = coordinates P r.N d.g z.blocks (two*r.f))
    (transport : z.transport = positiveAction A r.N d.g z.blocks (two*r.f))
    (pos : Γ ⊢[PRAAx] TraceProgram.positive r) (rank : Γ ⊢[PRAAx] le one d.g)
    (dim : Γ ⊢[PRAAx] z.u ≐ d.g+one+(z.blocks+z.blocks))
    (nz : Γ ⊢[PRAAx] nonzero (determinant z.transport (z.u*(two*r.f))))
    (norm : Γ ⊢[PRAAx] RationalCoupled.traceSimilarity d.E d.a d.C P r.N (two*r.f))
    (values : z.hasTests d r) (cells : Γ ⊢[PRAAx] z.cellRanks d r) :
    let h := two*r.f
    let a := z.u*h
    let b := (d.g+one)*h
    let t := z.installSections d L R h
    let p := t.atRow true r
    let s := z.attachments true r d P
    let v := z.weightedFrame h s
    let w := v.witness X q D i
    let W := traceForm (basisTraceGram d.E d.C h) (lattice r.N d.g z.blocks h) z.u h
    let checked := fun (y : TraceLift n) (x : CutData n) (c : TraceLift.Corrections n)
        (f : FrameInput n) U =>
      p.action r.N h U ⋏ y.checks x (p.moving U r.N h) c (p.metric r.N h) (p.joint h)
        w.pair.O (d.blocks*h) d.width (f.index a) p.clearing r.N r.f
    (Γ ⊢[PRAAx] p.orderData r.f X q D i) → (Γ ⊢[PRAAx] t.weights r) →
    (Γ ⊢[PRAAx] w.pair.reductions r.M a) →
    (Γ ⊢[PRAAx] isBlockAlgMat d.E d.a z.u z.u h v.base.motion) →
    (Γ ⊢[PRAAx] isBlockAlgMat d.E d.a z.u z.u h v.motion) →
    (Γ ⊢[PRAAx] matEq (metricGram W v.base.motion a a) W a a) →
    w.firstModel.hasSection Γ d.U d.g z.u h →
    w.secondModel.hasSection Γ d.V d.g z.u h →
    (Γ ⊢[PRAAx] checked t.left (keys r).left l w.pair.back d.U) →
    (Γ ⊢[PRAAx] checked t.right (keys r).right m w.pair.forward d.V) →
    (Γ ⊢[PRAAx] matEq d.U d.V b b ⟶ (r.x.cut.term ≐ zero ⋎ r.y.cut.term ≐ zero)) →
    (Γ ⊢[PRAAx] (p.normalized r).rankedEntry) := by
  intro h a b t p s v w W checked ord weights red lin other iso first second left right off
  have field := TraceProgram.of_order r.N ord
  let g := (z.installGraphs d h).atRow true r
  have data : Γ ⊢[PRAAx] g.fieldData h ⋏ g.action r.N h d.U ⋏ g.action r.N h d.V := by
    simpa only [g,p,t,atRow,TraceDiagram.program,TraceProgram.fieldData,TraceProgram.action,
      TraceProgram.metric,installSections,installGraphs,withGraphs] using
      Prf.andI field.andE₁ (.andI left.andE₁ right.andE₁)
  have joint := section_joint (mix := true) (X := X) (q := q) (D := D) (i := i)
    L R l m chart transport rank dim pos.andE₂.andE₁ pos.andE₂.andE₂ nz norm values cells
    red data.andE₁ data.andE₂.andE₁ data.andE₂.andE₂ first second
  have both := lifts_of_checks pos weights joint field.andE₁ field.andE₂.andE₁ left right
  exact section_ranked (s := s) (X := X) (q := q) (D := D) (i := i) L R pos rank dim chart
    red.andE₁.andE₁ norm.andE₁ lin other norm.andE₂ iso first second both off

#print axioms ranked_of_section_checks

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram.MotionPair
