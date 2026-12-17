import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceLatticeTransitions
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSectionMixed
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceImaginaryNorm

/-! # Joint equations for two independently chosen sections

The section matrices affect the two lifts but leave the projected
generators and transition equations unchanged. Use the same joint
projection for both sections, including when their ranks differ. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 28000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram.MotionPair

open_ipra
open RationalIntegralPlane (coordinates positiveAction)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (basisTraceGram_symmetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {z : MotionPair n} {mix : Bool}
variable {d : TraceDiagram n} {r : PairRow n} {P A X q D i : PTm n}

theorem section_equations (L R : PTm n) (w : Witness n) :
    (z.installSections d L R (two*r.f)).jointEquations mix r w =
    (z.installGraphs d (two*r.f)).jointEquations mix r w := by
  simp only [jointEquations,frames,FramePair.equations,FramePair.frames,FrameSpan.build,
    FrameInput.checks,TraceProgram.side,TracePair.tested,atRow,TraceDiagram.program,TraceProgram.joint,
    TraceProgram.metric,TraceProgram.moving,TraceLift.side,
    CutData.computeSide,installSections,installGraphs,withGraphs,onGraph,onSection,TraceLift.graph]

theorem section_joint (L R : PTm n) (l m : TraceLift.Corrections n)
    (chart : z.chart = coordinates P r.N d.g z.blocks (two*r.f))
    (transport : z.transport = positiveAction A r.N d.g z.blocks (two*r.f))
    (pos : Γ ⊢[PRAAx] le one d.g) (dim : Γ ⊢[PRAAx] z.u ≐ d.g+one+(z.blocks+z.blocks))
    (hm : Γ ⊢[PRAAx] le one r.M) (hn : Γ ⊢[PRAAx] le one r.N)
    (nz : Γ ⊢[PRAAx] nonzero (determinant z.transport (z.u*(two*r.f))))
    (norm : Γ ⊢[PRAAx] RationalCoupled.traceSimilarity d.E d.a d.C P r.N (two*r.f))
    (values : z.hasTests d r) (cells : Γ ⊢[PRAAx] z.cellRanks d r) :
    let h := two*r.f
    let t := z.installSections d L R h
    let p := (z.installGraphs d h).atRow mix r
    let V := if mix then d.V else d.U
    let w := (z.weightedFrame h (z.attachments mix r d P)).witness X q D i
    (Γ ⊢[PRAAx] w.pair.reductions r.M (z.u*h)) →
    (Γ ⊢[PRAAx] p.fieldData h) →
    (Γ ⊢[PRAAx] p.action r.N h d.U) → (Γ ⊢[PRAAx] p.action r.N h V) →
    w.firstModel.hasSection Γ d.U d.g z.u h →
    w.secondModel.hasSection Γ V d.g z.u h →
    (Γ ⊢[PRAAx] t.jointData mix r {w with left := l, right := m}) := by
  intro h t p V w red field ux uy first second
  obtain ⟨_,_,_,_,blocks,stored,width,counts,images⟩ := values
  have ranks := ranks_of_cells width counts cells
  have proj := FrameModel.compute_projection (z := w.firstModel) (E := d.E) (a := d.a)
    (T := RationalStarAlgebraTraceForm.basisTraceGram d.E d.C h) chart pos dim field.andE₁.andE₁ hn
    (basisTraceGram_symmetric _ _ _ _ field.andE₂.andE₁) field.andE₂.andE₂.andE₂.andE₂
    norm.andE₁ norm.andE₂
  ipra_rcases proj as ⟨form,int,act,sym,piv,common⟩
  have maps := maps_of_sections (mix := mix) (X := X) (q := q) (D := D) (i := i)
    chart transport blocks width pos dim hm hn nz ranks common red field ux uy first second
  have eqs : Γ ⊢[PRAAx] (z.installGraphs d h).jointEquations mix r
      ((z.weightedFrame h (z.attachments mix r d P)).witness X q D i) := by
    refine joint_of_maps dim pos blocks width chart images maps ?_ red
    dsimp only [TraceProgram.joint,atRow,TraceDiagram.program,installGraphs,withGraphs]
    rw [blocks,stored]
    exact .andI form (.andI int (.andI act (.andI sym piv)))
  refine .andI red ?_
  unfold t h
  rw [section_equations]
  exact eqs

#print axioms section_equations
#print axioms section_joint

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram.MotionPair
