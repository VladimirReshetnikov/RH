import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSelectedActions
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSectionRank

/-! # Compare the two selected sections at the source indices

Install the actions before forming the normalized row. The two
section constructions supply the rank allowances and corrections
separately. Neither construction needs to know the other one. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 27000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram.MotionPair

open_ipra
open RationalBlockAlgebraDeterminant (isBlockAlgMat)
open RationalIntegralPlane (coordinates positiveAction lattice retractPositive sourceIndex)
open RationalMatrixAlgebra (matEq identityMat)
open RationalMatrixTraceAndProjectors (metricGram)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (basisTraceGram traceForm)

variable {n : ℕ} {Γ : List (Fm PTm n)} {z : MotionPair n}
variable {d : TraceDiagram n} {r : PairRow n} {P A X q D i : PTm n}

def sourceModel (z : MotionPair n) (Y h : PTm n) :=
  z.integralModel Y h (identityMat (z.blocks*h+z.blocks*h))

theorem ranked_of_ready (L R : PTm n)
    (chart : z.chart = coordinates P r.N d.g z.blocks (two*r.f))
    (transport : z.transport = positiveAction A r.N d.g z.blocks (two*r.f))
    (pos : Γ ⊢[PRAAx] TraceProgram.positive r) (rank : Γ ⊢[PRAAx] le one d.g)
    (dim : Γ ⊢[PRAAx] z.u ≐ d.g+one+(z.blocks+z.blocks))
    (nz : Γ ⊢[PRAAx] nonzero (determinant z.transport (z.u*(two*r.f))))
    (norm : Γ ⊢[PRAAx] RationalCoupled.traceSimilarity d.E d.a d.C P r.N (two*r.f))
    (values : z.hasTests d r) :
    let h := two*r.f
    let a := z.u*h
    let b := (d.g+one)*h
    let base := z.selectActions d L R h
    let t := z.installSections base L R h
    let p := t.atRow true r
    let O := retractPositive P (monus d.g one*h) h
    let W := traceForm (basisTraceGram d.E d.C h) (lattice r.N d.g z.blocks h) z.u h
    let ready := fun l x V Y => p.sectionReady Γ l x (z.sourceModel Y h) V O z.u r.N r.f Y
      (sourceIndex Y d.g z.blocks z.u h)
    (Γ ⊢[PRAAx] p.orderData r.f X q D i) → (Γ ⊢[PRAAx] t.weights r) →
    (Γ ⊢[PRAAx] ((z.latticeFrames true r base P).pair z.X z.Y r.M a).reductions r.M a) →
    (Γ ⊢[PRAAx] isBlockAlgMat d.E d.a z.u z.u h (z.motion z.X h)) →
    (Γ ⊢[PRAAx] isBlockAlgMat d.E d.a z.u z.u h (z.motion z.Y h)) →
    (Γ ⊢[PRAAx] matEq (metricGram W (z.motion z.X h) a a) W a a) →
    ready d.left (keys r).left L z.X → ready d.right (keys r).right R z.Y →
    (Γ ⊢[PRAAx] matEq base.U base.V b b ⟶ (r.x.cut.term ≐ zero ⋎ r.y.cut.term ≐ zero)) →
    (Γ ⊢[PRAAx] (p.normalized r).rankedEntry) := by
  intro h a b base t p O W ready ord weights red lin other iso left right off
  obtain ⟨first,room,l,ok⟩ := left
  obtain ⟨second,space,m,check⟩ := right
  exact ranked_of_section_checks (d := base) (X := X) (q := q) (D := D) (i := i)
    L R l m chart transport pos rank dim nz norm values (.andI room space)
    ord weights red lin other iso first second ok check off

#print axioms ranked_of_ready

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram.MotionPair
