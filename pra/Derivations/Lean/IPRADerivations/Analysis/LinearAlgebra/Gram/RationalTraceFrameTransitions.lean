import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceTransitionWidths
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceGraphChecks

/-! # Use the two frame sections for opposite transitions -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram

open_ipra
open RationalIntegralPlane
open RationalMatrixAlgebra
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (basisTraceGram)
open TraceDiagram.FrameMaps (fits fits_width)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p : TraceProgram n} {z y : FrameModel n}
variable {x v : FrameLift n}
variable {U V P N A T u h H J O M C D B m w L K j t : PTm n}

theorem frame_transitions
    (chart : z.chart = coordinates P N p.g z.blocks h)
    (same : y.chart = z.chart) (blocks : y.blocks = z.blocks)
    (transport : T = positiveAction A N p.g z.blocks h)
    (motion : z.motion = matMul T x.matrix (u*h) (u*h) (u*h))
    (other : y.motion = matMul T v.matrix (u*h) (u*h) (u*h))
    (cols : j = p.g*h) (width : t = z.blocks*h+h)
    (rank : Γ ⊢[PRAAx] le one p.g) (hn : Γ ⊢[PRAAx] le one N)
    (size : Γ ⊢[PRAAx] u ≐ p.g+one+(z.blocks+z.blocks))
    (nz : Γ ⊢[PRAAx] nonzero (determinant T (u*h)))
    (common : let r := z.blocks*h
              Γ ⊢[PRAAx] z.sharedProjection (retain (monus p.g one*h) h (r+r)) H J O p.g u h (p.g*h))
    (hm : Γ ⊢[PRAAx] le one M)
    (left : Γ ⊢[PRAAx] x.reduced C M (u*h)) (right : Γ ⊢[PRAAx] v.reduced C M (u*h))
    (field : Γ ⊢[PRAAx] p.fieldData h)
    (first : Γ ⊢[PRAAx] p.action N h U) (second : Γ ⊢[PRAAx] p.action N h V)
    (act : Γ ⊢[PRAAx] U ≐ z.traceAction (basisTraceGram p.E p.C h) (p.g*h) h (u*h))
    (graph : Γ ⊢[PRAAx] p.weightedGraph z u N h)
    (vol : Γ ⊢[PRAAx] p.weightedVolume z B u w N h K)
    (act' : Γ ⊢[PRAAx] V ≐ y.traceAction (basisTraceGram p.E p.C h) (p.g*h) h (u*h))
    (graph' : Γ ⊢[PRAAx] p.weightedGraph y u N h)
    (vol' : Γ ⊢[PRAAx] p.weightedVolume y D u m N h L) :
    let r := z.blocks*h
    let d := u*h
    let b := (p.g+one)*h
    let E := insertPositive N (monus p.g one*h) h (r+r)
    let F := jointProjection z.chart r h d
    Γ ⊢[PRAAx] fits v.matrix (p.g*h) h r (p.side p.left U N h) E (x.project F t d)
      (v.quotient x d) O (p.metric N h) U V b j t (two*h) d ⋏
      fits x.matrix (p.g*h) h r (p.side p.right V N h) E (v.project F t d)
        (x.quotient v d) O (p.metric N h) U V b j t (two*h) d := by
  intro r d b E F
  subst T
  have fwd := joint_transition (p := p) (z := z) (y := y) (x := x) (v := v) (U₀ := U) (V₀ := V)
    p.left (.inl ⟨rfl,rfl⟩) chart same blocks motion other rank hn size nz common hm left right
    field first act graph act' graph' vol'
  have back : y.chart = coordinates P N p.g y.blocks h := by rw [blocks,same,chart]
  have ret : Γ ⊢[PRAAx] y.sharedProjection (retain (monus p.g one*h) h (y.blocks*h+y.blocks*h))
      H J O p.g u h (p.g*h) := by
    unfold FrameModel.sharedProjection FrameModel.original
    rw [blocks,same]
    exact common
  have bwd := joint_transition (p := p) (z := y) (y := z) (x := v) (v := x) (U₀ := U) (V₀ := V) (A := A)
    p.right (.inr ⟨rfl,rfl⟩) back same.symm blocks.symm (by rw [blocks,other]) (by rw [blocks,motion])
    rank hn (by rw [blocks]; exact size) (by rw [blocks]; exact nz) ret hm right left
    field second act' graph' act graph vol
  dsimp only at bwd
  rw [blocks,same] at bwd
  exact .andI (fits_width cols width fwd) (fits_width cols width bwd)

#print axioms frame_transitions

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram
