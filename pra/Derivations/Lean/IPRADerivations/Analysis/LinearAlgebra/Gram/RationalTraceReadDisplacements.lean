import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceReadMotion
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceStandardRead
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceUntransport

/-! # The two displacements for a section through a second frame

First transfer the original read to W, which differs from the embedded
input by a standard combination. The first motion on W and the second
motion on the section now have the same original read. Cancel the common
transport in the resulting standard displacement. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram

open_ipra
open RationalBlockTriangular (matAdd zeroMat)
open RationalIntegralPlane
open RationalMatrixAlgebra
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (basisTraceGram)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p : TraceProgram n} {z : FrameModel n}
variable {P N A u h X Y U H J O Z B W L w : PTm n}

theorem read_displacements
    (chart : z.chart = coordinates P N p.g z.blocks h)
    (motion : z.motion = matMul (positiveAction A N p.g z.blocks h) X (u*h) (u*h) (u*h))
    (rank : Γ ⊢[PRAAx] le one p.g) (hn : Γ ⊢[PRAAx] le one N)
    (size : Γ ⊢[PRAAx] u ≐ p.g+one+(z.blocks+z.blocks))
    (nz : Γ ⊢[PRAAx] nonzero (determinant (positiveAction A N p.g z.blocks h) (u*h)))
    (common : let r := z.blocks*h
              Γ ⊢[PRAAx] z.sharedProjection (retain (monus p.g one*h) h (r+r)) H J O p.g u h (p.g*h))
    (act : Γ ⊢[PRAAx] U ≐ z.traceAction (basisTraceGram p.E p.C h) (p.g*h) h (u*h))
    (graph : Γ ⊢[PRAAx] p.weightedGraph z u N h)
    (read : let b := (p.g+one)*h
            let d := u*h
            let T := positiveAction A N p.g z.blocks h
            Γ ⊢[PRAAx] z.reads B Z p.g u h w ⋏
              z.reads (matMul (matMul T Y d d d) B d d w) (matMul U Z b b w) p.g u h w)
    (ker : let r := z.blocks*h
           let d := u*h
           let F := jointProjection z.chart r h d
           Γ ⊢[PRAAx] matEq (matMul (matMul F X (r+h) d d) W (r+h) d w)
             (zeroMat (r+h) w) (r+h) w)
    (split : let r := z.blocks*h
             let d := u*h
             let b := (p.g+one)*h
             let E := insertPositive N (monus p.g one*h) h (r+r)
             let S := standardColumns (p.g*h) h r d
             Γ ⊢[PRAAx] matEq W (matAdd (matMul S L d r w)
               (matMul (matMul E O d (p.g*h) b) Z d b w) d w) d w) :
    let r := z.blocks*h
    let d := u*h
    let S := standardColumns (p.g*h) h r d
    ∃ K R : PTm n, Γ ⊢[PRAAx] matEq W (matAdd (matMul S K d r w) B d w) d w ⋏
      matEq (matMul Y B d d w)
        (matAdd (matMul S R d r w) (matMul X W d d w) d w) d w := by
  intro r d S
  have dim : Γ ⊢[PRAAx] u*h ≐ p.g*h+h+(z.blocks*h+z.blocks*h) := by ipra_rw [size]; ipra_ring
  have before := FrameModel.add_representative split
    (FrameModel.reads_representative chart rank hn size common read.andE₁)
  have src := FrameModel.reads_standard chart size read.andE₁ before
  have fix : Γ ⊢[PRAAx] matEq (matMul (jointProjection z.chart r h d)
      (positiveAction A N p.g z.blocks h) (r+h) d d) (jointProjection z.chart r h d) (r+h) d := by
    rw [chart]
    exact fixed_joint P N A rank dim
  have moved := transported_kernel fix ker
  rw [← motion] at moved
  have tgt := read_motion act graph src moved
  have after := FrameModel.compare_representatives
    (FrameModel.reads_representative chart rank hn size common read.andE₂)
    (FrameModel.reads_representative chart rank hn size common tgt)
  rw [motion] at after
  exact ⟨_, _, .andI before (remove_transport nz (extension_standard _ _ dim) after)⟩

#print axioms read_displacements

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram
