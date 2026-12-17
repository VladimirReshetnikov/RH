import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTracePlaneTests
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTracePlaneVolumeBound

/-! # Restrict the graph equations of a complementary plane section

The section determines the action. The integral generator map depends
only on the original motion and the rank of the projected image. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockAlgebraDeterminant (isBlockAlgMat)
open RationalIntegralBlocks (integerRect)
open RationalIntegralPlane
open RationalIntegralProjection (rank)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalStarAlgebraTraceForm (basisTraceGram traceForm)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p : TraceProgram n} {z : FrameModel n} {l : TraceLift n}
variable {N f u X P A O V I M : PTm n}

theorem plane_motion (hn : Γ ⊢[PRAAx] le one N) (field : Γ ⊢[PRAAx] p.fieldData (two*f))
    (chart : z.chart = coordinates P N p.g z.blocks (two*f))
    (motion : let h := two*f
              z.motion = matMul (positiveAction A N p.g z.blocks h) X (u*h) (u*h) (u*h))
    (pos : Γ ⊢[PRAAx] le one p.g) (size : Γ ⊢[PRAAx] u ≐ p.g+one+(z.blocks+z.blocks))
    (ix : Γ ⊢[PRAAx] integerRect X (u*(two*f)) (u*(two*f)))
    (sim : Γ ⊢[PRAAx] isBlockAlgMat p.E p.a one one (two*f) P)
    (lin : Γ ⊢[PRAAx] isBlockAlgMat p.E p.a u u (two*f) z.motion)
    (values : l.R = z.testValues p.g u (two*f) N)
    (kept : let h := two*f
            l.W = retain (monus p.g one*h) h (z.blocks*h+z.blocks*h))
    (image : let h := two*f
             l.G = positiveImage (jointProjection z.chart (z.blocks*h) h (u*h)) X N p.g z.blocks h (u*h) (p.g*h) (z.blocks*h+h))
    (gens : let h := two*f
            l.Y = frameImage (jointProjection z.chart (z.blocks*h) h (u*h)) X p.g z.blocks h (u*h) (z.blocks*h+h) l.m)
    (common : let h := two*f
              Γ ⊢[PRAAx] z.sharedProjection l.W (p.metric N h) (p.joint h) O p.g u h (p.g*h))
    (bound : let h := two*f
             let d := u*h
             let r := z.blocks*h
             let F := matMul (jointProjection z.chart r h d) X (r+h) d d
             Γ ⊢[PRAAx] le (rank (matMul F (standardColumns (p.g*h) h r d) (r+h) d r) (r+h) r) l.m) :
    let h := two*f
    let T := basisTraceGram p.E p.C h
    let G := traceForm T (lattice N p.g z.blocks h) u h
    let U := planeAction P N p.g z.blocks u h z.motion V
    let L := generatorMap z X p.g u h l.m
    let y := p.planeGraph l P N z.blocks u h z.motion V L
    (Γ ⊢[PRAAx] matEq (metricGram T P h h) (scaleMat (natCode N) T h h) h h) →
    (Γ ⊢[PRAAx] matEq (metricGram G z.motion (u*h) (u*h)) G (u*h) (u*h)) →
    (Γ ⊢[PRAAx] planeBound P N T p.g z.blocks u h z.motion V I M) →
    (Γ ⊢[PRAAx] integerRect L l.m (u*h) ⋏
      y.restricted (p.moving U N h) (p.metric N h) (p.joint h) O (p.g*h) (z.blocks*h+h) f) := by
  intro h T G U L y norm iso sectionBound
  have rows := plane_tests hn field chart motion pos size ix sim lin norm iso sectionBound
  have tests := rows.andE₂
  have coords := FrameModel.joint_coordinates_of_rank chart motion pos hn size tests bound
  have proj := FrameModel.restrict_projection (z := z) (u := u) (g := p.g) hn
    (.eqRefl (u*h)) rfl tests (matEq_refl _ _ _) common
  unfold y planeGraph
  rw [← chart]
  refine .andI coords.andE₁ (TraceLift.graph_restricted _ _ ?_ ?_ ?_ proj)
  · rw [values]
    exact rows.andE₁
  · rw [values]
    exact tests
  rw [image,kept,gens]
  exact coords.andE₂

#print axioms plane_motion

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram
