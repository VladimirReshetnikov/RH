import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceGraphLift
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceJointCoordinates

/-! # The restricted equations of the graph lift for a weighted motion

Use the rank bound on the standard image to choose generators.
The computed coordinates give the level equation on the graph without
a separate comparison against the original leading columns. -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram

open_ipra
open RationalInnerInverse (agreement_of_adjustment subst_agrees)
open RationalIntegralBlocks (integerRect)
open RationalIntegralPlane
open RationalIntegralProjection (rank)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (basisTraceGram)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p : TraceProgram n} {z : FrameModel n} {l : TraceLift n}
variable {U N f u X P A O : PTm n}

def generatorMap (z : FrameModel n) (X g u h m : PTm n) :=
  let r := z.blocks*h
  let d := u*h
  let F := matMul (jointProjection z.chart r h d) X (r+h) d d
  generatorRows F (standardColumns (g*h) h r d) z.chart.dual (r+h) d r m

def graphLift (p : TraceProgram n) (l : TraceLift n) (z : FrameModel n) (X u h : PTm n) :=
  let T := basisTraceGram p.E p.C h
  let k := p.g*h
  let d := u*h
  let r := z.blocks*h
  l.graph (z.constraints k h d) (z.projected k h d) (z.traceHead T k h d) (z.traceImage T k h d)
    (generatorMap z X p.g u h l.m) (r+r) ((p.g+one)*h) (two*h) d k

theorem graph_motion (hn : Γ ⊢[PRAAx] le one N) (field : Γ ⊢[PRAAx] p.fieldData (two*f))
    (chart : z.chart = coordinates P N p.g z.blocks (two*f))
    (motion : let h := two*f
              z.motion = matMul (positiveAction A N p.g z.blocks h) X (u*h) (u*h) (u*h))
    (pos : Γ ⊢[PRAAx] le one p.g) (size : Γ ⊢[PRAAx] u ≐ p.g+one+(z.blocks+z.blocks))
    (ix : Γ ⊢[PRAAx] integerRect X (u*(two*f)) (u*(two*f)))
    (act : let h := two*f
           Γ ⊢[PRAAx] U ≐ z.traceAction (basisTraceGram p.E p.C h) (p.g*h) h (u*h))
    (graph : Γ ⊢[PRAAx] p.weightedGraph z u N (two*f))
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
    let y := p.graphLift l z X u h
    Γ ⊢[PRAAx] integerRect (generatorMap z X p.g u h l.m) l.m (u*h) ⋏
      y.restricted (p.moving U N h) (p.metric N h) (p.joint h) O (p.g*h) (z.blocks*h+h) f := by
  intro h y
  have rows := graph_tests hn field chart motion pos size ix act graph
  have tests := agreement_of_adjustment rows.andE₂
  have dim : Γ ⊢[PRAAx] (z.blocks+z.blocks)*h ≐ z.blocks*h+z.blocks*h := by unfold h; ipra_ring
  ipra_rw [dim] at tests using [subst_agrees]
  have coords := FrameModel.joint_coordinates_of_rank chart motion pos hn size tests bound
  have proj := FrameModel.restrict_projection (z := z) (u := u) (g := p.g) hn
    (.eqRefl (u*h)) rfl tests (matEq_refl _ _ _) common
  refine .andI coords.andE₁ (TraceLift.graph_restricted _ _ ?_ ?_ ?_ proj)
  · rw [values]
    exact rows.andE₁
  · rw [values]
    exact tests
  rw [image,kept,gens]
  exact coords.andE₂

#print axioms graph_motion

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram
