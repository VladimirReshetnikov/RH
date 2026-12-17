import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTracePlaneProgram
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceWeightedFrame

/-! # Sections used by transitions between trace actions

The transition only needs a solution of the graph equation and a
section on which the projection is invertible. The two sides can
use different constructions and different retained ranks. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockAlgebraDeterminant (isBlockAlgMat)
open RationalBlockTriangular (matAdd zeroMat)
open RationalIntegralPlane
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalPositiveDefiniteInverse (ratInv)
open RationalStarAlgebraTraceForm (basisTraceGram basisTraceGram_symmetric traceForm)
open RationalSymmetricFactorization (symmetric_positive_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p : TraceProgram n} {z : FrameModel n}
variable {P N u h W m L U V I M : PTm n}

def FrameModel.graphEquation (z : FrameModel n) (U K g u h : PTm n) :=
  let k := g*h
  let b := k+h
  let d := u*h
  let r := z.blocks*h
  matEq (matMul U (z.projected k h d) b b d)
    (matAdd (z.reversed k h d) (matMul K (z.constraints k h d) b (r+r) d) b d) b d

def FrameModel.hasSection (z : FrameModel n) (Γ : List (Fm PTm n)) (U g u h : PTm n) : Prop :=
  let k := g*h
  let b := k+h
  let d := u*h
  let r := z.blocks*h
  ∃ K X : PTm n,
    let F := matMul (z.projected k h d) X b d b
    Γ ⊢[PRAAx] z.graphEquation U K g u h ⋏
      matEq (matMul (z.constraints k h d) X (r+r) d b) (zeroMat (r+r) b) (r+r) b ⋏
      matEq (matMul (ratInv F b) F b b b) (identityMat b) b b

namespace TraceProgram

theorem weighted_has_section
    (act : Γ ⊢[PRAAx] U ≐ z.traceAction (basisTraceGram p.E p.C h) (p.g*h) h (u*h))
    (graph : Γ ⊢[PRAAx] p.weightedGraph z u N h)
    (vol : Γ ⊢[PRAAx] p.weightedVolume z W u m N h L) :
    z.hasSection Γ U p.g u h := by
  let T := basisTraceGram p.E p.C h
  refine ⟨z.traceResidual T (p.metric N h) (p.g*h) h (u*h), z.traceHead T (p.g*h) h (u*h),
    .andI ?_ (.andI vol.andE₂.andE₁ vol.andE₂.andE₂.andE₁)⟩
  dsimp only [FrameModel.graphEquation]
  ipra_rw [act] using [subst_matEq,subst_matMul]
  exact graph.andE₁.andE₂

theorem plane_has_section (chart : z.chart = coordinates P N p.g z.blocks h)
    (field : Γ ⊢[PRAAx] p.fieldData h) (hn : Γ ⊢[PRAAx] le one N)
    (pos : Γ ⊢[PRAAx] le one p.g) (dim : Γ ⊢[PRAAx] u ≐ p.g+one+(z.blocks+z.blocks))
    (sim : Γ ⊢[PRAAx] isBlockAlgMat p.E p.a one one h P)
    (lin : Γ ⊢[PRAAx] isBlockAlgMat p.E p.a u u h z.motion) :
    let T := basisTraceGram p.E p.C h
    let G := traceForm T (lattice N p.g z.blocks h) u h
    let U := planeAction P N p.g z.blocks u h z.motion V
    (Γ ⊢[PRAAx] matEq (metricGram T P h h) (scaleMat (natCode N) T h h) h h) →
    (Γ ⊢[PRAAx] matEq (metricGram G z.motion (u*h) (u*h)) G (u*h) (u*h)) →
    (Γ ⊢[PRAAx] planeBound P N T p.g z.blocks u h z.motion V I M) →
    z.hasSection Γ U p.g u h := by
  intro T G U norm iso bound
  have st := basisTraceGram_symmetric _ _ _ _ field.andE₂.andE₁
  have nt := symmetric_positive_nonzero T h st field.andE₂.andE₂.andE₂.andE₂
  have map := plane_map field.andE₁.andE₁ pos dim st nt hn norm sim lin bound iso
  have eq := map.andE₁.andE₂
  dsimp only [FrameModel.hasSection,FrameModel.graphEquation,FrameModel.projected,
    FrameModel.reversed,FrameModel.constraints]
  rw [chart]
  exact ⟨_, V, .andI eq (.andI bound.andE₂.andE₁ bound.andE₂.andE₂.andE₁)⟩

#print axioms weighted_has_section
#print axioms plane_has_section

end TraceProgram
end LeanProofs.IPRA.Analysis.PairedDiscriminants
