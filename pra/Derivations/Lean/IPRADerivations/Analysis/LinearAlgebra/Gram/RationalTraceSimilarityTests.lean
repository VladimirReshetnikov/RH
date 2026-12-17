import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceLatticeTests
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceLatticeLinear

/-! # The motion tests left after choosing the plane chart -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockAlgebraDeterminant (isBlockAlgMat)
open RationalIntegralPlane (coordinates coordinates_linear lattice lattice_chart)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra (matEq)
open RationalMatrixTraceAndProjectors (metricGram)
open RationalStarAlgebraTraceForm (basisTraceGram basisTraceGram_symmetric traceForm)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p : TraceProgram n} {z : FrameModel n}
variable {l : TraceLift n} {x : CutData n} {c : TraceLift.Corrections n} {s : FrameInput n}
variable {U O u N f P : PTm n}

def similarity (p : TraceProgram n) (P N h : PTm n) :=
  let T := basisTraceGram p.E p.C h
  isBlockAlgMat p.E p.a one one h P ⋏
    matEq (metricGram T P h h) (scaleMat (natCode N) T h h) h h

def motionTests (p : TraceProgram n) (l : TraceLift n) (x : CutData n) (c : TraceLift.Corrections n)
    (z : FrameModel n) (s : FrameInput n) (U O u N f : PTm n) :=
  let h := two*f
  let W := traceForm (basisTraceGram p.E p.C h) z.metric u h
  let d := u*h
  isBlockAlgMat p.E p.a u u h z.motion ⋏ matEq (metricGram W z.motion d d) W d d ⋏
    p.columnGeometry z s.columns u s.width N h ⋏ p.liftGeometry l x c z s U O u N f

theorem weighted_of_similarity (metric : z.metric = lattice N p.g z.blocks (two*f))
    (chart : z.chart = coordinates P N p.g z.blocks (two*f))
    (size : u = p.g+one+(z.blocks+z.blocks))
    (field : Γ ⊢[PRAAx] p.fieldData (two*f)) (pos : Γ ⊢[PRAAx] le one p.g)
    (hn : Γ ⊢[PRAAx] le one N) (norm : Γ ⊢[PRAAx] p.similarity P N (two*f))
    (ok : Γ ⊢[PRAAx] p.motionTests l x c z s U O u N f) :
    Γ ⊢[PRAAx] p.weightedTests l x c z s U O u N f := by
  have dim : Γ ⊢[PRAAx] u ≐ p.g+one+(z.blocks+z.blocks) := by rw [size]; exact .eqRefl _
  have star := field.andE₂.andE₁
  have T := basisTraceGram_symmetric p.E p.a p.C (two*f) star
  have rows := coordinates_linear N star.andE₁.andE₁ pos dim norm.andE₁
  have gram := lattice_chart pos dim T hn norm.andE₂
  rw [← chart] at rows gram
  rw [← metric] at gram
  dsimp only [motionTests] at ok
  ipra_rcases ok as ⟨lin,iso,cols,lift⟩
  exact weighted_of_lattice metric field pos
    (.andI (.andI dim (.andI rows lin)) (.andI (.andI iso (.andI gram cols)) lift))

#print axioms weighted_of_similarity

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram
