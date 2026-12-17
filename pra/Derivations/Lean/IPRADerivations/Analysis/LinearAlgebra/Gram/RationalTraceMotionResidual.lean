import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceTestRestriction
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSimilarityTests

/-! # Recover the motion checks from the actual restricted columns -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram

open_ipra
open RationalMatrixAlgebra (matMul)
open RationalIntegralPlane (sourceProducts positiveAction coordinates)
open RationalIntegralBlocks (integerRect)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (basisTraceGram starAdjoint)
open RationalSymmetricFactorization (symmetric)
open TracePair (frameTerm productMinor)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p : TraceProgram n} {z : FrameModel n}
variable {l : TraceLift n} {x : CutData n} {U O u N f X : PTm n}

def correctionsFor (p : TraceProgram n) (l : TraceLift n) (z : FrameModel n) (U O u N f : PTm n) :=
  let h := two*f
  let y := l.fromWeighted z (basisTraceGram p.E p.C h) p.g u h
  y.recoverCorrections (p.moving U N h) (p.metric N h) (p.joint h) O (p.blocks*h) p.width f

def motionRestrictions (p : TraceProgram n) (l : TraceLift n) (x : CutData n)
    (z : FrameModel n) (U O u N f X : PTm n) :=
  let h := two*f
  let T := basisTraceGram p.E p.C h
  let M := sourceProducts X N p.g z.blocks h (u*h)
  let P := starAdjoint T M (z.blocks+one) (z.blocks+one) h
  let y := l.fromWeighted z T p.g u h
  nonzero (determinant M (z.blocks*h+h)) ⋏ U ≐ z.traceAction T (p.g*h) h (u*h) ⋏
    x.term ≐ pw N h * frameTerm M P N z.blocks h ⋏ x.minor ≐ productMinor M z.blocks h ⋏
    y.restrictedProjection (p.moving U N h) (p.metric N h) (p.joint h) O (p.blocks*h) p.width f

theorem recover_motion {P A : PTm n} (hn : Γ ⊢[PRAAx] le one N) (field : Γ ⊢[PRAAx] p.fieldData (two*f))
    (joint : Γ ⊢[PRAAx] symmetric (p.joint (two*f)) (p.blocks*(two*f)))
    (chart : z.chart = coordinates P N p.g z.blocks (two*f))
    (motion : let h := two*f
              z.motion = matMul (positiveAction A N p.g z.blocks h) X (u*h) (u*h) (u*h))
    (pos : Γ ⊢[PRAAx] le one p.g) (size : Γ ⊢[PRAAx] u ≐ p.g+one+(z.blocks+z.blocks))
    (ix : Γ ⊢[PRAAx] integerRect X (u*(two*f)) (u*(two*f)))
    (width : Γ ⊢[PRAAx] l.m+l.k ≐ u*(two*f))
    (values : l.R = z.testValues p.g u (two*f) N)
    (ok : Γ ⊢[PRAAx] p.motionRestrictions l x z U O u N f X)
    (graph : Γ ⊢[PRAAx] p.weightedGraph z u N (two*f)) :
    Γ ⊢[PRAAx] p.motionTests l x (p.correctionsFor l z U O u N f) z U O u N f X := by
  dsimp only [motionRestrictions] at ok
  ipra_rcases ok as ⟨det,act,term,minor,eq⟩
  have tests := restricted_test (l := l) hn field chart motion pos size ix act graph width
    (by rw [values]; exact .eqRefl _)
  exact .andI det (.andI act (.andI term (.andI minor
    (TraceLift.recover_lift (metrics hn field).andE₁ joint (.andI tests.andE₁ (.andI tests.andE₂ eq))))))

#print axioms recover_motion

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram
