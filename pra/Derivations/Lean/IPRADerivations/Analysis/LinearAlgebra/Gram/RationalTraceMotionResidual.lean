import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceCommonProjection
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSimilarityTests

/-! # Recover the motion checks from the actual restricted columns -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram

open_ipra
open RationalMatrixAlgebra (matMul)
open RationalBlockMatrices (hcatMat)
open RationalBlockTriangular (zeroMat)
open RationalInnerInverse (agrees)
open RationalProjectedLevel (constraints)
open RationalSelectedTests (forms)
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

def levelImage (l : TraceLift n) (s : TracePair n) (H j t f : PTm n) :=
  let h := two*f
  let b := s.v*h
  let e := two*h
  let d := l.m+l.k
  let E := forms H (s.tests h) b e
  let Q := constraints l.A l.B l.C l.D E l.a b e l.m l.k
  let Z := hcatMat l.Y (zeroMat t l.k) t l.m l.k
  agrees (matMul l.G l.W t j d) Z Q t (l.a+e) d

def motionRestrictions (p : TraceProgram n) (l : TraceLift n) (x : CutData n)
    (z : FrameModel n) (U u N f X : PTm n) :=
  let h := two*f
  let T := basisTraceGram p.E p.C h
  let M := sourceProducts X N p.g z.blocks h (u*h)
  let P := starAdjoint T M (z.blocks+one) (z.blocks+one) h
  let y := l.fromWeighted z T p.g u h
  nonzero (determinant M (z.blocks*h+h)) ⋏ U ≐ z.traceAction T (p.g*h) h (u*h) ⋏
    x.term ≐ pw N h * frameTerm M P N z.blocks h ⋏ x.minor ≐ productMinor M z.blocks h ⋏
    levelImage y (p.moving U N h) (p.metric N h) (p.blocks*h) p.width f

theorem recover_motion {P A : PTm n} (hn : Γ ⊢[PRAAx] le one N) (field : Γ ⊢[PRAAx] p.fieldData (two*f))
    (joint : Γ ⊢[PRAAx] symmetric (p.joint (two*f)) (p.blocks*(two*f)))
    (chart : z.chart = coordinates P N p.g z.blocks (two*f))
    (motion : let h := two*f
              z.motion = matMul (positiveAction A N p.g z.blocks h) X (u*h) (u*h) (u*h))
    (pos : Γ ⊢[PRAAx] le one p.g) (size : Γ ⊢[PRAAx] u ≐ p.g+one+(z.blocks+z.blocks))
    (ix : Γ ⊢[PRAAx] integerRect X (u*(two*f)) (u*(two*f)))
    (width : Γ ⊢[PRAAx] l.m+l.k ≐ u*(two*f))
    (values : l.R = z.testValues p.g u (two*f) N)
    (common : let h := two*f
              Γ ⊢[PRAAx] z.sharedProjection l.W (p.metric N h) (p.joint h) O p.g u h (p.blocks*h))
    (ok : Γ ⊢[PRAAx] p.motionRestrictions l x z U u N f X)
    (graph : Γ ⊢[PRAAx] p.weightedGraph z u N (two*f)) :
    Γ ⊢[PRAAx] p.motionTests l x (p.correctionsFor l z U O u N f) z U O u N f X := by
  dsimp only [motionRestrictions] at ok
  ipra_rcases ok as ⟨det,act,term,minor,eq⟩
  have tests := restricted_test (l := l) hn field chart motion pos size ix act graph width
    (by rw [values]; exact .eqRefl _)
  have maps := l.weighted_maps z (basisTraceGram p.E p.C (two*f)) p.g u (two*f) width
  have shared := FrameModel.restrict_projection hn width values tests.andE₂ maps.andE₁ common
  have proj := Prf.andI shared.andE₁ (Prf.andI eq shared.andE₂)
  exact .andI det (.andI act (.andI term (.andI minor
    (TraceLift.recover_lift (metrics hn field).andE₁ joint (.andI tests.andE₁ (.andI tests.andE₂ proj))))))

#print axioms recover_motion

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram
