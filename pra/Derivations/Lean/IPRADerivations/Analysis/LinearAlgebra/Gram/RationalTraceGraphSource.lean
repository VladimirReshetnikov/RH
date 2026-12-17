import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceGraphChecks
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSimilarityTests

/-! # Compute the graph lift corrections from the original motion

Only the determinant, action and two sizes are read from the source
product. The level comparison follows from the image rank bound. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram

open_ipra
open RationalIntegralBlocks (integerRect)
open RationalIntegralPlane
open RationalIntegralProjection (rank)
open RationalMatrixAlgebra
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (basisTraceGram starAdjoint starAdjoint_congr_matEq)
open RationalSymmetricFactorization (symmetric)
open TracePair (frameTerm productMinor frameTerm_congr productMinor_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p : TraceProgram n} {z : FrameModel n}
variable {l : TraceLift n} {x : CutData n} {s : FrameInput n} {U O u N f X P A : PTm n}

def graphCorrections (p : TraceProgram n) (l : TraceLift n) (z : FrameModel n)
    (X U O u N f : PTm n) :=
  let h := two*f
  let y := p.graphLift l z X u h
  y.recoverCorrections (p.moving U N h) (p.metric N h) (p.joint h) O (p.blocks*h) p.width f

def sourceTests (p : TraceProgram n) (x : CutData n) (z : FrameModel n) (U u N f X : PTm n) :=
  let h := two*f
  let T := basisTraceGram p.E p.C h
  let M := sourceProducts X N p.g z.blocks h (u*h)
  let P := starAdjoint T M (z.blocks+one) (z.blocks+one) h
  nonzero (determinant M (z.blocks*h+h)) ⋏ U ≐ z.traceAction T (p.g*h) h (u*h) ⋏
    x.term ≐ pw N h * frameTerm M P N z.blocks h ⋏ x.minor ≐ productMinor M z.blocks h

theorem graph_of_source (hn : Γ ⊢[PRAAx] le one N) (field : Γ ⊢[PRAAx] p.fieldData (two*f))
    (joint : Γ ⊢[PRAAx] symmetric (p.joint (two*f)) (p.blocks*(two*f)))
    (blocks : p.blocks = p.g) (width : p.width = z.blocks*(two*f)+two*f)
    (chart : z.chart = coordinates P N p.g z.blocks (two*f))
    (motion : let h := two*f
              z.motion = matMul (positiveAction A N p.g z.blocks h) X (u*h) (u*h) (u*h))
    (pos : Γ ⊢[PRAAx] le one p.g) (size : Γ ⊢[PRAAx] u ≐ p.g+one+(z.blocks+z.blocks))
    (ix : Γ ⊢[PRAAx] integerRect X (u*(two*f)) (u*(two*f)))
    (values : l.R = z.testValues p.g u (two*f) N)
    (kept : let h := two*f
            l.W = retain (monus p.g one*h) h (z.blocks*h+z.blocks*h))
    (image : let h := two*f
             l.G = positiveImage (jointProjection z.chart (z.blocks*h) h (u*h)) X N p.g z.blocks h (u*h) (p.blocks*h) p.width)
    (gens : let h := two*f
            l.Y = frameImage (jointProjection z.chart (z.blocks*h) h (u*h)) X p.g z.blocks h (u*h) p.width l.m)
    (common : let h := two*f
              Γ ⊢[PRAAx] z.sharedProjection l.W (p.metric N h) (p.joint h) O p.g u h (p.blocks*h))
    (bound : let h := two*f
             let d := u*h
             let r := z.blocks*h
             let F := matMul (jointProjection z.chart r h d) X p.width d d
             Γ ⊢[PRAAx] le (rank (matMul F (standardColumns (p.g*h) h r d) p.width d r) p.width r) l.m)
    (ok : Γ ⊢[PRAAx] p.sourceTests x z U u N f X)
    (facts : let h := two*f
             let r := z.blocks*h
             let Y := z.chart.pulled z.motion (p.g*h) h (u*h) r
             Γ ⊢[PRAAx] p.weightedFrame z s.columns u s.width N h ⋏ p.weightedGraph z u N h ⋏
               x.index ≐ z.clearedIndex s.columns (u*h) s.width N h ⋏
               matEq (z.chart.products Y N h r (u*h)) (sourceProducts X N p.g z.blocks h (u*h)) (r+h) (r+h)) :
    Γ ⊢[PRAAx] p.graphTests l x (p.graphCorrections l z X U O u N f) z s U O u N f X := by
  dsimp only [sourceTests] at ok
  ipra_rcases ok as ⟨_,act,sz,vol⟩
  ipra_rcases facts as ⟨frame,graph,index,eq⟩
  let M := sourceProducts X N p.g z.blocks (two*f) (u*(two*f))
  let h := two*f
  let r := z.blocks*h
  let Y := z.chart.pulled z.motion (p.g*h) h (u*h) r
  let A := z.chart.products Y N h r (u*h)
  have dim : Γ ⊢[PRAAx] (z.blocks+one)*h ≐ z.blocks*h+h := by ipra_ring
  have same : Γ ⊢[PRAAx] matEq A M ((z.blocks+one)*h) ((z.blocks+one)*h) :=
    RationalLocalJacobi.matEq_dim_congr dim.eqSymm dim.eqSymm eq
  have adj := starAdjoint_congr_matEq (basisTraceGram p.E p.C h) same
  have term := frameTerm_congr N same adj
  have minor := productMinor_congr same
  refine .andI frame (.andI index (.andI act (.andI (sz.eqTrans (congrMul (.eqRefl _) term.eqSymm))
    (.andI (vol.eqTrans minor.eqSymm) ?_))))
  rw [blocks] at common
  rw [blocks,width] at image
  rw [width] at gens bound
  have result := graph_motion hn field chart motion pos size ix act graph values kept image gens common bound
  refine .andI result.andE₁ (TraceLift.recover_lift (metrics hn field).andE₁ joint ?_)
  rw [blocks,width]
  exact result.andE₂

#print axioms graph_of_source

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram
