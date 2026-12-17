import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceImaginaryNorm
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTracePlaneTransport
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceLatticeTests
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceLatticeLinear

/-! # The motion tests left after choosing the plane chart -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram

open_ipra
open RationalBlockAlgebraDeterminant (isBlockAlgMat)
open RationalIntegralPlane (coordinates coordinates_linear lattice lattice_chart)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalIntegralBlocks (integer_basis_trace)
open RationalIntegralPlane (integralPreimage lattice_data transported_products)
open RationalMatrixAlgebra (matEq matMul)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalMetricPairing (isometry_nonzero)
open RationalPositiveDefiniteInverse (ratInv)
open RationalSymmetricFactorization (symmetric_positive_nonzero)
open RationalMatrixTraceAndProjectors (metricGram)
open RationalStarAlgebraTraceForm (basisTraceGram basisTraceGram_symmetric traceForm)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p : TraceProgram n} {z : FrameModel n}
variable {l : TraceLift n} {x : CutData n} {c : TraceLift.Corrections n} {s : FrameInput n}
variable {U O u N f P A X : PTm n}

def similarity (p : TraceProgram n) (P N h : PTm n) :=
  RationalCoupled.traceSimilarity p.E p.a p.C P N h

def motionTests (p : TraceProgram n) (l : TraceLift n) (x : CutData n) (c : TraceLift.Corrections n)
    (z : FrameModel n) (s : FrameInput n) (U O u N f : PTm n) :=
  let h := two*f
  p.activeColumns z s.columns u s.width N h ⋏ p.liftGeometry l x c z s U O u N f

theorem lattice_nonsingular {G t h : PTm n} (metric : G = lattice N p.g t h)
    (field : Γ ⊢[PRAAx] p.fieldData h) (pos : Γ ⊢[PRAAx] le one p.g)
    (dim : Γ ⊢[PRAAx] u ≐ p.g+one+(t+t)) :
    Γ ⊢[PRAAx] nonzero (determinant (traceForm (basisTraceGram p.E p.C h) G u h) (u*h)) := by
  unfold fieldData at field
  ipra_rcases field as ⟨_,star,basis,conj,piv⟩
  have data := lattice_data N star.andE₁.andE₁ pos dim
  rw [← metric] at data
  have nt := symmetric_positive_nonzero _ h (basisTraceGram_symmetric p.E p.a p.C h star) piv
  exact trace_nonsingular (integer_basis_trace star conj basis) data.andE₂.andE₁ nt data.andE₂.andE₂

theorem weighted_of_similarity (metric : z.metric = lattice N p.g z.blocks (two*f))
    (chart : z.chart = coordinates P N p.g z.blocks (two*f))
    (size : u = p.g+one+(z.blocks+z.blocks))
    (field : Γ ⊢[PRAAx] p.fieldData (two*f)) (pos : Γ ⊢[PRAAx] le one p.g)
    (hn : Γ ⊢[PRAAx] le one N) (norm : Γ ⊢[PRAAx] p.similarity P N (two*f))
    (motion : z.motion = matMul A X (u*(two*f)) (u*(two*f)) (u*(two*f)))
    (nw : let h := two*f
          Γ ⊢[PRAAx] nonzero (determinant (traceForm (basisTraceGram p.E p.C h) z.metric u h) (u*h)))
    (pre : Γ ⊢[PRAAx] integralPreimage A p.g z.blocks u (two*f))
    (inv : Γ ⊢[PRAAx] integerMatrix (ratInv X (u*(two*f))) (u*(two*f)))
    (lin : Γ ⊢[PRAAx] isBlockAlgMat p.E p.a u u (two*f) z.motion)
    (iso : let h := two*f
           let W := traceForm (basisTraceGram p.E p.C h) z.metric u h
           let d := u*h
           Γ ⊢[PRAAx] matEq (metricGram W z.motion d d) W d d)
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
  ipra_rcases ok as ⟨cols,lift⟩
  let h := two*f
  let W := basisTraceGram p.E p.C h
  have width : Γ ⊢[PRAAx] u*h ≐ p.g*h+h+(z.blocks*h+z.blocks*h) := by
    ipra_rw [dim]; ipra_ring
  have nz := (z.chart.weighted W z.blocks h (u*h)).chart_nonzero width gram nw
  have move := isometry_nonzero nw iso
  have prod := transported_products (P := P) (T := W) pos dim hn pre inv
  dsimp only at prod
  rw [← chart,← motion] at prod
  have tests := prod nz move
  exact weighted_of_lattice metric field pos
    (.andI (.andI dim (.andI rows lin)) (.andI (.andI iso (.andI gram (.andI cols tests))) lift))

#print axioms lattice_nonsingular
#print axioms weighted_of_similarity

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram
