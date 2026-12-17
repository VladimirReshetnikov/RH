import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSourceSizes
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSourceProducts
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTracePositiveAction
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
open RationalIntegralBlocks (integer_basis_trace integerRect)
open RationalIntegralProjection (rank)
open RationalIntegralPlane (source_columns source_products sourcePair sourceProducts positiveAction)
open RationalPrimeValuationOrder (nonzero_of_rationalEq)
open RationalIntegralPlane (integralPreimage lattice_data transported_products)
open RationalMatrixAlgebra (matEq matMul matEq_trans determinant_congr_matEq)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalMetricPairing (isometry_nonzero)
open RationalPositiveDefiniteInverse (ratInv)
open RationalSymmetricFactorization (symmetric_positive_nonzero)
open RationalMatrixTraceAndProjectors (metricGram)
open RationalStarAlgebraTraceForm (basisTraceGram basisTraceGram_symmetric traceForm)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p : TraceProgram n} {z : FrameModel n}
variable {l : TraceLift n} {x : CutData n} {c : TraceLift.Corrections n} {s : FrameInput n}
variable {U O u N f P A B X : PTm n}

def similarity (p : TraceProgram n) (P N h : PTm n) :=
  RationalCoupled.traceSimilarity p.E p.a p.C P N h

def sourceActive (p : TraceProgram n) (X : PTm n) (z : FrameModel n) (B u w N h : PTm n) :=
  let d := u*h
  let r := z.blocks*h
  let a := r+r
  integerRect z.coords w a ⋏ le (rank B d w) a ⋏
    matEq (sourcePair X (p.g*h) h r d) (matMul B z.coords d w a) d a ⋏
    nonzero (determinant (sourceProducts X N p.g z.blocks h d) (r+h))

def motionTests (p : TraceProgram n) (l : TraceLift n) (x : CutData n) (c : TraceLift.Corrections n)
    (z : FrameModel n) (s : FrameInput n) (U O u N f X : PTm n) :=
  let h := two*f
  let M := sourceProducts X N p.g z.blocks h (u*h)
  p.sourceActive X z s.columns u s.width N h ⋏ p.productGeometry l x c z s U O u N f M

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
    (shape : A = positiveAction B N p.g z.blocks (two*f))
    (nx : Γ ⊢[PRAAx] nonzero (determinant X (u*(two*f))))
    (nw : let h := two*f
          Γ ⊢[PRAAx] nonzero (determinant (traceForm (basisTraceGram p.E p.C h) z.metric u h) (u*h)))
    (pre : Γ ⊢[PRAAx] integralPreimage A p.g z.blocks u (two*f))
    (inv : Γ ⊢[PRAAx] integerMatrix (ratInv X (u*(two*f))) (u*(two*f)))
    (lin : Γ ⊢[PRAAx] isBlockAlgMat p.E p.a u u (two*f) z.motion)
    (iso : let h := two*f
           let W := traceForm (basisTraceGram p.E p.C h) z.metric u h
           let d := u*h
           Γ ⊢[PRAAx] matEq (metricGram W z.motion d d) W d d)
    (ok : Γ ⊢[PRAAx] p.motionTests l x c z s U O u N f X) :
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
  have pulled := source_columns (A := B) (B := RationalIntegralPlane.correction B N (monus p.g one*h) (p.g*h) h)
    (P := P) (N := N) (T := W) pos width nx
  dsimp only at pulled
  unfold positiveAction at shape
  rw [← chart,← shape,← motion] at pulled
  have src := pulled nz move
  have eq := source_products P pos width hn src.andE₁
  dsimp only at eq
  rw [← chart] at eq
  dsimp only [sourceActive] at cols
  ipra_rcases cols as ⟨coords,ranked,pair,det⟩
  have active : Γ ⊢[PRAAx] p.activeColumns z s.columns u s.width N h :=
    .andI coords (.andI ranked (.andI (matEq_trans src.andE₂ pair)
      (nonzero_of_rationalEq det (determinant_congr_matEq _ _ _ eq))))
  exact weighted_of_lattice metric field pos
    (.andI (.andI dim (.andI rows lin)) (.andI (.andI iso (.andI gram (.andI active tests))) (lift_of_product eq lift)))

#print axioms lattice_nonsingular
#print axioms weighted_of_similarity

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram
