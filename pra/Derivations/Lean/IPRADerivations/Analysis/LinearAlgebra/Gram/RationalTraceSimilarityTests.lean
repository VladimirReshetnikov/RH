import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceGeometryGraph
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSourceRank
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
open RationalIntegralBlocks (integer_basis_trace integer_identity)
open RationalIntegralPlane (source_columns source_products sourcePair sourceProducts positiveAction)
open RationalPrimeValuationOrder (nonzero_of_rationalEq)
open RationalIntegralPlane (integralPreimage lattice_data transported_products)
open RationalMatrixAlgebra (matEq matMul matEq_trans determinant_congr_matEq
  identityMat matMul_id_right matEq_symm)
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

def motionTests (p : TraceProgram n) (l : TraceLift n) (x : CutData n) (c : TraceLift.Corrections n)
    (z : FrameModel n) (U O u N f X : PTm n) :=
  let h := two*f
  let M := sourceProducts X N p.g z.blocks h (u*h)
  nonzero (determinant M (z.blocks*h+h)) ⋏ p.productGeometry l x c z U O u N f M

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

theorem frame_of_similarity (metric : z.metric = lattice N p.g z.blocks (two*f))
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
    (basis : s.columns = sourcePair X (p.g*(two*f)) (two*f) (z.blocks*(two*f)) (u*(two*f)))
    (count : s.width = z.blocks*(two*f)+z.blocks*(two*f))
    (coords : z.coords = identityMat s.width)
    (idx : Γ ⊢[PRAAx] x.index ≐ pw N (two*f))
    (det : let h := two*f
           Γ ⊢[PRAAx] nonzero (determinant (sourceProducts X N p.g z.blocks h (u*h)) (z.blocks*h+h))) :
    let h := two*f
    let r := z.blocks*h
    let Y := z.chart.pulled z.motion (p.g*h) h (u*h) r
    Γ ⊢[PRAAx] p.weightedFrame z s.columns u s.width N h ⋏ p.weightedGraph z u N h ⋏
      x.index ≐ z.clearedIndex s.columns (u*h) s.width N h ⋏
      matEq (z.chart.products Y N h r (u*h)) (sourceProducts X N p.g z.blocks h (u*h)) (r+h) (r+h) := by
  dsimp only
  have dim : Γ ⊢[PRAAx] u ≐ p.g+one+(z.blocks+z.blocks) := by rw [size]; exact .eqRefl _
  have star := field.andE₂.andE₁
  have T := basisTraceGram_symmetric p.E p.a p.C (two*f) star
  have rows := coordinates_linear N star.andE₁.andE₁ pos dim norm.andE₁
  have gram := lattice_chart pos dim T hn norm.andE₂
  rw [← chart] at rows gram
  rw [← metric] at gram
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
  have good := nonzero_of_rationalEq det (determinant_congr_matEq _ _ _ eq)
  have nt := symmetric_positive_nonzero W h T field.andE₂.andE₂.andE₂.andE₂
  have rank := z.chart.weighted_pair_rank width nw iso nt gram good src.andE₂
  have index : Γ ⊢[PRAAx] z.clearedIndex s.columns (u*h) s.width N h ≐ pw N h := by
    unfold FrameModel.clearedIndex FrameModel.index
    rw [coords,count,basis]
    exact (congrMul (.eqRefl _) (RationalMetricGraph.identity_column_index rank)).eqTrans
      (Common.mul_one_right _)
  have active : Γ ⊢[PRAAx] p.activeColumns z s.columns u s.width N h := by
    unfold activeColumns
    rw [coords,count,basis]
    have span := matMul_id_right (Γ := Γ) (sourcePair X (p.g*h) h (z.blocks*h) (u*h))
      (u*h) (z.blocks*h+z.blocks*h)
    exact .andI (integer_identity _) (.andI (le_congr rank.eqSymm (.eqRefl _) (le_refl _))
      (.andI (matEq_trans src.andE₂ (matEq_symm span)) good))
  have linear : Γ ⊢[PRAAx] p.linear z u h := .andI dim (.andI rows lin)
  have geo : Γ ⊢[PRAAx] p.frameGeometry z s.columns u s.width N h :=
    .andI iso (.andI gram (.andI active tests))
  have sym := RationalMetricGraph.Coordinates.chart_symmetric
    (RationalMetricGraph.trace_symmetric p.g T) (RationalMetricGraph.scale_symmetric _ T) gram
  have data := lattice_data N star.andE₁.andE₁ pos dim
  rw [← metric] at data
  exact .andI (.andI linear (.andI data.andE₁ (.andI data.andE₂.andE₁
    (.andI data.andE₂.andE₂ (.andI sym geo))))) (.andI (graph_of_geometry hn field nw linear geo)
      (.andI (idx.eqTrans index.eqSymm) eq))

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
    (basis : s.columns = sourcePair X (p.g*(two*f)) (two*f) (z.blocks*(two*f)) (u*(two*f)))
    (count : s.width = z.blocks*(two*f)+z.blocks*(two*f))
    (coords : z.coords = identityMat s.width)
    (idx : Γ ⊢[PRAAx] x.index ≐ pw N (two*f))
    (det : let h := two*f
           Γ ⊢[PRAAx] nonzero (determinant (sourceProducts X N p.g z.blocks h (u*h)) (z.blocks*h+h)))
    (build : (Γ ⊢[PRAAx] p.weightedGraph z u N (two*f)) →
      (Γ ⊢[PRAAx] p.motionTests l x c z U O u N f X)) :
    Γ ⊢[PRAAx] p.weightedTests l x c z s U O u N f := by
  have facts := frame_of_similarity (x := x) (s := s) metric chart size field pos hn norm
    motion shape nx nw pre inv lin iso basis count coords idx det
  ipra_rcases facts as ⟨frame,graph,index,eq⟩
  exact .andI frame (lift_of_product eq index (build graph).andE₂)

#print axioms frame_of_similarity
#print axioms lattice_nonsingular
#print axioms weighted_of_similarity

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram
