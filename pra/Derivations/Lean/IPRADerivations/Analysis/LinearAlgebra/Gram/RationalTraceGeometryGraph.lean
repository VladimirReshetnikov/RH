import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceWeightedFrame

/-! # Recover the graph before pricing the integral section

The original product already controls invertibility of the weighted
section. No clearing scale, index bound or lift tests are needed to
identify the induced action. -/

set_option autoImplicit false
set_option maxHeartbeats 990000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram

open_ipra
open RationalIntegralBlocks (integer_basis_trace)
open RationalMatrixAlgebra
open RationalMetricGraph
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (basisTraceGram basisTraceGram_symmetric traceForm)
open RationalSymmetricFactorization (symmetric_positive_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p : TraceProgram n} {z : FrameModel n} {u N h B w : PTm n}

theorem graph_of_geometry (hn : Γ ⊢[PRAAx] le one N) (field : Γ ⊢[PRAAx] p.fieldData h)
    (nw : Γ ⊢[PRAAx] nonzero (determinant (traceForm (basisTraceGram p.E p.C h) z.metric u h) (u*h)))
    (lin : Γ ⊢[PRAAx] p.linear z u h)
    (geo : Γ ⊢[PRAAx] p.frameGeometry z B u w N h) :
    Γ ⊢[PRAAx] p.weightedGraph z u N h := by
  let T := basisTraceGram p.E p.C h
  let d := u*h
  let k := p.g*h
  let r := z.blocks*h
  let x := z.chart.weighted T z.blocks h d
  dsimp only [frameGeometry,columnGeometry,activeColumns] at geo
  ipra_rcases geo as ⟨iso,gram,⟨_,_,_,prod⟩,top,bot⟩
  unfold linear at lin
  ipra_rcases lin as ⟨size,rows,move⟩
  unfold fieldData at field
  ipra_rcases field as ⟨_,star,basis,conj,pos⟩
  have dim : Γ ⊢[PRAAx] u*h ≐ p.g*h+h+(z.blocks*h+z.blocks*h) := by ipra_rw [size]; ipra_ring
  have nt := symmetric_positive_nonzero T h (basisTraceGram_symmetric p.E p.a p.C h star) pos
  have nh := trace_border_nonzero p.g hn nt
  have nz := x.chart_nonzero dim gram nw
  have det := z.chart.weighted_invertible z.motion dim nt nz prod
  have im := (z.chart.weighted_product z.motion dim (integer_basis_trace star conj basis) nz top bot).andE₁
  have data := x.product_index dim nw iso nh gram det im
  have inv := data.andE₂.andE₂.andE₁
  dsimp only [x] at inv
  rw [z.weighted_projection T k h d] at inv
  exact (z.chart.weighted_map (z.traceHead T k h d) star.andE₁ rows move nt iso gram nh
    data.andE₂.andE₁ inv).andE₂

#print axioms graph_of_geometry

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram
