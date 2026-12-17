import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceWeightedFrame

/-! # One weighted chart supplies the graph and the integral volume bound -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram

open_ipra
open RationalIntegralBlocks (integerRect integer_basis_trace)
open RationalMatrixAlgebra
open RationalMetricGraph
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (basisTraceGram basisTraceGram_symmetric)
open RationalSymmetricFactorization (symmetric_positive_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {p : TraceProgram n} {z : FrameModel n} {B u w N h L : PTm n}

theorem weighted_section
    (hh : Γ ⊢[PRAAx] le one h) (hn : Γ ⊢[PRAAx] le one N)
    (field : Γ ⊢[PRAAx] p.fieldData h)
    (pow : Γ ⊢[PRAAx] unitTop p.E h)
    (ib : Γ ⊢[PRAAx] integerRect B (u*h) w)
    (scale : Γ ⊢[PRAAx] pw L two ≐ pw (magnitude (determinant (basisTraceGram p.E p.C h) h)) (p.g+one))
    (frame : Γ ⊢[PRAAx] p.weightedFrame z B u w N h) :
    Γ ⊢[PRAAx] p.weightedGraph z u N h ⋏ p.weightedVolume z B u w N h L := by
  let T := basisTraceGram p.E p.C h
  let d := u*h
  let k := p.g*h
  let X := z.traceHead T k h d
  dsimp only [weightedFrame,frameGeometry,columnGeometry,activeColumns] at frame
  ipra_rcases frame as ⟨lin,hg,ig,unit,sym,iso,gram,⟨ic,upper,columns,prod⟩,top,bot⟩
  unfold linear at lin
  ipra_rcases lin as ⟨size,rows,move⟩
  unfold fieldData at field
  ipra_rcases field as ⟨alg,star,basis,conj,pos⟩
  have nt := symmetric_positive_nonzero T h (basisTraceGram_symmetric p.E p.a p.C h star) pos
  have nw := trace_nonsingular (integer_basis_trace star conj basis) ig nt unit
  have nh := trace_border_nonzero p.g hn nt
  have small := le_congr (.eqRefl _) unit (le_refl _)
  have volume := z.chart.weighted_frame_estimate hn size alg star conj basis pow hh hg ig
    small ib nt sym nw iso rows move ic upper columns nh gram prod top bot scale
  rw [z.weighted_projection T k h d] at volume
  ipra_rcases volume as ⟨iv,ker,inv,_,index,limit⟩
  have data := z.chart.weighted_map X star.andE₁ rows move nt iso gram nh ker inv
  exact .andI data.andE₂ (.andI iv (.andI data.andE₁ (.andI inv (.andI index limit))))

#print axioms weighted_section

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram
