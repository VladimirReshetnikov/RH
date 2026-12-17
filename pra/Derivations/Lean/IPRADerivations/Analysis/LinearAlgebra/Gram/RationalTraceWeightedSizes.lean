import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceWeightedSection

/-! # The two size tests of a weighted chart use the original product -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram

open_ipra
open RationalIntegralBlocks (integer_basis_trace integer_vcat integer_neg integer_adjoint)
open RationalDeterminantPrimeIntegral (integerMatrix subst_integerMatrix)
open RationalStarAlgebraTraceForm (starAdjoint)
open RationalMatrixAlgebra
open RationalMetricGraph
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (basisTraceGram basisTraceGram_symmetric)
open RationalSymmetricFactorization (symmetric_positive_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open RationalMetricPairing (isometry_nonzero)
open RationalPrimeValuation (subst_nonzero)
open RationalScalarDeterminantGaussianEmbedding (subst_determinant)
open RationalMatrixTraceAndProjectors (subst_metricGram)
open private real_for from IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceChartSizes

variable {p : TraceProgram n} {z : FrameModel n} {B u w N f J i : PTm n}

theorem weighted_sizes (hf : Γ ⊢[PRAAx] le one f) (hn : Γ ⊢[PRAAx] le one N)
    (field : Γ ⊢[PRAAx] p.fieldData (two*f))
    (real : Γ ⊢[PRAAx] p.realData N f J i)
    (frame : Γ ⊢[PRAAx] p.weightedFrame z B u w N (two*f))
    (graph : Γ ⊢[PRAAx] p.weightedGraph z u N (two*f)) :
    let h := two*f
    let T := basisTraceGram p.E p.C h
    let U := z.traceAction T (p.g*h) h (u*h)
    let m := z.fullMinor (p.g*h) h (u*h) N
    Γ ⊢[PRAAx] p.action N h U ⋏ le one m ⋏
      (p.moving U N h).sizes h N (pw N h * p.chartTerm z u N h) m := by
  intro h T U m
  let s := p.moving U N h
  let y := z.chart
  let r := z.blocks*h
  let k := p.g*h
  let d := u*h
  let Y := y.pulled z.motion k h d r
  let M := y.products Y N h r d
  dsimp only [weightedFrame,frameGeometry,columnGeometry,activeColumns] at frame
  ipra_rcases frame as ⟨lin,_,ig,unit,_,iso,gram,⟨_,_,_,prod⟩,top,bot⟩
  unfold linear at lin
  ipra_rcases lin as ⟨dim,rows,motion⟩
  unfold fieldData at field
  ipra_rcases field as ⟨alg,star,basis,conj,pos⟩
  have hh := Common.one_le_mul _ _ Common.one_le_two hf
  have size : Γ ⊢[PRAAx] u*h ≐ p.g*h+h+(z.blocks*h+z.blocks*h) := by ipra_rw [dim]; ipra_ring
  have nt := symmetric_positive_nonzero T h (basisTraceGram_symmetric p.E p.a p.C h star) pos
  have it := integer_basis_trace star conj basis
  have nw := trace_nonsingular it ig nt unit
  have nx := (y.weighted T z.blocks h d).chart_nonzero size gram nw
  have ny := (y.weighted_seed size nx).andE₁
  have image := y.frame_pull (y.seed_frame size ny) nw iso
  unfold Coordinates.linear at rows
  ipra_rcases rows as ⟨hp,hn₀,hc,hd⟩
  have seed := y.seed_field dim star.andE₁ (y.chart_field dim hp hn₀ hc hd) ny
  have hy := Coordinates.pull_field star.andE₁ motion (isometry_nonzero nw iso) seed
  have width : Γ ⊢[PRAAx] (z.blocks+one)*h ≐ z.blocks*h+h := by ipra_ring
  have prod' : Γ ⊢[PRAAx] nonzero (determinant M ((z.blocks+one)*h)) := by
    ipra_rw [width] using [subst_nonzero,subst_determinant]
    exact prod
  have im : Γ ⊢[PRAAx] integerMatrix M ((z.blocks+one)*h) := by
    ipra_rw [width] using [subst_integerMatrix]
    exact integer_vcat top (integer_neg bot)
  let P := starAdjoint T M (z.blocks+one) (z.blocks+one) h
  have ip := integer_adjoint star nt conj (y.products_field N star.andE₁.andE₁ hc hn₀ hy) im
  have rep : Γ ⊢[PRAAx] s.integralProduct M P z.blocks h :=
    .andI im (.andI ip (.andI prod' (matEq_refl P _ _)))
  dsimp only [weightedGraph] at graph
  ipra_rcases graph as ⟨map,block⟩
  ipra_rcases TracePair.moving_pair hn alg star nt it block map.andE₁ as ⟨reg,herm,move⟩
  have sizes := s.graph_product_sizes y (y.compose z.motion k h d r) hh (le_refl one) (.eqRefl (p.g+one))
    reg herm real.andE₁ (trace_border_nonzero p.g hn nt) (real_for U real) hc hn₀ hy rep
    (one_mul _) (one_mul _) move image map.andE₂
  refine .andI (.andI block ?_) sizes
  have cols : Γ ⊢[PRAAx] (p.g+one)*h ≐ p.g*h+h := by ipra_ring
  ipra_rw [cols] using [subst_matEq,subst_metricGram]
  exact map.andE₁

#print axioms weighted_sizes

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram
