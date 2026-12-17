import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceWeightedChecks
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceWeightedDifference

/-! # Read the weighted mixed identity on the split lift matrices -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram

open_ipra
open RationalBlockAlgebraDeterminant (isBlockAlgMat isBlockAlgMat_congr_matEq)
open RationalIntegralBlocks (integer_basis_trace)
open RationalMatrixAlgebra
open RationalMetricGraph (trace_border)
open RationalMetricPairing (isometry_nonzero)
open RationalStarAlgebraTraceForm (basisTraceGram basisTraceGram_symmetric traceForm)
open RationalSymmetricFactorization (symmetric_positive_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p : TraceProgram n} {z : FrameModel n} {u N f U V O K F coords : PTm n}
variable {l l' : TraceLift n} {x x' : CutData n} {c c' : TraceLift.Corrections n}
variable {s s' : FrameInput n}

theorem weighted_comparison (field : Γ ⊢[PRAAx] p.fieldData (two*f))
    (left : Γ ⊢[PRAAx] p.weightedTests l x c z s U O u N f)
    (right : Γ ⊢[PRAAx] p.weightedTests l' x' c' (z.changeMotion F coords) s' V O u N f)
    (first : Γ ⊢[PRAAx] p.weightedGraph z u N (two*f))
    (second : Γ ⊢[PRAAx] p.weightedGraph (z.changeMotion F coords) u N (two*f)) :
    let h := two*f
    let T := basisTraceGram p.E p.C h
    let H := p.metric N h
    let W := traceForm T z.metric u h
    let b := (p.g+one)*h
    let k := p.g*h
    let d := u*h
    let a := z.blocks+z.blocks
    let t := z.changeMotion F coords
    let m := l.fromWeighted z T p.g u h
    let n := l'.fromWeighted t T p.g u h
    (Γ ⊢[PRAAx] l.m+l.k ≐ d) → (Γ ⊢[PRAAx] l'.m+l'.k ≐ d) →
    (Γ ⊢[PRAAx] matEq (matMul z.motion K d d d) F d d) →
    (Γ ⊢[PRAAx] isBlockAlgMat p.E p.a (p.g+one) u h (n.image b) ⋏
      isBlockAlgMat p.E p.a u u h K ⋏ isBlockAlgMat p.E p.a a u h n.kernel ⋏
      differenceIdentity (p.target N h) H U V (m.image b) (n.image b) W K m.kernel n.kernel
        (z.traceFirst t T H k h d) (z.traceSecond t T H k h d) d b (a*h) (a*h)) := by
  intro h T H W b k d a t m n width width' step
  have cols : Γ ⊢[PRAAx] (p.g+one)*h ≐ p.g*h+h := by ipra_ring
  have rows : Γ ⊢[PRAAx] (z.blocks+z.blocks)*h ≐ z.blocks*h+z.blocks*h := by ipra_ring
  have maps := l.weighted_maps z T p.g u h width
  have maps' := l'.weighted_maps t T p.g u h width'
  have raw := FrameModel.resize_difference cols rows (weighted_difference left.andE₁ first second step)
  have act := left.andE₂.andE₂.andE₁
  have act' := right.andE₂.andE₂.andE₁
  have link := difference_congr (trace_border T N p.g h) (matEq_refl _ _ _) (matEq_of_eq act.eqSymm)
    (matEq_of_eq act'.eqSymm) maps.andE₁ maps'.andE₁ (matEq_refl _ _ _) (matEq_refl _ _ _)
    maps.andE₂ maps'.andE₂ raw
  have frame := left.andE₁
  have motion := right.andE₁.andE₁.andE₂.andE₂
  dsimp only [weightedFrame,frameGeometry] at frame
  ipra_rcases frame as ⟨lin,_,ig,unit,_,iso,_⟩
  unfold fieldData at field
  ipra_rcases field as ⟨_,star,basis,conj,pos⟩
  have nt := symmetric_positive_nonzero T h (basisTraceGram_symmetric p.E p.a p.C h star) pos
  have nw := trace_nonsingular (integer_basis_trace star conj basis) ig nt unit
  have tr := FrameModel.linear_transition star.andE₁ lin.andE₂.andE₂ motion (isometry_nonzero nw iso) step
  have chart := lin.andE₂.andE₁
  have blocks := z.chart.graph_linearity star.andE₁.andE₁ chart.andE₁ chart.andE₂.andE₁
    chart.andE₂.andE₂.andE₁ motion
  exact .andI (isBlockAlgMat_congr_matEq maps'.andE₁ blocks.andE₁)
    (.andI tr (.andI (isBlockAlgMat_congr_matEq maps'.andE₂ blocks.andE₂.andE₂) link))

#print axioms weighted_comparison

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram
