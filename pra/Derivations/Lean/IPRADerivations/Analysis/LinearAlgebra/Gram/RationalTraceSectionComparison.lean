import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceWeightedDifference

/-! # Compare two trace-plane actions over the same lattice

Only the graph equations enter the difference identity. The correction
matrices are local witnesses, so the two sections can be chosen
independently before comparing the projections. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 25000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockAlgebraDeterminant (isBlockAlgMat)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalIntegralBlocks (integer_basis_trace)
open RationalIntegralPlane
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalMetricGraph (trace_border)
open RationalMetricPairing (isometry_nonzero)
open RationalStarAlgebraTraceForm (basisTraceGram basisTraceGram_symmetric traceForm)
open RationalSymmetricFactorization (symmetric_positive_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p : TraceProgram n} {z : FrameModel n}
variable {u N h U V P K F coords : PTm n}

theorem section_comparison
    (field : Γ ⊢[PRAAx] p.fieldData h) (hn : Γ ⊢[PRAAx] le one N)
    (chart : z.chart = coordinates P N p.g z.blocks h)
    (pos : Γ ⊢[PRAAx] le one p.g) (dim : Γ ⊢[PRAAx] u ≐ p.g+one+(z.blocks+z.blocks))
    (sim : Γ ⊢[PRAAx] isBlockAlgMat p.E p.a one one h P)
    (lin : Γ ⊢[PRAAx] isBlockAlgMat p.E p.a u u h z.motion)
    (other : Γ ⊢[PRAAx] isBlockAlgMat p.E p.a u u h F)
    (first : z.hasSection Γ U p.g u h)
    (second : (z.changeMotion F coords).hasSection Γ V p.g u h) :
    let T := basisTraceGram p.E p.C h
    let G := lattice N p.g z.blocks h
    let W := traceForm T G u h
    let H := p.metric N h
    let b := (p.g+one)*h
    let k := p.g*h
    let d := u*h
    let a := z.blocks+z.blocks
    let t := z.changeMotion F coords
    (Γ ⊢[PRAAx] matEq (metricGram T P h h) (scaleMat (natCode N) T h h) h h) →
    (Γ ⊢[PRAAx] matEq (metricGram W z.motion d d) W d d) →
    (Γ ⊢[PRAAx] matEq (matMul z.motion K d d d) F d d) →
    ∃ L R : PTm n,
      Γ ⊢[PRAAx] isBlockAlgMat p.E p.a u u h G ⋏ integerMatrix G d ⋏
        isBlockAlgMat p.E p.a (p.g+one) u h (t.projected k h d) ⋏
        isBlockAlgMat p.E p.a u u h K ⋏ isBlockAlgMat p.E p.a a u h (t.constraints k h d) ⋏
        differenceIdentity (p.target N h) H U V (z.projected k h d) (t.projected k h d) W K
          (z.constraints k h d) (t.constraints k h d) L R d b (a*h) (a*h) := by
  intro T G W H b k d a t norm iso step
  obtain ⟨D, _, left⟩ := first
  obtain ⟨E, _, right⟩ := second
  refine ⟨z.graphFirst t T H V D k h d, z.graphSecond T H E k h d, ?_⟩
  unfold fieldData at field
  ipra_rcases field as ⟨alg,star,basis,ic,piv⟩
  have st := basisTraceGram_symmetric _ _ _ _ star
  have gram := lattice_chart pos dim st hn norm
  have linear := coordinates_linear N alg.andE₁.andE₁ pos dim sim
  rw [← chart] at gram linear
  have cmp := graph_difference (p := p) (z := z) (coords := coords) (N := N)
    left.andE₁ right.andE₁ step iso gram
  have cols : Γ ⊢[PRAAx] (p.g+one)*h ≐ p.g*h+h := by ipra_ring
  have rows : Γ ⊢[PRAAx] (z.blocks+z.blocks)*h ≐ z.blocks*h+z.blocks*h := by ipra_ring
  have raw := FrameModel.resize_difference cols rows cmp
  have link := difference_congr (trace_border T N p.g h) (matEq_refl _ _ _)
    (matEq_refl _ _ _) (matEq_refl _ _ _) (matEq_refl _ _ _) (matEq_refl _ _ _)
    (matEq_refl _ _ _) (matEq_refl _ _ _) (matEq_refl _ _ _) (matEq_refl _ _ _) raw
  ipra_rcases lattice_data N alg.andE₁.andE₁ pos dim as ⟨hg,ig,unit⟩
  have nt := symmetric_positive_nonzero T h st piv
  have nw := trace_nonsingular (integer_basis_trace star ic basis) ig nt unit
  have tr := FrameModel.linear_transition star.andE₁ lin other (isometry_nonzero nw iso) step
  have blocks := z.chart.graph_linearity star.andE₁.andE₁ linear.andE₁ linear.andE₂.andE₁
    linear.andE₂.andE₂.andE₁ other
  exact .andI hg (.andI ig (.andI blocks.andE₁ (.andI tr (.andI blocks.andE₂.andE₂ link))))

#print axioms section_comparison

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram
