import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceReadDisplacements
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceCommonSection
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceTransitionRepresentative
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceComparison

/-! # Solve the transition image test from the two weighted frames

Both directions use the same ordered difference in the scan. The tests
of the departing side and the section of the arriving side suffice. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram

open_ipra
open RationalBlockMatrices (vcatMat)
open RationalBlockRank (stack_zero unstack_zero)
open RationalBlockTriangular (zeroMat matAdd_neg_cancel)
open RationalIntegralPlane
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub matMul_sub_left matSub_congr_matEq)
open RationalMetricPairing (matEq_of_matSub_zero)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (basisTraceGram)
open TraceDiagram.FrameMaps (fits fits_of_lifts)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p : TraceProgram n} {z y : FrameModel n}
variable {U V U₀ V₀ P N A u h H J O M C D m L : PTm n}

private theorem order_kernel {Z R b e w : PTm n}
    (order : (U₀ = U ∧ V₀ = V) ∨ (U₀ = V ∧ V₀ = U))
    (ker : Γ ⊢[PRAAx] matEq (matMul (vcatMat (matSub U₀ V₀ b b) R b e b) Z (b+e) b w)
      (zeroMat (b+e) w) (b+e) w) :
    Γ ⊢[PRAAx] matEq (matMul (vcatMat (matSub U V b b) R b e b) Z (b+e) b w)
      (zeroMat (b+e) w) (b+e) w := by
  rcases order with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ker
  have both := unstack_zero ker
  have same := matEq_of_matSub_zero (matEq_trans (matEq_symm (matMul_sub_left _ _ Z b b w)) both.andE₁)
  refine stack_zero (matEq_trans (matMul_sub_left _ _ Z b b w) ?_) both.andE₂
  exact matEq_trans (matSub_congr_matEq (matEq_refl _ b w) same) (matAdd_neg_cancel _ b w)

theorem joint_transition (s : Side n) {x v : FrameLift n}
    (order : (U₀ = U ∧ V₀ = V) ∨ (U₀ = V ∧ V₀ = U))
    (chart : z.chart = coordinates P N p.g z.blocks h)
    (same : y.chart = z.chart) (blocks : y.blocks = z.blocks)
    (motion : z.motion = matMul (positiveAction A N p.g z.blocks h) x.matrix (u*h) (u*h) (u*h))
    (other : y.motion = matMul (positiveAction A N p.g z.blocks h) v.matrix (u*h) (u*h) (u*h))
    (rank : Γ ⊢[PRAAx] le one p.g) (hn : Γ ⊢[PRAAx] le one N)
    (size : Γ ⊢[PRAAx] u ≐ p.g+one+(z.blocks+z.blocks))
    (nz : Γ ⊢[PRAAx] nonzero (determinant (positiveAction A N p.g z.blocks h) (u*h)))
    (common : let r := z.blocks*h
              Γ ⊢[PRAAx] z.sharedProjection (retain (monus p.g one*h) h (r+r)) H J O p.g u h (p.g*h))
    (hm : Γ ⊢[PRAAx] le one M)
    (left : Γ ⊢[PRAAx] x.reduced C M (u*h)) (right : Γ ⊢[PRAAx] v.reduced C M (u*h))
    (field : Γ ⊢[PRAAx] p.fieldData h) (action : Γ ⊢[PRAAx] p.action N h U)
    (act : Γ ⊢[PRAAx] U ≐ z.traceAction (basisTraceGram p.E p.C h) (p.g*h) h (u*h))
    (graph : Γ ⊢[PRAAx] p.weightedGraph z u N h)
    (act' : Γ ⊢[PRAAx] V ≐ y.traceAction (basisTraceGram p.E p.C h) (p.g*h) h (u*h))
    (graph' : Γ ⊢[PRAAx] p.weightedGraph y u N h)
    (vol : Γ ⊢[PRAAx] p.weightedVolume y D u m N h L) :
    let r := z.blocks*h
    let d := u*h
    let b := (p.g+one)*h
    let E := insertPositive N (monus p.g one*h) h (r+r)
    let F := x.project (jointProjection z.chart r h d) (r+h) d
    Γ ⊢[PRAAx] fits v.matrix (p.g*h) h r (p.side s U N h) E F (v.quotient x d)
      O (p.metric N h) U₀ V₀ b (p.g*h) (r+h) (two*h) d := by
  intro r d b E F
  refine fits_of_lifts hm left right ?_
  intro S R₀ k W K Z ker kill split
  obtain ⟨B, read⟩ := common_section hn field action act' graph' vol (order_kernel order kill)
  unfold FrameModel.reads FrameModel.original at read
  rw [blocks, same, other] at read
  obtain ⟨I, R, rep⟩ := read_displacements (Y := v.matrix) (B := B) chart motion rank hn size nz
    common act graph read ker split
  exact ⟨B, I, R, rep⟩

#print axioms joint_transition

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram
