import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSectionRead
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceJointProjection

/-! # Read the first motion on the joint projection kernel -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants

open_ipra
open RationalBlockRank (stack_zero unstack_zero)
open RationalBlockTriangular (matAdd zeroMat)
open RationalIntegralPlane (jointProjection)
open RationalMatrixAlgebra
open RationalMetricGraph (graph_on_columns)
open RationalStarAlgebraTraceForm (basisTraceGram)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p : TraceProgram n} {z : FrameModel n}
variable {U N u h Z w W : PTm n}

private theorem graph_read {V A B K Q d r k b : PTm n}
    (width : Γ ⊢[PRAAx] b ≐ k) (act : Γ ⊢[PRAAx] U ≐ V)
    (graph : Γ ⊢[PRAAx] matEq (matMul V A k k d) (matAdd B (matMul K Q k r d) k d) k d)
    (src : Γ ⊢[PRAAx] matEq (matMul A W b d w) Z b w)
    (ker : Γ ⊢[PRAAx] matEq (matMul Q W r d w) (zeroMat r w) r w) :
    Γ ⊢[PRAAx] matEq (matMul B W b d w) (matMul U Z b b w) b w := by
  ipra_rw [width] at src using [subst_matEq,subst_matMul]
  ipra_rw [width,act] using [subst_matEq,subst_matMul]
  exact graph_on_columns graph src ker

theorem TraceProgram.read_motion
    (act : Γ ⊢[PRAAx] U ≐ z.traceAction (basisTraceGram p.E p.C h) (p.g*h) h (u*h))
    (graph : Γ ⊢[PRAAx] p.weightedGraph z u N h)
    (src : Γ ⊢[PRAAx] z.reads W Z p.g u h w)
    (ker : let r := z.blocks*h
           let d := u*h
           Γ ⊢[PRAAx] matEq (matMul (jointProjection z.chart r h d) (matMul z.motion W d d w)
             (r+h) d w) (zeroMat (r+h) w) (r+h) w) :
    let d := u*h
    let b := (p.g+one)*h
    Γ ⊢[PRAAx] z.reads (matMul z.motion W d d w) (matMul U Z b b w) p.g u h w := by
  intro d b
  have dim : Γ ⊢[PRAAx] b ≐ p.g*h+h := by unfold b; ipra_ring
  have moved := unstack_zero ker
  have exc := FrameModel.exchange_zero (z := z) dim src.andE₂.andE₁ moved.andE₂
  have both := stack_zero src.andE₁ (matEq_trans
    (matMul_assoc z.chart.constraint z.motion W (z.blocks*h) d d w) moved.andE₁)
  have input := matEq_trans (matEq_symm exc.andE₁) src.andE₂.andE₂
  exact .andI moved.andE₁ (.andI moved.andE₂ (matEq_trans exc.andE₂
    (graph_read dim act graph.andE₁.andE₂ input both)))

#print axioms TraceProgram.read_motion

end LeanProofs.IPRA.Analysis.PairedDiscriminants
