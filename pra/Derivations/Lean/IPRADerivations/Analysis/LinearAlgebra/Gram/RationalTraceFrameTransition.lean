import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceFrameDifference
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceDifferenceCongr

/-! # Block linearity of the frame transition, projection and kernel -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.FrameModel

open_ipra
open RationalBlockAlgebraDeterminant (isBlockAlgMat isBlockAlgMat_congr_matEq isBlockAlgMat_ratInv
  isBlockAlgMat_matMul)
open RationalMatrixAlgebra
open RationalMetricPairing (isometry_nonzero)
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_left)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (isCommRatAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {E a h g u K F F' : PTm n}

theorem linear_transition (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (left : Γ ⊢[PRAAx] isBlockAlgMat E a u u h F)
    (right : Γ ⊢[PRAAx] isBlockAlgMat E a u u h F')
    (nz : Γ ⊢[PRAAx] nonzero (determinant F (u*h)))
    (step : Γ ⊢[PRAAx] matEq (matMul F K (u*h) (u*h) (u*h)) F' (u*h) (u*h)) :
    Γ ⊢[PRAAx] isBlockAlgMat E a u u h K := by
  let d := u*h
  have inv := isBlockAlgMat_ratInv alg left nz
  have recover := matEq_trans (matMul_congr_right (ratInv F d) d d d (matEq_symm step))
    (matEq_trans (matEq_symm (matMul_assoc _ F K d d d d))
      (matEq_trans (matMul_congr_left K d d d (ratInv_mul_left F d nz)) (matMul_id_left K d d)))
  exact isBlockAlgMat_congr_matEq recover (isBlockAlgMat_matMul alg.andE₁ inv right)

theorem graph_blocks {z : FrameModel n} {B J C w N cap P R : PTm n}
    (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (lin : Γ ⊢[PRAAx] z.chart.linear E a g z.blocks u h)
    (left : Γ ⊢[PRAAx] isBlockAlgMat E a u u h z.motion)
    (right : Γ ⊢[PRAAx] isBlockAlgMat E a u u h F')
    (ok : Γ ⊢[PRAAx] z.checksAt B J C (g*h) h (u*h) w N cap)
    (step : Γ ⊢[PRAAx] matEq (matMul z.motion K (u*h) (u*h) (u*h)) F' (u*h) (u*h))
    (im : Γ ⊢[PRAAx] matEq ((z.changeMotion F' z.coords).projected (g*h) h (u*h)) P
      ((g+one)*h) (u*h))
    (ker : Γ ⊢[PRAAx] matEq ((z.changeMotion F' z.coords).constraints (g*h) h (u*h)) R
      ((z.blocks+z.blocks)*h) (u*h)) :
    Γ ⊢[PRAAx] isBlockAlgMat E a (g+one) u h P ⋏ isBlockAlgMat E a u u h K ⋏
      isBlockAlgMat E a (z.blocks+z.blocks) u h R := by
  dsimp only [checksAt] at ok
  ipra_rcases ok as ⟨_,_,ng,_,iso,_⟩
  have blocks := z.chart.graph_linearity alg.andE₁ lin.andE₁ lin.andE₂.andE₁ lin.andE₂.andE₂.andE₁ right
  exact .andI (isBlockAlgMat_congr_matEq im blocks.andE₁)
    (.andI (linear_transition alg left right (isometry_nonzero ng iso) step)
      (isBlockAlgMat_congr_matEq ker blocks.andE₂.andE₂))

#print axioms linear_transition
#print axioms graph_blocks

end LeanProofs.IPRA.Analysis.PairedDiscriminants.FrameModel
