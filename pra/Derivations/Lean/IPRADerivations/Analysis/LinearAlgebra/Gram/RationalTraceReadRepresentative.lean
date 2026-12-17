import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSectionRead
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceKernelDecomposition
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceCommonProjection

/-! # An original coordinate determines a representative modulo the standard columns -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.FrameModel

open_ipra
open RationalBlockTriangular (matAdd matAdd_comm matAdd_assoc matAdd_congr_matEq)
open RationalBlockTriangular (matNeg matAdd_neg_cancel matAdd_zero_left)
open RationalInnerInverse (on_kernel)
open RationalIntegralPlane
open RationalLocalExceptional (matMul_add_right matMul_neg_right)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {z : FrameModel n}
variable {P N g u h w X Z H J O : PTm n}

theorem reads_representative
    (chart : z.chart = coordinates P N g z.blocks h)
    (rank : Γ ⊢[PRAAx] le one g) (hn : Γ ⊢[PRAAx] le one N)
    (size : Γ ⊢[PRAAx] u ≐ g+one+(z.blocks+z.blocks))
    (common : let r := z.blocks*h
              Γ ⊢[PRAAx] z.sharedProjection (retain (monus g one*h) h (r+r)) H J O g u h (g*h))
    (read : Γ ⊢[PRAAx] z.reads X Z g u h w) :
    let r := z.blocks*h
    let d := u*h
    let b := (g+one)*h
    let E := insertPositive N (monus g one*h) h (r+r)
    let S := standardColumns (g*h) h r d
    Γ ⊢[PRAAx] matEq (matMul (matMul E O d (g*h) b) Z d b w)
      (matAdd (matMul S (matMul z.chart.dual X r d w) d r w) X d w) d w := by
  intro r d b E S
  have dim : Γ ⊢[PRAAx] d ≐ g*h+h+(z.blocks*h+z.blocks*h) := by unfold d; ipra_rw [size]; ipra_ring
  have keep := matEq_trans (on_kernel common.andE₂.andE₂ read.andE₂.andE₁)
    (matEq_trans (matMul_assoc O _ X (g*h) b d w) (matMul_congr_right O (g*h) b w read.andE₂.andE₂))
  refine matEq_trans (matMul_assoc E O Z d (g*h) b w)
    (matEq_trans (matMul_congr_right E d (g*h) w (matEq_symm keep)) ?_)
  have hz := read.andE₂.andE₁
  have hc := read.andE₁
  rw [chart] at hz hc ⊢
  exact matEq_trans (kernel_decomposition rank hn dim hz hc) (matAdd_comm X _ d w)

theorem add_representative {S D W L K d r : PTm n}
    (split : Γ ⊢[PRAAx] matEq W (matAdd (matMul S L d r w) D d w) d w)
    (read : Γ ⊢[PRAAx] matEq D (matAdd (matMul S K d r w) X d w) d w) :
    Γ ⊢[PRAAx] matEq W (matAdd (matMul S (matAdd L K r w) d r w) X d w) d w := by
  refine matEq_trans split (matEq_trans (matAdd_congr_matEq (matEq_refl _ d w) read) ?_)
  exact matEq_trans (matEq_symm (matAdd_assoc _ _ X d w))
    (matAdd_congr_matEq (matEq_symm (matMul_add_right S L K d r w)) (matEq_refl X d w))

theorem compare_representatives {S D W L K d r : PTm n}
    (left : Γ ⊢[PRAAx] matEq D (matAdd (matMul S L d r w) W d w) d w)
    (right : Γ ⊢[PRAAx] matEq D (matAdd (matMul S K d r w) X d w) d w) :
    Γ ⊢[PRAAx] matEq W (matAdd (matMul S (matAdd (matNeg L r w) K r w) d r w) X d w) d w := by
  refine add_representative ?_ right
  refine matEq_symm (matEq_trans (matAdd_congr_matEq (matMul_neg_right S L d r w) left) ?_)
  refine matEq_trans (matEq_symm (matAdd_assoc _ _ W d w)) ?_
  exact matEq_trans (matAdd_congr_matEq (matEq_trans (matAdd_comm _ _ d w)
    (matAdd_neg_cancel _ d w)) (matEq_refl W d w)) (matAdd_zero_left W d w)

#print axioms compare_representatives
#print axioms reads_representative
#print axioms add_representative

end LeanProofs.IPRA.Analysis.PairedDiscriminants.FrameModel
