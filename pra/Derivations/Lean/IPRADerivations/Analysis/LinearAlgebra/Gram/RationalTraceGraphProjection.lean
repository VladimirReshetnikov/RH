import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceCommonProjection
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGraphAgreement

/-! # Preserve the metric and the retraction on a graph

After imposing the extra tests, the original projection and image
both factor through the bottom coordinate of the graph. -/

set_option autoImplicit false
set_option maxHeartbeats 780000

namespace LeanProofs.IPRA.Analysis.RationalGraphKernel

open_ipra
open RationalBlockMatrices (vcatMat)
open RationalBlockPartitions (lower)
open RationalInnerInverse (agrees kernel kernel_zero on_kernel)
open RationalIntegralBlocks (integerRect integer_hcat integer_zero)
open RationalKernelGram (sameRestriction)
open RationalLiftChainExchange (metricGram_congr_matEq metricGram_right_factor)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)

variable {n : ℕ} {Γ : List (Fm PTm n)} {Q a d E D b e W j H J O : PTm n}

theorem pad_gram (P H K b m d w : PTm n) :
    let V := matMul (lower m d) K d (m+d) w
    Γ ⊢[PRAAx] matEq (metricGram (metricGram H (pad P b m d) b (m+d)) K (m+d) w)
      (metricGram (metricGram H P b d) V d w) w w := by
  intro V
  exact matEq_trans (matEq_symm (metricGram_right_factor H _ K b (m+d) w))
    (matEq_trans (metricGram_congr_matEq (matEq_refl H b b) (pad_mul P K b m d w))
      (metricGram_right_factor H P V b d w))

theorem pad_projection (L m : PTm n)
    (ok : let T := vcatMat Q (matMul E D e b d) a e d
          Γ ⊢[PRAAx] integerRect W j d ⋏
            sameRestriction (metricGram H D b d) (metricGram J W j d) T (a+e) d ⋏
            agrees W (matMul O D j b d) T j (a+e) d) :
    let T := tested Q L E D a e b m d
    let U := pad W j m d
    let P := pad D b m d
    Γ ⊢[PRAAx] integerRect U j (m+d) ⋏
      sameRestriction (metricGram H P b (m+d)) (metricGram J U j (m+d)) T (m+a+e) (m+d) ⋏
      agrees U (matMul O P j b (m+d)) T j (m+a+e) (m+d) := by
  intro T U P
  let K := kernel T (m+a+e) (m+d)
  have ker := (read_tested (Γ := Γ) (kernel_zero T (m+a+e) (m+d))).andE₂
  have gram := RationalKernelGram.on_kernel ok.andE₂.andE₁ ker
  have proj := on_kernel ok.andE₂.andE₂ ker
  refine .andI (integer_hcat (integer_zero j m) ok.andE₁) (.andI ?_ ?_)
  · exact matEq_trans (pad_gram D H K b m d (m+d))
      (matEq_trans gram (matEq_symm (pad_gram W J K j m d (m+d))))
  exact matEq_trans (pad_mul W K j m d (m+d))
    (matEq_trans proj (matEq_symm (pad_product O D K j b m d (m+d))))

#print axioms pad_gram
#print axioms pad_projection

end LeanProofs.IPRA.Analysis.RationalGraphKernel
