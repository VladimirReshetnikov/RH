import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMetricGramOrder

/-! # Gram identities on the kernel of a system of equations

The correction Qᵀ L + Lᵀ Q vanishes on any family of columns killed by Q.
The forms need not be symmetric or positive definite. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalKernelGram

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalBlockTriangular (matAdd matAdd_congr_matEq matAdd_zero_right
  matMul_zero_left matMul_zero_right transpose_zeroMat zeroMat)
open RationalDeterminantOrder (metricGram_add_metric)
open RationalLiftChainExchange (metricGram_congr_matEq metricGram_right_factor)
open RationalLocalOptimalCarry (transpose_matMul transpose_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)

variable {n : ℕ} {Γ : List (Fm PTm n)} {Q V d c p : PTm n}

theorem correction_zero (L : PTm n) (ker : Γ ⊢[PRAAx] matEq (matMul Q V d c p) (zeroMat d p) d p) :
    Γ ⊢[PRAAx] matEq (metricGram (matAdd (matMul (transpose Q d c) L c d c)
      (matMul (transpose L d c) Q c d c) c c) V c p) (zeroMat p p) p p := by
  let T := transpose V c p
  have adj := matEq_trans (matEq_symm (transpose_matMul Q V d c p))
    (matEq_trans (transpose_congr_matEq ker) (transpose_zeroMat d p))
  have left := matEq_trans (matEq_symm (matMul_assoc T (transpose Q d c) L p c d c))
    (matEq_trans (matMul_congr_left L p d c adj) (matMul_zero_left p d c L))
  have right := matEq_trans (matMul_assoc (transpose L d c) Q V c d c p)
    (matEq_trans (matMul_congr_right _ c d p ker) (matMul_zero_right c d p _))
  refine matEq_trans (metricGram_add_metric _ _ V c p) ?_
  refine matEq_trans (matAdd_congr_matEq ?_ ?_) (matAdd_zero_right (zeroMat p p) p p)
  · exact matEq_trans (matMul_congr_left V p c p left) (matMul_zero_left p c p V)
  · exact matEq_trans (matMul_assoc T _ V p c c p)
      (matEq_trans (matMul_congr_right T p c p right) (matMul_zero_right p c p T))

theorem kernel_gram {H Out W J R L b j : PTm n}
    (out : Γ ⊢[PRAAx] matEq (matMul Out V b c p) W b p)
    (ker : Γ ⊢[PRAAx] matEq (matMul Q V d c p) (zeroMat d p) d p)
    (eq : Γ ⊢[PRAAx] matEq (metricGram H Out b c)
      (matAdd (metricGram J R j c) (matAdd (matMul (transpose Q d c) L c d c)
        (matMul (transpose L d c) Q c d c) c c) c c) c c) :
    Γ ⊢[PRAAx] matEq (metricGram H W b p) (metricGram J (matMul R V j c p) j p) p p := by
  refine matEq_trans (metricGram_congr_matEq (matEq_refl H b b) (matEq_symm out))
    (matEq_trans (metricGram_right_factor H Out V b c p) ?_)
  refine matEq_trans (metricGram_congr_matEq eq (matEq_refl V c p))
    (matEq_trans (metricGram_add_metric _ _ V c p) ?_)
  exact matEq_trans (matAdd_congr_matEq (matEq_refl _ p p) (correction_zero L ker))
    (matEq_trans (matAdd_zero_right _ p p) (matEq_symm (metricGram_right_factor J R V j c p)))

#print axioms correction_zero
#print axioms kernel_gram

end LeanProofs.IPRA.Analysis.RationalKernelGram
