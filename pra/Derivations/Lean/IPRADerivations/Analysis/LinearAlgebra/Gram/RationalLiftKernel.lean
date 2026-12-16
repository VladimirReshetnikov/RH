import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLevelColumns
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelTail

/-! # Splitting a kernel lift into two integral row blocks -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open RationalBlockMatrices (hcatMat subMat)
open RationalBlockTriangular (zeroMat)
open RationalIntegralBlocks (integerRect subst_integerRect)
open RationalKernelTail (integer_submatrix)
open RationalLevelColumns (lifts)
open RationalLocalDefect (matEq_vcat_subMat)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem split_lift {V R A U T C D F a b d m k : PTm n}
    (iv : Γ ⊢[PRAAx] integerRect V d b) (dim : Γ ⊢[PRAAx] d ≐ m+k)
    (ker : Γ ⊢[PRAAx] matEq (matMul R V a d b) (zeroMat a b) a b)
    (img : Γ ⊢[PRAAx] matEq (matMul A V b d b) F b b)
    (hr : Γ ⊢[PRAAx] matEq R (hcatMat U T a m k) a d)
    (ha : Γ ⊢[PRAAx] matEq A (hcatMat C D b m k) b d) :
    let X := subMat V zero zero m b
    let Z := subMat V m zero k b
    Γ ⊢[PRAAx] integerRect X m b ⋏ integerRect Z k b ⋏ lifts U T C D F X Z a b m k b := by
  have top := matEq_trans (matMul_congr_left V a d b (matEq_symm hr)) ker
  have bot := matEq_trans (matMul_congr_left V b d b (matEq_symm ha)) img
  ipra_rw [dim] at top using [subst_matEq,subst_matMul]
  ipra_rw [dim] at bot using [subst_matEq,subst_matMul]
  ipra_rw [dim] at iv using [subst_integerRect]
  have cols := le_congr (zero_add b).eqSymm (.eqRefl _) (le_refl (Γ := Γ) b)
  have rows : Γ ⊢[PRAAx] le (zero+m) (m+k) := by ipra_le!
  have split := matEq_symm (matEq_vcat_subMat (Γ := Γ) V m k b)
  exact .andI (integer_submatrix rows cols iv) (.andI (integer_submatrix (le_refl _) cols iv)
    (.andI (matEq_trans (matMul_congr_right _ a (m+k) b split) top)
      (matEq_trans (matMul_congr_right _ b (m+k) b split) bot)))

#print axioms split_lift

end LeanProofs.IPRA.Analysis.RationalMetricGraph
