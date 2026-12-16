import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSplitFrameRows

/-! # Decomposition of columns with zero final block -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open RationalBlockTriangular (zeroMat matAdd matEq_vcatMat matMul_vcat_left matMul_zero_left
  matAdd_congr_matEq matAdd_zero_left matAdd_zero_right)
open RationalBorderMetric (add_vcat)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem stack_mul (R A J X p b t r : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (stack R A J p b t) X (p+(b+p)) t r)
      (stack (matMul R X p t r) (matMul A X b t r) (matMul J X p t r) p b r) (p+(b+p)) r :=
  matEq_trans (matMul_vcat_left R _ X p (b+p) t r)
    (matEq_vcatMat (matEq_refl _ p r) (matMul_vcat_left A J X b p t r))

theorem stack_add (R A J S B K p b r : PTm n) :
    Γ ⊢[PRAAx] matEq (matAdd (stack R A J p b r) (stack S B K p b r) (p+(b+p)) r)
      (stack (matAdd R S p r) (matAdd A B b r) (matAdd J K p r) p b r) (p+(b+p)) r :=
  matEq_trans (add_vcat R _ S _ p (b+p) r)
    (matEq_vcatMat (matEq_refl _ p r) (add_vcat A J B K b p r))

theorem stack_zero_tail (J K p b r : PTm n) :
    let q := p+(b+p)
    Γ ⊢[PRAAx] matEq (stack J K (zeroMat p r) p b r)
      (matAdd (matMul (headIn p b) J q p r) (matMul (bodyIn p b) K q b r) q r) q r := by
  refine matEq_symm (matEq_trans (matAdd_congr_matEq (stack_mul _ _ _ J p b p r)
    (stack_mul _ _ _ K p b b r)) (matEq_trans (stack_add _ _ _ _ _ _ p b r) ?_))
  refine matEq_vcatMat ?_ (matEq_vcatMat ?_ ?_)
  · exact matEq_trans (matAdd_congr_matEq (matMul_id_left J p r) (matMul_zero_left p b r K))
      (matAdd_zero_right J p r)
  · exact matEq_trans (matAdd_congr_matEq (matMul_zero_left b p r J) (matMul_id_left K b r))
      (matAdd_zero_left K b r)
  exact matEq_trans (matAdd_congr_matEq (matMul_zero_left p p r J) (matMul_zero_left p b r K))
    (matAdd_zero_left _ p r)

#print axioms stack_zero_tail

end LeanProofs.IPRA.Analysis.RationalSplitColumn
