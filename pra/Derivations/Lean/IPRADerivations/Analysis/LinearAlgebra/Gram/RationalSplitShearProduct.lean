import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSplitColumnShear
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalColumnShear
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGraphSubtract

/-! # Multiplication of split shears

The two adjacent off-diagonal blocks add. The corner also receives
the product of the first upper block and the second middle block. -/

set_option autoImplicit false
set_option maxHeartbeats 680000

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open RationalBlockTriangular (blockUpperTri matNeg matAdd matEq_hcatMat matEq_vcatMat
  matMul_vcat_left matMul_zero_left matAdd_zero_left matAdd_congr_matEq matAdd_comm matAdd_assoc)
open RationalColumnShear (multiply_upper column_shear add_hcat)
open RationalLocalExceptional (matMul_neg_right)
open RationalMatrixAlgebra
open RationalMetricGraph (neg_add)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem upper_product {X Y Z H B K p q : PTm n}
    (top : Γ ⊢[PRAAx] matEq (matAdd (matMul X B p q q) Y p q) Z p q)
    (bot : Γ ⊢[PRAAx] matEq (matMul H B q q q) K q q) :
    Γ ⊢[PRAAx] matEq (matMul (blockUpperTri (identityMat p) X H p q)
      (blockUpperTri (identityMat p) Y B p q) (p+q) (p+q) (p+q))
      (blockUpperTri (identityMat p) Z K p q) (p+q) (p+q) := by
  refine matEq_trans (matMul_vcat_left _ _ _ p q (p+q) (p+q)) (matEq_vcatMat ?_ ?_)
  · refine matEq_trans (multiply_upper _ X _ Y B p p q) (matEq_hcatMat (matMul_id_left _ p p) ?_)
    exact matEq_trans (matAdd_congr_matEq (matMul_id_left Y p q) (matEq_refl _ p q))
      (matEq_trans (matAdd_comm _ _ p q) top)
  refine matEq_trans (multiply_upper _ H _ Y B q p q) (matEq_hcatMat (matMul_id_right _ q p) ?_)
  exact matEq_trans (matAdd_congr_matEq (matMul_zero_left q p q Y) bot) (matAdd_zero_left K q q)

private theorem corner (D C K A p b : PTm n) :
    Γ ⊢[PRAAx] matEq (matAdd (matAdd (matMul D (matNeg A b p) p b p) (matNeg C p p) p p)
      (matNeg K p p) p p) (matNeg (matAdd (matAdd C K p p) (matMul D A p b p) p p) p p) p p := by
  refine matEq_trans (matAdd_assoc _ _ _ p p) ?_
  refine matEq_trans (matAdd_congr_matEq (matMul_neg_right D A p b p) (matEq_symm (neg_add C K p p))) ?_
  exact matEq_trans (matAdd_comm _ _ p p) (matEq_symm (neg_add _ _ p p))

theorem shear_product (D C B E K A p b : PTm n) :
    let q := p+(b+p)
    Γ ⊢[PRAAx] matEq (matMul (shear D C B p b) (shear E K A p b) q q q)
      (shear (matAdd D E p b) (matAdd (matAdd C K p p) (matMul D A p b p) p p)
        (matAdd B A b p) p b) q q := by
  refine upper_product ?_ (upper_product ?_ (matMul_id_left _ p p))
  · refine matEq_trans (matAdd_congr_matEq (column_shear D _ _ p b p) (matEq_refl _ p (b+p))) ?_
    exact matEq_trans (add_hcat _ _ _ _ p b p)
      (matEq_hcatMat (matEq_refl _ p b) (corner D C K A p b))
  exact matEq_trans (matAdd_congr_matEq (matMul_id_right _ b p) (matEq_refl _ b p))
    (matEq_symm (neg_add B A b p))

#print axioms shear_product

end LeanProofs.IPRA.Analysis.RationalSplitColumn
