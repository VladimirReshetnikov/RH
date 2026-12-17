import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameIndexProduct
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalJointPower

/-! # Transport rational generators to the saturated basis

The coefficients of independent integral columns in their saturated
basis are invertible over the rationals. The other generating list
may be redundant. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Analysis.RationalFrameIndex

open_ipra
open RationalCommonIndex (frameIndex)
open RationalImageIntersection (span_trans)
open RationalIntegralBlocks (integerRect integer_identity)
open RationalIntegralProjection (rank)
open RationalMatrixAlgebra
open RationalMetricGraph (identity_column_index)
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_right)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A Y X Z b p q : PTm n}

theorem saturation_span (iy : Γ ⊢[PRAAx] integerRect Y b q)
    (full : Γ ⊢[PRAAx] rank Y b q ≐ q)
    (ay : Γ ⊢[PRAAx] matEq (matMul A X b p q) Y b q)
    (ya : Γ ⊢[PRAAx] matEq (matMul Y Z b q p) A b p) :
    let K := basis Y b q
    let F := coefficients Y (identityMat q) b q q
    Γ ⊢[PRAAx] matEq (matMul A (matMul X (ratInv F q) p q q) b p q) K b q ⋏
      matEq (matMul K (matMul F Z q q p) b q p) A b p := by
  intro K F
  ipra_rcases coefficient_product iy (integer_identity q) full as ⟨_,cols,prod⟩
  have drop := (congrMul (.eqRefl (frameIndex Y b q)) (identity_column_index full)).eqTrans
    (Common.mul_one_right _)
  have nz := le_congr (.eqRefl one) (drop.eqSymm.eqTrans prod) (index_positive iy)
  have ky := matEq_trans (matEq_symm cols) (matMul_id_right Y b q)
  have yk := matEq_trans (matMul_congr_left (ratInv F q) b q q (matEq_symm ky))
    (matEq_trans (matMul_assoc K F _ b q q q)
      (matEq_trans (matMul_congr_right K _ _ _ (ratInv_mul_right F q nz)) (matMul_id_right K b q)))
  exact .andI (span_trans ay yk) (span_trans ky ya)

#print axioms saturation_span

end LeanProofs.IPRA.Analysis.RationalFrameIndex
