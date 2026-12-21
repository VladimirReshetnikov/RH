import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixDistributivity
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalDefect

/-! # Transferring a solution through two maps

When F R factors through M, a column sent by M into the final
summand only sees the last block of the factor. A second map L
can read the corresponding coordinate of the original column. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalTrailingMinor

open_ipra
open RationalBlockMatrices (subMat hcatMat vcatMat)
open RationalBlockTriangular (matNeg zeroMat matMul_hcat_vcat matAdd_congr_matEq
  matAdd_zero_left matMul_zero_right)
open RationalDivision (rationalEq_refl)
open RationalLocalDefect (matMul_subMat_rows matEq_subMat)
open RationalMatrixDistributivity (matMul_neg_left)
open RationalLocalInversion (scaleMat scaleMat_mul_right scaleMat_congr_matEq)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {F R M L Z A p h b y δ ε s k : PTm n}

theorem transfer_image
    (action : Γ ⊢[PRAAx] matEq (matMul F R b b (p+h))
      (matMul (hcatMat A (matNeg Z b h) b p h) M b (p+h) (p+h)) b (p+h))
    (image : Γ ⊢[PRAAx] matEq (matMul M y (p+h) (p+h) k)
      (vcatMat (zeroMat p k) δ p h k) (p+h) k) :
    Γ ⊢[PRAAx] matEq (matMul F (matMul R y b (p+h) k) b b k)
      (matNeg (matMul Z δ b h k) b k) b k := by
  let B := hcatMat A (matNeg Z b h) b p h
  refine matEq_trans (matEq_symm (matMul_assoc F R y b b (p+h) k)) ?_
  refine matEq_trans (matMul_congr_left y b (p+h) k action) ?_
  refine matEq_trans (matMul_assoc B M y b (p+h) (p+h) k) ?_
  refine matEq_trans (matMul_congr_right B b (p+h) k image) ?_
  refine matEq_trans (matMul_hcat_vcat _ _ _ _ b p h k) ?_
  exact matEq_trans (matAdd_congr_matEq (matMul_zero_right _ _ _ _) (matMul_neg_left _ _ _ _ _))
    (matAdd_zero_left _ b k)

theorem transfer_coordinate
    (row : Γ ⊢[PRAAx] matEq (matMul L R h b (p+h))
      (scaleMat s (subMat (identityMat (p+h)) p zero h (p+h)) h (p+h)) h (p+h))
    (last : Γ ⊢[PRAAx] matEq (subMat y p zero h k) ε h k) :
    Γ ⊢[PRAAx] matEq (matMul L (matMul R y b (p+h) k) h b k) (scaleMat s ε h k) h k := by
  refine matEq_trans (matEq_symm (matMul_assoc L R y h b (p+h) k)) ?_
  refine matEq_trans (matMul_congr_left y h (p+h) k row) ?_
  refine matEq_trans (scaleMat_mul_right _ _ _ h (p+h) k) (scaleMat_congr_matEq (rationalEq_refl _) ?_)
  refine matEq_trans (matMul_subMat_rows _ y p h (p+h) (p+h) k (le_refl _)) ?_
  exact matEq_trans (matEq_subMat (le_refl _) (le_congr (zero_add k).eqSymm (.eqRefl _) (le_refl k))
    (matMul_id_left y (p+h) k)) last

#print axioms transfer_image
#print axioms transfer_coordinate

end LeanProofs.IPRA.Analysis.RationalTrailingMinor
