import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCoupledBlocks
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderPairing
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalIntegralFrame
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelCoordinates
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockPartitions
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockSchur
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis

/-! # Vanishing of the coupled determinant on a common image

The two equations give a kernel element by negating the second
component. A left inverse for the first component witnesses that
this kernel element is nonzero. -/

set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.Analysis.RationalCoupled

open_ipra
open PairedDiscriminants (magnitude)
open RationalBlockMatrices (vcatMat)
open RationalBlockPartitions (top)
open RationalBlockSchur (determinant_zeroMat)
open RationalBlockTriangular (matNeg zeroMat matEq_vcatMat matMul_hcat_vcat matMul_vcat_left
  matMul_zero_right matAdd_neg_cancel matAdd_congr_matEq)
open RationalBorderPairing (vcat_zero)
open RationalDivision (rationalEq_symm rationalEq_trans)
open RationalKernelProduct (cancel_left)
open RationalLocalExceptional (matMul_neg_right)
open RationalMatrixAlgebra
open RationalOrthogonalBasis (natCode_inj)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {M X Y P Z W L b h : PTm n}

theorem zero_of_split_kernel (hh : Γ ⊢[PRAAx] le one h)
    (split : Γ ⊢[PRAAx] matEq (matMul L Z h b h) (identityMat h) h h)
    (ker : Γ ⊢[PRAAx] matEq (matMul M Z b b h) (zeroMat b h) b h) :
    Γ ⊢[PRAAx] magnitude (determinant M b) ≐ zero := by
  ipra_rcases eq_or_ne (magnitude (determinant M b)) zero as z | ne with [hh,split,ker]
  · exact z
  have kill := cancel_left (OrderTactics.one_le_of_ne_zero ne)
    (matEq_trans ker (matEq_symm (matMul_zero_right b b h M)))
  have bad := matEq_trans (matEq_symm split)
    (matEq_trans (matMul_congr_right L _ _ _ kill) (matMul_zero_right h b h L))
  have eq := rationalEq_trans (rationalEq_symm (determinant_identityMat h))
    (rationalEq_trans (determinant_congr_matEq _ _ _ bad) (determinant_zeroMat h hh))
  exact .botE _ (succ_ne_zero (natCode_inj (r := one) (m := zero) eq))

theorem coupled_kernel
    (a : Γ ⊢[PRAAx] matEq (matMul M Z b b h) (matMul X W b b h) b h)
    (c : Γ ⊢[PRAAx] matEq (matMul Y Z b b h) (matMul P W b b h) b h) :
    Γ ⊢[PRAAx] matEq (matMul (coupled M X Y P b)
      (vcatMat Z (matNeg W b h) b b h) (b+b) (b+b) h) (zeroMat (b+b) h) (b+b) h := by
  refine matEq_trans (matMul_vcat_left _ _ _ b b (b+b) h)
    (matEq_trans (matEq_vcatMat ?_ ?_) (vcat_zero b b h))
  · exact matEq_trans (matMul_hcat_vcat _ _ _ _ b b b h)
      (matEq_trans (matAdd_congr_matEq a (matMul_neg_right X W b b h)) (matAdd_neg_cancel _ b h))
  exact matEq_trans (matMul_hcat_vcat _ _ _ _ b b b h)
    (matEq_trans (matAdd_congr_matEq c (matMul_neg_right P W b b h)) (matAdd_neg_cancel _ b h))

theorem coupled_zero (hh : Γ ⊢[PRAAx] le one h)
    (split : Γ ⊢[PRAAx] matEq (matMul L Z h b h) (identityMat h) h h)
    (a : Γ ⊢[PRAAx] matEq (matMul M Z b b h) (matMul X W b b h) b h)
    (c : Γ ⊢[PRAAx] matEq (matMul Y Z b b h) (matMul P W b b h) b h) :
    Γ ⊢[PRAAx] magnitude (determinant (coupled M X Y P b) (b+b)) ≐ zero := by
  have read := top (Γ := Γ) Z (matNeg W b h) b b h
  have left := matEq_trans (matMul_assoc L _ _ h b (b+b) h)
    (matEq_trans (matMul_congr_right L h b h read) split)
  exact zero_of_split_kernel hh left (coupled_kernel a c)

#print axioms zero_of_split_kernel
#print axioms coupled_kernel
#print axioms coupled_zero

end LeanProofs.IPRA.Analysis.RationalCoupled
