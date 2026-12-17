import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCoupledKernel
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalIsometricTransport

/-! # Dependent columns in a pair of tests

When an invertible action preserves the first column space and
sends the second family to the first, every square left multiple
of the paired columns has a split kernel of the first width. -/

set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.Analysis.RationalSelectedTests

open_ipra
open PairedDiscriminants (magnitude subst_magnitude)
open RationalBlockMatrices (hcatMat vcatMat)
open RationalBlockPartitions (top)
open RationalBlockTriangular (zeroMat matNeg matMul_hcat_vcat matMul_zero_right
  matAdd_congr_matEq matAdd_neg_cancel)
open RationalCoupled (zero_of_split_kernel)
open RationalKernelProduct (cancel_left)
open RationalLocalExceptional (matMul_neg_right)
open RationalMatrixAlgebra
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {Y Z W F V h b : PTm n}

theorem pair_dependence
    (nf : Γ ⊢[PRAAx] nonzero (determinant F b))
    (image : Γ ⊢[PRAAx] matEq (matMul F W b b h) Z b h)
    (stable : Γ ⊢[PRAAx] matEq (matMul F Z b b h) (matMul Z V b h h) b h) :
    Γ ⊢[PRAAx] matEq Z (matMul W V b h h) b h :=
  cancel_left nf (matEq_trans stable (matEq_trans
    (matMul_congr_left V _ _ _ (matEq_symm image)) (matMul_assoc F W V b b h h)))

theorem dependent_det (D : PTm n) (hh : Γ ⊢[PRAAx] le one h)
    (cols : Γ ⊢[PRAAx] matEq Y (hcatMat Z W b h h) b (two*h))
    (dep : Γ ⊢[PRAAx] matEq Z (matMul W V b h h) b h) :
    Γ ⊢[PRAAx] magnitude (determinant (matMul D Y (two*h) b (two*h)) (two*h)) ≐ zero := by
  have dim : Γ ⊢[PRAAx] two*h ≐ h+h := by ipra_ring
  ipra_rw [dim] at cols using [subst_matEq]
  ipra_rw [dim] using [subst_matMul,subst_determinant,subst_magnitude]
  let K := vcatMat (identityMat h) (matNeg V h h) h h h
  have pair := matEq_trans (matMul_hcat_vcat Z W (identityMat h) (matNeg V h h) b h h h)
    (matEq_trans (matAdd_congr_matEq (matEq_trans (matMul_id_right Z b h) dep)
      (matMul_neg_right W V b h h)) (matAdd_neg_cancel _ b h))
  have kill := matEq_trans (matMul_congr_left K _ _ _ cols) pair
  exact zero_of_split_kernel hh (top (identityMat h) (matNeg V h h) h h h)
    (matEq_trans (matMul_assoc D Y K (h+h) b (h+h) h)
      (matEq_trans (matMul_congr_right D _ _ _ kill) (matMul_zero_right _ _ _ _)))

#print axioms pair_dependence
#print axioms dependent_det

end LeanProofs.IPRA.Analysis.RationalSelectedTests
