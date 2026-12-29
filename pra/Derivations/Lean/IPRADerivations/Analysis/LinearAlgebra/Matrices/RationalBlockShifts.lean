import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPairBlocks
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockProducts
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixScalingLaws

/-! # Addition, scalar multiplication and shifts of block diagonal matrices -/

set_option autoImplicit false
set_option maxHeartbeats 470000

namespace LeanProofs.IPRA.Analysis.RationalBlockMatrices

open_ipra
open RationalBlockPartitions (block_rows blocks_add_blocks matEq_blocks)
open RationalBlockTriangular (zeroMat matAdd matAdd_congr_matEq matAdd_zero_right
  matEq_vcatMat matMul_zero_right)
open RationalDivision (rationalEq_refl)
open RationalLocalDefect (matEq_identityMat_blockDiag)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat scaleMat_eq_mul_left scaleMat_congr_matEq)
open RationalSelectedTests (scale_hcat scale_vcat)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem matAdd_blockDiagMat (A B C D p q : PTm n) :
    Γ ⊢[PRAAx] matEq
      (matAdd (blockDiagMat A B p q) (blockDiagMat C D p q) (p+q) (p+q))
      (blockDiagMat (matAdd A C p p) (matAdd B D q q) p q) (p+q) (p+q) :=
  ipra_chain matEq_trans with matEq_symm [
    matAdd_congr_matEq (block_rows A B p q) (block_rows C D p q),
    blocks_add_blocks A (zeroMat p q) (zeroMat q p) B C (zeroMat p q) (zeroMat q p) D p q p q,
    matEq_blocks (matEq_refl _ p p) (matAdd_zero_right _ p q)
      (matAdd_zero_right _ q p) (matEq_refl _ q q),
    ← block_rows _ _ p q]

theorem scaleMat_blockDiagMat (c A B p q : PTm n) :
    Γ ⊢[PRAAx] matEq (scaleMat c (blockDiagMat A B p q) (p+q) (p+q))
      (blockDiagMat (scaleMat c A p p) (scaleMat c B q q) p q) (p+q) (p+q) := by
  have empty (r s : PTm n) : Γ ⊢[PRAAx] matEq (scaleMat c (zeroMat r s) r s) (zeroMat r s) r s :=
    matEq_trans (scaleMat_eq_mul_left _ _ r s) (matMul_zero_right r r s _)
  exact ipra_chain matEq_trans with matEq_symm [
    scaleMat_congr_matEq (rationalEq_refl c) (block_rows A B p q),
    scale_vcat c _ _ p q (p+q),
    matEq_vcatMat (scale_hcat c A (zeroMat p q) p p q) (scale_hcat c (zeroMat q p) B q p q),
    matEq_blocks (matEq_refl _ p p) (empty p q) (empty q p) (matEq_refl _ q q),
    ← block_rows _ _ p q]

theorem blockDiagMat_shift (c A B p q : PTm n) :
    Γ ⊢[PRAAx] matEq
      (blockDiagMat (matAdd (identityMat p) (scaleMat c A p p) p p)
        (matAdd (identityMat q) (scaleMat c B q q) q q) p q)
      (matAdd (identityMat (p+q)) (scaleMat c (blockDiagMat A B p q) (p+q) (p+q)) (p+q) (p+q))
      (p+q) (p+q) :=
  matEq_symm (matEq_trans
    (matAdd_congr_matEq (matEq_identityMat_blockDiag p q) (scaleMat_blockDiagMat c A B p q))
    (matAdd_blockDiagMat _ _ _ _ p q))

#print axioms matAdd_blockDiagMat
#print axioms scaleMat_blockDiagMat
#print axioms blockDiagMat_shift

end LeanProofs.IPRA.Analysis.RationalBlockMatrices
