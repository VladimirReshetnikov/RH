import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockBases
import IPRADerivations.Foundations.BoundedInductTactic

/-! # Integrality of products of block diagonal matrices

Each test block needs to pair integrally only with its corresponding
input block. Cross terms between different indices vanish. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalFullRankSolver

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalMatrixAlgebra
open RationalBlockMatrices (blockDiagMat blockDiagMat_mul integralRect_blockDiagMat)
open RationalBlockTriangular (integralRect_zeroMat)
open RationalDeterminantFamily (paired subst_paired paired_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p : PTm n}

theorem integral_block_diag_product {A B C D m k : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (ac : Γ ⊢[PRAAx] integralRect p (matMul A C m m m) m m)
    (bd : Γ ⊢[PRAAx] integralRect p (matMul B D k k k) k k) :
    Γ ⊢[PRAAx] integralRect p
      (matMul (blockDiagMat A B m k) (blockDiagMat C D m k) (m+k) (m+k) (m+k)) (m+k) (m+k) :=
  integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_matMul _ _ _ _ _)
    (blockDiagMat_mul _ _ _ _ _ _) (integralRect_blockDiagMat _ _ _ _ _ hp ac bd)

theorem integral_block_bases {C X m N : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] paired p C X m N) :
    Γ ⊢[PRAAx] integralRect p
      (matMul (blockBases C m N) (blockBases X m N) (N*m) (N*m) (N*m)) (N*m) (N*m) := by
  ipra_binduct_upto N using [subst_integralRect,subst_matMul,subst_blockBases]
  · ipra_rw [blockBases_zero,blockBases_zero,zero_mul] using [subst_integralRect,subst_matMul]
    exact integralRect_matMul _ _ _ _ _ _ hp
      (integralRect_zeroMat _ _ _ hp) (integralRect_zeroMat _ _ _ hp)
  · ipra_step [ih,hi] with [hp,h] using
      [subst_prime,subst_paired,subst_integralRect,subst_matMul,subst_blockBases]
    ipra_rw [blockBases_succ,blockBases_succ,succ_mul] using [subst_integralRect,subst_matMul]
    exact integral_block_diag_product hp ih (paired_at h hi)

#print axioms integral_block_diag_product
#print axioms integral_block_bases

end LeanProofs.IPRA.Analysis.RationalFullRankSolver
