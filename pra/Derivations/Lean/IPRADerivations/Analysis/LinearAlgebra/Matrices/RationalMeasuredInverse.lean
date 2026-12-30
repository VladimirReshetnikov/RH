import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMeasuredLattice

/-! # Normalizing independent columns over a local ring

The inverse of a basis of the row lattice makes all columns
integral at the prime. Its determinant has the opposite signed
order, including the contribution from positive Smith factors. -/

set_option autoImplicit false
set_option maxHeartbeats 1280000
set_option maxRecDepth 23900

namespace LeanProofs.IPRA.Analysis.RationalMeasuredLattice

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalFullRankSolver (fullColumns)
open RationalLocalInversion (ratSmithInv ratSmithInv_mul_right)
open RationalLocalLattice (rowBasis rowLatticeVal rowBasis_det_val width_le integral_of_row_basis)
open RationalLocalOptimalCarry (ratSmithInv_det_val)
open RationalMatrixAlgebra
open RationalPrimeValuation (value nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p W L k : PTm n}

def localInverse (p W L k : PTm n) := ratSmithInv p (rowBasis p W L k) k

theorem inverse_spec (hp : Γ ⊢[PRAAx] prime p)
    (rank : Γ ⊢[PRAAx] fullColumns W L k) :
    let B := localInverse p W L k
    Γ ⊢[PRAAx] integralRect p (matMul W B L k k) L k ⋏
      nonzero (determinant B k) ⋏ ZT.eq (value p (determinant B k)) (-rowLatticeVal p W L k) := by
  intro B
  have row := rowBasis_det_val p W L k hp (width_le rank) (gram_order hp rank).andE₁
  have inv := ratSmithInv_det_val p _ _ hp row.andE₁
  refine .andI (integral_of_row_basis hp rank ?_) (.andI inv.andE₁ ?_)
  · exact integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_matMul _ _ _ _ _)
      (ratSmithInv_mul_right p _ _ hp row.andE₁) (integralRect_identityMat _ _ hp)
  · ipra_lc [B, localInverse] ZT.toZ_eq inv.andE₂ - ZT.toZ_eq row.andE₂

#print axioms inverse_spec

end LeanProofs.IPRA.Analysis.RationalMeasuredLattice
