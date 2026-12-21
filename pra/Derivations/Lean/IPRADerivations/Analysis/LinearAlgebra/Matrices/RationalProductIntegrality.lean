import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixScalingLaws

/-! # Local integrality of a product with scaled columns

A common scalar on the input map can be absorbed into the columns
it is tested against. The scalar can have a denominator at the
testing prime. Only the product needs to be integral. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMatrixAlgebra

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalMatrixScaling (scaleMat scaleMat_mul_left scaleMat_mul_right)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p c W B B' m s k k' : PTm n}

theorem integral_product_congr (e : Γ ⊢[PRAAx] B ≐ B') (d : Γ ⊢[PRAAx] k ≐ k')
    (h : Γ ⊢[PRAAx] integralRect p (matMul W B m s k) m k) :
    Γ ⊢[PRAAx] integralRect p (matMul W B' m s k') m k' :=
  integralRect_congr (.eqRefl _) (matMul_congr (.eqRefl _) e (.eqRefl _) (.eqRefl _) d) (.eqRefl _) d h

theorem scale_input_eq_columns (c W B m s k : PTm n) :
    Γ ⊢[PRAAx] matEq
      (matMul (matMul (identityMat m) (scaleMat c W m s) m m s) B m s k)
      (matMul W (scaleMat c B s k) m s k) m k :=
  matEq_trans (matMul_congr_left B m s k (matMul_id_left _ _ _))
    (matEq_trans (scaleMat_mul_right c W B m s k) (matEq_symm (scaleMat_mul_left c W B m s k)))

theorem integral_scaled_input (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] integralRect p (matMul W (scaleMat c B s k) m s k) m k) :
    Γ ⊢[PRAAx] integralRect p
      (matMul (matMul (identityMat m) (scaleMat c W m s) m m s) B m s k) m k :=
  integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_matMul _ _ _ _ _)
    (scale_input_eq_columns c W B m s k) h

theorem integral_scaled_columns (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] integralRect p
      (matMul (matMul (identityMat m) (scaleMat c W m s) m m s) B m s k) m k) :
    Γ ⊢[PRAAx] integralRect p (matMul W (scaleMat c B s k) m s k) m k :=
  integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_matMul _ _ _ _ _)
    (matEq_symm (scale_input_eq_columns c W B m s k)) h

#print axioms integral_product_congr
#print axioms integral_scaled_input
#print axioms integral_scaled_columns

end LeanProofs.IPRA.Analysis.RationalMatrixAlgebra
