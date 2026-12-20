import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixQuotient

/-! # Regression tests for rewriting products of coded rational matrices -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis

open_ipra
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B C D E m k r s t : PTm n}

-- The three dimensions can be different.
example : Γ ⊢[PRAAx] matEq
    (matMul (matMul (identityMat m) A m m k) (matMul B (identityMat r) k r r) m k r)
    (matMul A B m k r) m r := by
  ipra_mat_mul

-- Neither the prefix nor the suffix is part of the given equation.
example (h : Γ ⊢[PRAAx] matEq D (matMul B C k r s) k s) :
    Γ ⊢[PRAAx] matEq
      (matMul (matMul A B m k r) (matMul C E r s t) m r t)
      (matMul A (matMul D E k s t) m k t) m t := by
  fail_if_success ipra_mat_mul
  ipra_mat_mul [matEq_symm h]

-- Multiplication need not commute, even when both factors are square.
example (_reverse : Γ ⊢[PRAAx] matEq (matMul B A m m m) C m m)
    (h' : Γ ⊢[PRAAx] matEq (matMul A B m m m) C m m) :
    Γ ⊢[PRAAx] matEq (matMul A (matMul B D m m k) m m k) (matMul C D m m k) m k := by
  fail_if_success ipra_mat_mul [_reverse]
  ipra_mat_mul [h']

-- The same code used at different dimensions is a different matrix.
example (_other : Γ ⊢[PRAAx] matEq A B m r) (h' : Γ ⊢[PRAAx] matEq A B m k) :
    Γ ⊢[PRAAx] matEq A B m k := by
  fail_if_success ipra_mat_mul [_other]
  ipra_mat_mul [h']

end LeanProofs.IPRA.Analysis
