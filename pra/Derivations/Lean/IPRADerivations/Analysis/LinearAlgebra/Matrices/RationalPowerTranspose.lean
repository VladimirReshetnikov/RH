import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicCommutation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixTranspose

/-! # Transposition of powers and one-sided factorizations

Transposition reverses each product in the power recursion. The
generator commutes with its powers, so the reversed recursion gives
the same powers of the transpose. A right factorization on the
transpose therefore supplies a left factorization on the original map. -/

set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.Analysis.RationalCyclicAction

open_ipra
open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalMatrixAlgebra
open RationalMatrixTranspose (transpose_matMul transpose_identityMat transpose_transpose matEq_of_transpose)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem transpose_power (A m k : PTm n) :
    Γ ⊢[PRAAx] matEq (transpose (power A m k) m m) (power (transpose A m m) m k) m m := by
  ipra_binduct k using [subst_matEq,subst_transpose,subst_power]
  · ipra_rw [power_zero,power_zero] using [subst_matEq,subst_transpose]
    exact transpose_identityMat m
  · ipra_step [ih] using [subst_matEq,subst_transpose,subst_power]
    ipra_scope i sh Δ shifting [A,m]
    ipra_rw [power_succ,power_succ] using [subst_matEq,subst_transpose]
    let T := transpose A' m' m'
    have e : Δ ⊢[PRAAx] commutes T T m' := matEq_refl _ _ _
    exact matEq_trans (transpose_matMul A' (power A' m' i) m' m' m')
      (matEq_trans (matMul_congr_left T m' m' m' ih) (flip (commute_power i e)))

theorem left_factor_of_transpose {H R B C r d m : PTm n}
    (b : Γ ⊢[PRAAx] matEq (transpose B d m) C m d)
    (right : Γ ⊢[PRAAx] matEq (transpose H r m) (matMul C R m d r) m r) :
    Γ ⊢[PRAAx] matEq H (matMul (transpose R d r) B r d m) r m :=
  matEq_of_transpose (matEq_trans right (matEq_symm (matEq_trans
    (transpose_matMul (transpose R d r) B r d m) (matEq_matMul b (transpose_transpose R d r)))))

theorem left_square_of_transpose {H R m : PTm n}
    (right : let T := transpose H m m
      Γ ⊢[PRAAx] matEq T (matMul (matMul T T m m m) R m m m) m m) :
    Γ ⊢[PRAAx] matEq H (matMul (transpose R m m) (matMul H H m m m) m m m) m m :=
  left_factor_of_transpose (transpose_matMul H H m m m) right

theorem left_power_of_transpose {H R m k : PTm n}
    (right : let T := transpose H m m
      Γ ⊢[PRAAx] matEq T (matMul (power T m k) R m m m) m m) :
    Γ ⊢[PRAAx] matEq H (matMul (transpose R m m) (power H m k) m m m) m m :=
  left_factor_of_transpose (transpose_power H m k) right

#print axioms transpose_power
#print axioms left_factor_of_transpose
#print axioms left_square_of_transpose
#print axioms left_power_of_transpose

end LeanProofs.IPRA.Analysis.RationalCyclicAction
