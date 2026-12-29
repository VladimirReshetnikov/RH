import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalAverageComparison
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixQuotient

/-! # Compressing a trace test through rectangular maps

It suffices that the factorization hold after multiplication by the
ambient test. Neither rectangular map needs to be invertible. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMatrixAverages

open_ipra
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace_congr_matEq matTrace_mul_cyclic)

variable {n : ℕ} {Γ : List (Fm PTm n)} {U B H D L X m r : PTm n}

theorem test_compression
    (low : Γ ⊢[PRAAx] matEq (matMul D (matMul U H m m r) r m r) X r r)
    (high : Γ ⊢[PRAAx] matEq (matMul U B m m m)
      (matMul U (matMul H (matMul L D r r m) m r m) m m m) m m) :
    Γ ⊢[PRAAx] test U B m ≐ test L X r := by
  have left : Γ ⊢[PRAAx] matEq (matMul U B m m m)
      (matMul (matMul U H m m r) (matMul L D r r m) m r m) m m := by ipra_mat_mul [high]
  have right : Γ ⊢[PRAAx] matEq (matMul (matMul L D r r m) (matMul U H m m r) r m r)
      (matMul L X r r r) r r := by ipra_mat_mul [low]
  exact ipra_chain [matTrace_congr_matEq left,
    matTrace_mul_cyclic (matMul U H m m r) (matMul L D r r m) m r, matTrace_congr_matEq right]

theorem test_compression_of_factor
    (low : Γ ⊢[PRAAx] matEq (matMul D (matMul U H m m r) r m r) X r r)
    (high : Γ ⊢[PRAAx] matEq B (matMul H (matMul L D r r m) m r m) m m) :
    Γ ⊢[PRAAx] test U B m ≐ test L X r :=
  test_compression low (matMul_congr_right U m m m high)

#print axioms test_compression
#print axioms test_compression_of_factor

end LeanProofs.IPRA.Analysis.RationalMatrixAverages
