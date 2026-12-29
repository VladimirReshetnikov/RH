import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalAverageComparison
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixTranspose

/-! # Transferring a trace pairing between two spaces

A factorization of the test gives two rectangular maps. An
action can send the first map to a different map, provided the
second map paired with that image recovers the target test.
Simultaneously transposing the target action and test handles
actions written in the dual convention. -/

set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.Analysis.RationalMatrixAverages

open_ipra


open GaussianRationalRowIndependence (transpose)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace_congr_matEq matTrace_mul_cyclic matTrace_transpose)
open RationalMatrixTranspose (transpose_matMul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F J H D T L X m k : PTm n}

theorem test_transpose (L X k : PTm n) :
    Γ ⊢[PRAAx] test (transpose L k k) (transpose X k k) k ≐ test L X k :=
  ipra_chain [← matTrace_congr_matEq (transpose_matMul X L k k k),
    matTrace_transpose _ _,matTrace_mul_cyclic X L k k]

theorem test_factor_transfer
    (src : Γ ⊢[PRAAx] matEq J (matMul H D m k m) m m)
    (tgt : Γ ⊢[PRAAx] matEq (matMul D T k m k) X k k)
    (link : Γ ⊢[PRAAx] matEq (matMul F H m m k) (matMul T L m k k) m k) :
    Γ ⊢[PRAAx] test F J m ≐ test L X k := by
  have h : Γ ⊢[PRAAx] matEq (matMul F J m m m)
      (matMul T (matMul L D k k m) m k m) m m := by ipra_mat_mul [src,link]
  have u : Γ ⊢[PRAAx] matEq (matMul (matMul L D k k m) T k m k)
      (matMul L X k k k) k k := by ipra_mat_mul [tgt]
  exact ipra_chain [matTrace_congr_matEq h,matTrace_mul_cyclic T (matMul L D k k m) m k,
    matTrace_congr_matEq u]

theorem test_factor_dual
    (src : Γ ⊢[PRAAx] matEq J (matMul H D m k m) m m)
    (tgt : Γ ⊢[PRAAx] matEq (matMul D T k m k) (transpose X k k) k k)
    (link : Γ ⊢[PRAAx] matEq (matMul F H m m k) (matMul T (transpose L k k) m k k) m k) :
    Γ ⊢[PRAAx] test F J m ≐ test L X k :=
  (test_factor_transfer src tgt link).eqTrans (test_transpose L X k)

#print axioms test_transpose
#print axioms test_factor_transfer
#print axioms test_factor_dual

end LeanProofs.IPRA.Analysis.RationalMatrixAverages
