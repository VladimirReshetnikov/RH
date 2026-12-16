import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixTraceAndProjectors

/-! # A difference of products with transposed factors

Keep the sign on the multiplier so the stacked constraints
remain the original equations on both sides. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalBlockMatrices (vcatMat)
open RationalBlockTriangular (matNeg matMul_hcat_vcat transpose_vcatMat matAdd_congr_matEq)
open RationalLocalExceptional (matMul_neg_left matMul_neg_right)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub transpose_matNeg)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def signedStack (A B p q m : PTm n) := vcatMat A (matNeg B q m) p q m

theorem signed_right (A B X Y p q m k : PTm n) :
    Γ ⊢[PRAAx] matEq
      (matMul (transpose (vcatMat A B p q m) (p+q) m) (signedStack X Y p q k) m (p+q) k)
      (matSub (matMul (transpose A p m) X m p k) (matMul (transpose B q m) Y m q k) m k) m k := by
  refine matEq_trans (matMul_congr_left _ m (p+q) k (transpose_vcatMat A B p q m)) ?_
  exact matEq_trans (matMul_hcat_vcat _ _ _ _ m p q k)
    (matAdd_congr_matEq (matEq_refl _ m k) (matMul_neg_right _ Y m q k))

theorem signed_left (A B X Y p q m k : PTm n) :
    Γ ⊢[PRAAx] matEq
      (matMul (transpose (signedStack A B p q m) (p+q) m) (vcatMat X Y p q k) m (p+q) k)
      (matSub (matMul (transpose A p m) X m p k) (matMul (transpose B q m) Y m q k) m k) m k := by
  refine matEq_trans (matMul_congr_left _ m (p+q) k (transpose_vcatMat A _ p q m)) ?_
  refine matEq_trans (matMul_hcat_vcat _ _ _ _ m p q k) ?_
  exact matAdd_congr_matEq (matEq_refl _ m k)
    (matEq_trans (matMul_congr_left Y m q k (transpose_matNeg B q m)) (matMul_neg_left _ Y m q k))

#print axioms signed_left
#print axioms signed_right

end LeanProofs.IPRA.Analysis.RationalMetricGraph
