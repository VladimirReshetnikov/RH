import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSplitColumnMetric

/-! # Gram expansion in a split metric -/

set_option autoImplicit false
set_option maxHeartbeats 430000

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalBlockMatrices (vcatMat)
open RationalBlockTriangular (matAdd matAdd_assoc matAdd_comm matAdd_congr_matEq
  matMul_hcat_vcat transpose_vcatMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem transpose_product (A B X Y p q m k : PTm n) :
    Γ ⊢[PRAAx] matEq
      (matMul (transpose (vcatMat A B p q m) (p+q) m) (vcatMat X Y p q k) m (p+q) k)
      (matAdd (matMul (transpose A p m) X m p k) (matMul (transpose B q m) Y m q k) m k) m k :=
  matEq_trans (matMul_congr_left _ m (p+q) k (transpose_vcatMat A B p q m))
    (matMul_hcat_vcat _ _ X Y m p q k)

theorem gram (G R A J p b t : PTm n) :
    Γ ⊢[PRAAx] matEq (metricGram (metric G p b) (stack R A J p b t) (p+(b+p)) t)
      (form G R A J p b t) t t := by
  refine matEq_trans (matMul_assoc _ _ _ t (p+(b+p)) (p+(b+p)) t)
    (matEq_trans (matMul_congr_right _ t (p+(b+p)) t (metric_mul G R A J p b t)) ?_)
  refine matEq_trans (transpose_product R _ J _ p (b+p) t t)
    (matEq_trans (matAdd_congr_matEq (matEq_refl _ t t) ?_) (matEq_symm (matAdd_assoc _ _ _ t t)))
  exact matEq_trans (transpose_product A J _ R b p t t)
    (matEq_trans (matAdd_comm _ _ t t)
      (matAdd_congr_matEq (matEq_refl _ t t) (matEq_symm (matMul_assoc _ G A t b b t))))

#print axioms gram

end LeanProofs.IPRA.Analysis.RationalSplitColumn
