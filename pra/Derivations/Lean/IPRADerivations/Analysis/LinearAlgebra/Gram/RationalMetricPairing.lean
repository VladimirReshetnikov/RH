import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixTraceAndProjectors

/-! # Factoring the metric of a rectangular matrix pairing -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricPairing

open_ipra
open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalLocalOptimalCarry (transpose_matMul)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def pairing (G X Y b m : PTm n) := matMul (matMul (transpose X b m) G m b b) Y m b m

ipra_subst pairing [subst_matMul,subst_transpose]

/-- Apply the same factor L to both families of columns when G = Lᵀ H L. -/
theorem pairing_factor (G L H X Y b m : PTm n)
    (fac : Γ ⊢[PRAAx] matEq G (metricGram H L b b) b b) :
    Γ ⊢[PRAAx] matEq (pairing G X Y b m)
      (pairing H (matMul L X b b m) (matMul L Y b b m) b m) m m := by
  let T := transpose X b m
  let S := transpose L b b
  have left := matEq_trans (matMul_congr_right T m b b fac)
    (matEq_symm (matMul_assoc T (matMul S H b b b) L m b b b))
  have adj := matEq_trans (matMul_congr_left H m b b (transpose_matMul (Γ := Γ) L X b b m))
    (matMul_assoc T S H m b b b)
  exact matEq_trans (matMul_congr_left Y m b m left)
    (matEq_trans (matMul_assoc _ L Y m b b m)
      (matMul_congr_left _ m b m (matEq_symm adj)))

#print axioms pairing_factor

end LeanProofs.IPRA.Analysis.RationalMetricPairing
