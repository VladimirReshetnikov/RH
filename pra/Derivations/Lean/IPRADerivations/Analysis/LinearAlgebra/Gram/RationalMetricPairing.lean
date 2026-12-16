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

/-- An isometry preserves the pairing between two column families. -/
theorem pairing_isometry_rect (G H U X Y a b r m : PTm n)
    (hu : Γ ⊢[PRAAx] matEq (metricGram G U a b) H b b) :
    Γ ⊢[PRAAx] matEq (matMul (matMul (transpose X b r) H r b b) Y r b m)
      (matMul (matMul (transpose (matMul U X a b r) a r) G r a a) (matMul U Y a b m) r a m) r m := by
  let T := transpose X b r
  let S := transpose U a b
  have left := matEq_trans (matMul_congr_right T r b b (matEq_symm hu))
    (matEq_symm (matMul_assoc T (matMul S G b a a) U r b a b))
  have adj := matEq_trans (matMul_congr_left G r a a (transpose_matMul (Γ := Γ) U X a b r))
    (matMul_assoc T S G r b a a)
  exact matEq_trans (matMul_congr_left Y r b m left)
    (matEq_trans (matMul_assoc _ U Y r a b m)
      (matMul_congr_left _ r a m (matEq_symm adj)))

theorem pairing_isometry (G H U X Y a b m : PTm n)
    (hu : Γ ⊢[PRAAx] matEq (metricGram G U a b) H b b) :
    Γ ⊢[PRAAx] matEq (pairing H X Y b m)
      (pairing G (matMul U X a b m) (matMul U Y a b m) a m) m m :=
  pairing_isometry_rect G H U X Y a b m m hu

/-- Apply the same factor L to both families of columns when G = Lᵀ H L. -/
theorem pairing_factor (G L H X Y b m : PTm n)
    (fac : Γ ⊢[PRAAx] matEq G (metricGram H L b b) b b) :
    Γ ⊢[PRAAx] matEq (pairing G X Y b m)
      (pairing H (matMul L X b b m) (matMul L Y b b m) b m) m m :=
  pairing_isometry H G L X Y b b m (matEq_symm fac)

#print axioms pairing_isometry
#print axioms pairing_factor

end LeanProofs.IPRA.Analysis.RationalMetricPairing
