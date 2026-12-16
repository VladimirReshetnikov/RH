import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockRank

/-! # Dimension of an equalizer in rational block coordinates -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalBlockRank

open_ipra
open RationalBlockAlgebraDeterminant (isRatField isBlockAlgMat isBlockAlgMat_sub)
open RationalIndependentColumns (nullity subst_nullity)
open RationalMatrixTraceAndProjectors (matSub subst_matSub)
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {E a U V G u v h : PTm n}

theorem equalizer (field : Γ ⊢[PRAAx] isRatField E a h)
    (hu : Γ ⊢[PRAAx] isBlockAlgMat E a u v h U)
    (hv : Γ ⊢[PRAAx] isBlockAlgMat E a u v h V)
    (sym : Γ ⊢[PRAAx] symmetric G (h*u)) (piv : Γ ⊢[PRAAx] positivePivots G (h*u)) :
    Γ ⊢[PRAAx] nullity G (matSub U V (h*u) (h*v)) (h*u) (h*v) ≐
      h*monus v (count (matSub U V (h*u) (h*v)) u v h) := by
  ipra_rw [mul_comm h u] at sym using [subst_symmetric]
  ipra_rw [mul_comm h u] at piv using [subst_positivePivots]
  ipra_rw [mul_comm h u,mul_comm h v] using [subst_matSub,subst_nullity,subst_count]
  exact kernel field (isBlockAlgMat_sub hu hv) sym piv

#print axioms equalizer

end LeanProofs.IPRA.Analysis.RationalBlockRank
