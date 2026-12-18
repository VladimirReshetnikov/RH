import IPRADerivations.Analysis.LinearAlgebra.Fillings.RationalFillingIsometry
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalOrthogonalInverses

/-! # Invert the orthogonal input matrices of a filling action -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalFillingAction

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open GaussianRationalRowIndependence (subst_transpose)
open RationalFullRankSolver (orthogonal_inverse_matrix)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {D A d : PTm n}

theorem inverse_orthogonal (h : Γ ⊢[PRAAx] orthogonalInputs D A d) :
    Γ ⊢[PRAAx] orthogonalInputs D (inverse D A d) d := by
  unfold orthogonalInputs
  ipra_enter [hj] with [h] using [subst_orthogonalInputs,subst_size,subst_inverse,subst_transpose,
    subst_matEq,subst_matMul,subst_identityMat,subst_entry]
  ipra_scope j sh Δ shifting [D,A]
  ipra_rw [inverse_at D' A' hj] using [subst_matEq,subst_matMul,subst_transpose]
  exact orthogonal_inverse_matrix (orthogonal_at h hj)

#print axioms inverse_orthogonal

end LeanProofs.IPRA.Analysis.RationalFillingAction
