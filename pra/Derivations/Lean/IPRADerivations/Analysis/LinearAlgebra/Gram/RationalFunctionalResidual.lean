import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFunctionalBound
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFunctionalLinearity
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEntrySum

/-! # Combining the functional and pairing errors -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2100000

namespace LeanProofs.IPRA.Analysis.RationalFunctionalPairing

open_ipra
open RationalDeterminantFamily (boundedEntries)
open RationalDivision (rationalEq_of_eq)
open RationalEmbeddedLength (entries entries_congr entries_add)
open RationalMatrixAlgebra (matEq_trans matEq_refl matEq_symm)
open RationalMatrixScaling (scaleMat scaleMat_scaleMat scaleMat_congr_matEq)
open RationalMatrixTraceAndProjectors (matSub matSub_congr_matEq)
open RationalSignedInteger (natCode natCode_multiply)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E d D τ σ Q A H W : PTm n}

/-- First replace Qτ by σ in the pairing, then approximate the
resulting matrix by W. Only the first error uses the basis bound. -/
theorem residual_bound (table : Γ ⊢[PRAAx] boundedEntries E d d D)
    (input : Γ ⊢[PRAAx] entries (matSub (scaleMat (natCode Q) τ one d) σ one d) one d A)
    (output : Γ ⊢[PRAAx] entries (matSub (scaleMat (natCode Q) (form E d σ) d d) W d d) d d H) :
    Γ ⊢[PRAAx] entries (matSub (scaleMat (natCode (Q*Q)) (form E d τ) d d) W d d)
      d d (Q*(d*(A*D)) + H) := by
  have square := matEq_trans (scaleMat_scaleMat (Γ := Γ) (natCode Q) (natCode Q) (form E d τ) d d)
    (scaleMat_congr_matEq (rationalEq_of_eq (natCode_multiply Q Q)) (matEq_refl _ _ _))
  refine entries_congr (matEq_trans
    (matSub_congr_matEq (matEq_symm square) (matEq_refl W d d)) ?_)
    (entries_add (scaled_form_bound Q table input) output)
  ipra_mat_expr [form_sub_scale E d τ σ (natCode Q)]

#print axioms residual_bound

end LeanProofs.IPRA.Analysis.RationalFunctionalPairing
