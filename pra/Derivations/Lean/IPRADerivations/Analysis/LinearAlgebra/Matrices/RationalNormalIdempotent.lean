import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCommutingRange
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdempotentTrace

/-! # A normal rational idempotent is symmetric

The orthogonal projector onto the column space commutes with the
idempotent. Each fixes the other's image, so they agree. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalIndependentColumns

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalCyclicAction (commutes)
open RationalIdentityMetric (sym pivots)
open RationalMatrixAlgebra
open RationalOrthogonalBasis (symmetric_congr_matEq)
open RationalPositiveDefiniteInverse (symmetric_of_matEq_transpose)
open RationalSymmetricFactorization (symmetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {M m : PTm n}

theorem normal_projector (normal : Γ ⊢[PRAAx] commutes M (transpose M m m) m)
    (idem : Γ ⊢[PRAAx] idempotent M m) :
    Γ ⊢[PRAAx] matEq (selectedProjector (identityMat m) M m m) M m m := by
  have same := commutes_selected (matEq_refl (matMul M M m m m) m m) (matEq_symm normal)
  have left := (selected_projector (identityMat m) M m m (sym (Γ := Γ) m) (pivots m)).andE₂.andE₂
  have right := fixes_selected (identityMat m) M M m m (sym m) (pivots m) idem
  exact matEq_trans (matEq_symm right) (matEq_trans (matEq_symm same) left)

theorem symmetric_of_normal_idempotent (normal : Γ ⊢[PRAAx] commutes M (transpose M m m) m)
    (idem : Γ ⊢[PRAAx] idempotent M m) : Γ ⊢[PRAAx] symmetric M m := by
  have pr := (selected_projector (identityMat m) M m m (sym (Γ := Γ) m) (pivots m)).andE₁.andE₂
  exact symmetric_congr_matEq (normal_projector normal idem) (symmetric_of_matEq_transpose
    (matEq_trans (matEq_symm (matMul_id_right _ _ _)) (matEq_trans (matEq_symm pr)
      (matMul_id_left _ _ _))))

#print axioms symmetric_of_normal_idempotent

end LeanProofs.IPRA.Analysis.RationalIndependentColumns
