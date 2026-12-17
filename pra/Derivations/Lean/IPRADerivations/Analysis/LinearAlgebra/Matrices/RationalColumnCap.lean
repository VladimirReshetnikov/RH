import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIndependentColumns
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianBudgets.GaussianRationalSyntheticBounds

/-! Monotonicity of the common quadratic bound on matrix columns. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalIndependentColumns

open_ipra
open GaussianRationalSyntheticBounds (natCode natCode_order)
open RationalArgmin (rationalLE subst_rationalLE transitive)
open RationalOrthogonalBasis (subst_colVec)
open RationalPositiveDefiniteInverse (subst_quadForm)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G V m u a b : PTm n}

theorem column_cap_mono (h : Γ ⊢[PRAAx] columnCap G V m u a)
    (hab : Γ ⊢[PRAAx] rationalLE a b) :
    Γ ⊢[PRAAx] columnCap G V m u b := by
  unfold columnCap
  ipra_enter [hj] with [h,hab] using [subst_columnCap,subst_rationalLE,subst_quadForm,subst_colVec]
  exact transitive (column_cap_at h hj) hab

theorem column_cap_nat (h : Γ ⊢[PRAAx] columnCap G V m u (natCode a))
    (hab : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] columnCap G V m u (natCode b) :=
  column_cap_mono h (natCode_order _ _ hab)

#print axioms column_cap_mono
#print axioms column_cap_nat

end LeanProofs.IPRA.Analysis.RationalIndependentColumns
