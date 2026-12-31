import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicPolynomialInverse

/-! # Replacing the scale of inverse columns

The inverse test depends only on the signed integer represented by its
scale, so the same columns work after simplifying that integer.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.CyclotomicFrame

open_ipra
open LeanProofs.IPRA.QBody (basis_column_scale)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem inverse_scale (R A : QBody) (a b e f : ZT n) (P U V x K p : PTm n)
    (hk : Γ ⊢[PRAAx] le one K) (he : Γ ⊢[PRAAx] ZT.eq e f)
    (g : Γ ⊢[PRAAx] inverseColumns R A a b e P U V x K p) :
    Γ ⊢[PRAAx] inverseColumns R A a b f P U V x K p := by
  unfold inverseColumns
  ipra_enter_only [_hj] with [hk,he] using [ZT.subst_eq]
  exact basis_column_scale (target R) (source A) _ _ _ _ _ _ _ _ _ _ hk he g.allImpOpen

#print axioms inverse_scale

end LeanProofs.IPRA.Analysis.CyclotomicFrame
