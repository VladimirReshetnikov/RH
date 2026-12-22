import IPRADerivations.Algebra.GroupAlgebra.GaussianNorm
import IPRADerivations.Foundations.NaturalDistance

/-!
# Distance between Gaussian integers

The real and imaginary parts are differences of natural coefficients.
Apply the signed pair bounds to each part and sum their contributions.
-/

namespace LeanProofs.IPRA.Algebra.GaussianNorm

open_ipra
open LeanProofs.IPRA.Foundations.NaturalDistance (absd_cross absd_pair_triangle)

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- The ℓ¹ distance between two values presented by four coefficients each. -/
abbrev dist (a b : Fin 4 → PTm k) : PTm k :=
  gnorm (a 0 + b 2) (a 1 + b 3) (a 2 + b 0) (a 3 + b 1)

theorem dist_triangle (u v w : Fin 4 → PTm k) :
    Γ ⊢[PRAAx] le (dist u w) (dist u v + dist v w) :=
  add_component_bounds (absd_pair_triangle (u 0) (u 2) (v 0) (v 2) (w 0) (w 2))
    (absd_pair_triangle (u 1) (u 3) (v 1) (v 3) (w 1) (w 3))

theorem norm_le_add_dist (u v : Fin 4 → PTm k) :
    Γ ⊢[PRAAx] le (gnorm (v 0) (v 1) (v 2) (v 3)) (gnorm (u 0) (u 1) (u 2) (u 3) + dist u v) :=
  add_component_bounds (absd_cross (u 0) (u 2) (v 0) (v 2)) (absd_cross (u 1) (u 3) (v 1) (v 3))

end LeanProofs.IPRA.Algebra.GaussianNorm
