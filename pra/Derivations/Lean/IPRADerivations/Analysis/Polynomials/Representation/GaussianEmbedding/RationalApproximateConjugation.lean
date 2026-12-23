import IPRADerivations.Analysis.Polynomials.Representation.GaussianEmbedding.RationalPolynomialConjugation

/-! # Conjugate transport with error in polynomial evaluation

The polynomial is rational. The value supplied at the first argument
can have an error of 1/(2R). The accuracy of the conjugate argument
pays for the other half of the error.
-/

set_option autoImplicit false
set_option maxHeartbeats 350000

namespace LeanProofs.IPRA.Analysis.RationalPolynomialConjugation

open_ipra
open GaussianRationalConjugation (point point_distance)
open GaussianRationalDistanceOrder (distance_radius_mono distance_triangle_same)
open GaussianRationalHorner (evaluate)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalVariableHornerBudget (accuracy)
open RationalPolynomialGaussianEmbedding (coefficients)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem approximate_conjugate (P m H R x y z : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hz : Γ ⊢[PRAAx] bounded z H one)
    (err : Γ ⊢[PRAAx] distanceBounded y (evaluate (coefficients P m) x) one (R+R))
    (near : Γ ⊢[PRAAx] distanceBounded (point x) z one
      (accuracy (coefficients P m) (one+H) (R+R))) :
    Γ ⊢[PRAAx] distanceBounded (point y) (evaluate (coefficients P m) z) one R := by
  have h := le_trans hR (le_add_right R R)
  have d := distance_triangle_same _ _ _ _ _ _ h (point_distance _ _ _ _ h err)
    (compare_conjugate P m H R x z hR hz near)
  exact distance_radius_mono _ _ _ _ _ _ h hR (le_congr (by ipra_ring : Γ ⊢[PRAAx] one*(R+R) ≐ (one+one)*R) (.eqRefl _) (le_refl _)) d

#print axioms approximate_conjugate

end LeanProofs.IPRA.Analysis.RationalPolynomialConjugation
