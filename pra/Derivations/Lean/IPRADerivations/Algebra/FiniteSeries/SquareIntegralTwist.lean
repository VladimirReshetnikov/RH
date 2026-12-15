import IPRADerivations.Algebra.FiniteSeries.ScaledSeeds
import IPRADerivations.Algebra.FiniteSeries.IntegralTwist

/-! # A quadratic twist with its inverse norm

Keep the speed before lifting. Its norm relation is needed for
the Euler projection, while the integral quotient uses the lift. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def squareIntegralTwist (p k F R S d Z g Y : PTm n) :=
  neg (dvd p g) ⋏ inverseNormResidue p k F R S Z g (inverseNormError p k F R S Z g) ⋏
    integralTwist p k F R S d two (coeffLift p k F R S Z) g Y
omit [Coefficients] in
ipra_subst squareIntegralTwist [dvd,rem,subst_inverseNormResidue,subst_inverseNormError,
  subst_integralTwist,subst_coeffLift]

#print axioms subst_squareIntegralTwist

end LeanProofs.IPRA.Algebra.FiniteSeries
