import IPRADerivations.Algebra.DividedPowers.RationalMapIdentity

/-! # Moving the marked two-torsion point

Let x denote the new horizontal coordinate and X the old coordinate
with its argument multiplied by r. Write D = 1 + t x. The two
errors D X − r² x and D² V − r v satisfy a homogeneous linear
system after multiplication by D. The first error also controls
the logarithmic second derivative of D. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000

namespace LeanProofs.IPRA.Algebra.DividedPowers.Marked

open RationalMap

variable {R : Type*} [CommRing R]

/-- Equations relating the new coefficient a, old coefficient A,
horizontal multiplier t and relative speed r. -/
structure Change (a A t r : R) : Prop where
  tangent : t * a^2 = 4 + 4*t^2
  speed : r^4 = t^2 - 1
  quadratic : r^2 * A^2 = a^2 - 12*t

theorem horizontal_error (x v X V t r m : R) :
    let D := 1 + t*x
    let dD := t*m*v
    D * (dD*X + D*(m*r*V) - r^2*(m*v)) =
      dD * (D*X - r^2*x) + m*r * (D^2*V - r*v) := by
  dsimp only
  ring

theorem velocity_error (a A x v X V t r m : R) (h : Change a A t r)
    (hv : v^2 = H a x) :
    let D := 1 + t*x
    let dD := t*m*v
    D * (2*D*dD*V + D^2*(m*r*K A X) - r*(m*K a x)) =
      2*dD * (D^2*V - r*v) +
        m*r*D * (6*(D*X + r^2*x) + A^2*D) * (D*X - r^2*x) := by
  dsimp only
  unfold K
  unfold H at hv
  linear_combination 2*t*m*r*hv + (m*r*x*(1+t*x)^2)*h.quadratic +
    6*m*r*x^2*(1+t*x)*h.speed + m*r*x^2*(3+t*x)*h.tangent

theorem log_second (a x v X t r m : R)
    (ht : t*a^2 = 4 + 4*t^2) (hr : r^4 = t^2 - 1)
    (hv : v^2 = H a x) (hx : (1+t*x)*X = r^2*x) :
    let D := 1 + t*x
    D * (t*m^2*K a x) - (t*m*v)^2 =
      2 * D^2 * (m^2 * (x + t - r^2 * X)) := by
  dsimp only
  unfold K
  unfold H at hv
  linear_combination -t^2*m^2*hv + m^2*x*ht +
    2*m^2*x*(1+t*x)*hr + 2*m^2*r^2*(1+t*x)*hx

#print axioms horizontal_error
#print axioms velocity_error
#print axioms log_second

end LeanProofs.IPRA.Algebra.DividedPowers.Marked
