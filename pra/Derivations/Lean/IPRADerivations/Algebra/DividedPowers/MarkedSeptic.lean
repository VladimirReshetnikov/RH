import IPRADerivations.Algebra.DividedPowers.MarkedIdentity

/-! # Relative speed and Gaussian balance for the degree-seven chart

Put λ = w, α = η²k = 2w − 1 and 4u = 1 + w. Rescale the old
curve by ηλ relative to the new one. At common speed seven
the two Gaussian coefficients are integral. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.Algebra.DividedPowers.Marked

variable {R : Type*} [CommRing R]

theorem septic_change (a A w η k : R) (hw : w^2 + 2 = w)
    (hη : η^4 = -1) (hα : η^2 * k = 2*w - 1)
    (ha : a^2 = 6 + 3*w) (hA : A^2 = 3*k) :
    Change a A (1+w) (η*w) := by
  constructor
  · rw [ha]
    linear_combination -hw
  · rw [mul_pow,hη]
    linear_combination -(w^2 + w) * hw
  · rw [mul_pow,hA,ha]
    linear_combination 3*w^2*hα + (6*w + 3)*hw

theorem septic_balance (w : R) (hw : w^2 + 2 = w) :
    7 * (3+w) - 14*(2*w-1)*w^2 = 7^2 * (1+w) := by
  linear_combination -(28*w + 14)*hw

#print axioms septic_change
#print axioms septic_balance

end LeanProofs.IPRA.Algebra.DividedPowers.Marked
