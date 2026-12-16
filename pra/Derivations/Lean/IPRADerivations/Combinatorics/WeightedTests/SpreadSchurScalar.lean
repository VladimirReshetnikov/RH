import IPRADerivations.Probability.Expectation
import IPRADerivations.Foundations.PowerTactics

/-! # Scalar Schur estimate for two summands

After multiplying the square bounds, exchange the reverse weights.
The arithmetic–geometric mean bound then pays for the cross term. -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Schur

open_ipra
open LeanProofs.IPRA.Probability.Expectation (two_mul_le)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {D R a b u v x y : PTm n}

theorem majorant_add (ha : Γ ⊢[PRAAx] le (D*pw a two) (u*x*R))
    (hb : Γ ⊢[PRAAx] le (D*pw b two) (v*y*R)) :
    Γ ⊢[PRAAx] le (D*pw (a+b) two) ((u+v)*(x+y)*R) := by
  ipra_rw [Common.pw_two a] at ha
  ipra_rw [Common.pw_two b] at hb
  ipra_rw [Common.pw_two (a+b)]
  have cross : Γ ⊢[PRAAx] le (two*(D*a*b)) (u*y*R+v*x*R) :=
    two_mul_le (le_congr (by ipra_ring) (by ipra_ring) (Common.mul_le_mul ha hb))
  ipra_le sl ha + sl cross + sl hb

#print axioms majorant_add

end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Schur
