import IPRADerivations.Combinatorics.WeightedTests.SpreadGaugeSplitting

/-! # A cleared gauge estimate from three determinant factors

The three fractions C/P, U/Q and A/K are the common, exceptional
and complementary squared discriminants. The full determinant Z/R
bounds their product. Only the leading minor d and the row index
den need to be cancelled in the second step. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Gauges

open_ipra

variable {a : ℕ} {Γ : List (Fm PTm a)}
variable {D G T z I τ C P U Q A K Z R d x den M j f : PTm a}

theorem three_factors (hp : Γ ⊢[PRAAx] le one P) (hq : Γ ⊢[PRAAx] le one Q)
    (common : Γ ⊢[PRAAx] le (D*P) (pw I two*C))
    (minor : Γ ⊢[PRAAx] le (pw (z*d) two*Q) (U*pw x two))
    (product : Γ ⊢[PRAAx] le (C*U*A*R) (Z*(P*Q*K))) :
    Γ ⊢[PRAAx] le (D*pw (z*d) two*A*R) (pw I two*Z*pw x two*K) := by
  apply Common.mul_cancel_le (Common.one_le_mul _ _ hp hq)
  have low := mul_le_mul_right (A*R) (Common.mul_le_mul common minor)
  have high := mul_le_mul_left (pw I two*pw x two) product
  exact le_trans (le_congr (by ipra_ring) (.eqRefl _) low)
    (le_congr (by ipra_ring) (by ipra_ring) high)

theorem split_of_factors (hd : Γ ⊢[PRAAx] le one d) (hi : Γ ⊢[PRAAx] le one den)
    (hr : Γ ⊢[PRAAx] le one R) (hk : Γ ⊢[PRAAx] le one K)
    (factors : Γ ⊢[PRAAx] le (D*pw (z*d) two*A*R) (pw I two*Z*pw x two*K))
    (full : Γ ⊢[PRAAx] le (pw (τ*den) two*Z) (pw (pw M (two*j*f)*d) two*R))
    (scale : Γ ⊢[PRAAx] G*pw den two ≐ pw (pw M (two*j*f)*x*T) two) :
    Γ ⊢[PRAAx] splitBound D G T z I τ A K := by
  refine .andI hk ?_
  apply Common.mul_cancel_le (Common.one_le_mul _ _ hr
    (pw_one_le (Common.one_le_mul _ _ hd hi) two))
  have low := mul_le_mul_left (pw (τ*den*T) two) factors
  have high := mul_le_mul_left (pw I two*pw (x*T) two*K) full
  refine le_trans (le_congr (by ipra_pow_eq) (.eqRefl _) low) ?_
  have eq : Γ ⊢[PRAAx] R*pw (d*den) two*(pw I two*(G*K)) ≐
      R*pw d two*pw I two*K*(G*pw den two) := by ipra_pow_eq
  ipra_rw [eq,scale]
  exact le_congr (by ipra_pow_eq) (by ipra_pow_eq) high

#print axioms three_factors
#print axioms split_of_factors

end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Gauges
