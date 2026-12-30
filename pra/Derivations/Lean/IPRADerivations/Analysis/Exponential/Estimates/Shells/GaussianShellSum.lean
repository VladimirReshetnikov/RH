import IPRADerivations.Analysis.Exponential.Estimates.Shells.GaussianShellBudget
import IPRADerivations.Analysis.FiniteOperations.FiniteSums.GaussianUniformFiniteSumBound
import IPRADerivations.Analysis.Polynomials.Coefficients.NamedCoefficients.GaussianCoefficientNameBounds

/-!
# Summing a polynomially weighted Gaussian shell

The length may be the number of points in a shell or the size of its
enclosing box, with zero terms away from the shell in the latter case.
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianShellDecay

open_ipra

open GaussianShellBudget (rate polynomial_budget)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianRationalFiniteSum (sum)
open GaussianRationalMetric (bounded)
open GaussianUniformFiniteSumBound (summandsBounded uniform_sum_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Each of the first `k` entries has norm at most
`(2r+1)^d / 2^((2(N+d)+1)r)`. -/
def termBound (f : PTm 2) (k x N d r : PTm n) : Fm PTm n :=
  summandsBounded f k x (pw (succ (two * r)) d) (unit (rate (N + d) r))

ipra_subst termBound

theorem sum_le (f : PTm 2) (k x N d r : PTm n)
    (hk : Γ ⊢[PRAAx] le k (pw (succ (two * r)) N))
    (h : Γ ⊢[PRAAx] termBound f k x N d r) :
    Γ ⊢[PRAAx] bounded (sum f k x) one (unit r) := by
  have hB := unit_positive (Γ := Γ) (rate (N + d) r)
  have bound := uniform_sum_bound f k x (pw (succ (two * r)) d) _ hB h
  have radius : Γ ⊢[PRAAx] le (k * pw (succ (two * r)) d * unit r)
      (one * unit (rate (N + d) r)) :=
    le_congr (.eqRefl _) (one_mul _).eqSymm
      (le_trans (mul_le_mul_right (unit r) (mul_le_mul_right (pw (succ (two * r)) d) hk))
        (polynomial_budget N d r))
  exact bounded_radius_mono _ _ _ _ _ hB (unit_positive r) radius bound

theorem box_sum_le (f : PTm 2) (x N d r : PTm n)
    (h : Γ ⊢[PRAAx] termBound f (pw (succ (two * r)) N) x N d r) :
    Γ ⊢[PRAAx] bounded (sum f (pw (succ (two * r)) N) x) one (unit r) :=
  sum_le f _ x N d r (le_refl _) h

theorem sum_le_closed (f : PTm 2) : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 5
    (le (var 0) (pw (succ (two * var 4)) (var 2)) ⟶
      termBound f (var 0) (var 1) (var 2) (var 3) (var 4) ⟶
      bounded (sum f (var 0) (var 1)) one (unit (var 4))) :=
  closeUniv 5 (.impI (.impI (sum_le f _ _ _ _ _ Prf.hyp1 Prf.hyp0)))

#print axioms sum_le
#print axioms box_sum_le
#print axioms sum_le_closed

end LeanProofs.IPRA.Analysis.GaussianShellDecay
