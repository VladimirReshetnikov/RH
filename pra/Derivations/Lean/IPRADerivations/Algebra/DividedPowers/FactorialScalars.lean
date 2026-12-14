import IPRADerivations.Algebra.DividedPowers.CurveHistory
import IPRADerivations.Algebra.FiniteSeries.PrimeScalar

/-! # Factorial scaling of constants and derivatives

Passing from Taylor coefficients to derivatives fixes constant series
and absorbs the index factor introduced by differentiation.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Analysis.Products (fact)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem factorial_constant (q F i b : PTm n)
    (hb : Γ ⊢[PRAAx] coeffScale q F one b ≐ b) :
    Γ ⊢[PRAAx] coeffScale q F (fact i) (inst2 constantBody i (constantData q F b)) ≐
      inst2 constantBody i (constantData q F b) := by
  ipra_cases (zero_or_succ i) as [z,s] with [hb]
  · ipra_rw [z,constant_zero,fact_zero] using [subst_coeffScale,subst_inst2,fact]
    exact hb
  · ipra_rw [s,constant_succ] using [subst_coeffScale,subst_inst2,fact]
    exact scalar_zero_vec _ _ _

theorem factorial_scale_succ (q F i x : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] coeffScale q F (fact i) (coeffScale q F (succ i) x) ≐
      coeffScale q F (fact (succ i)) x := by
  ipra_rw [fact_succ] using [subst_coeffScale,fact]
  exact scale_mul _ _ _ _ _ hq

theorem factorial_unit_constant (q F R S i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    let u := coeffUnit q F R S
    Γ ⊢[PRAAx] coeffScale q F (fact i) (inst2 constantBody i (constantData q F u)) ≐
      inst2 constantBody i (constantData q F u) :=
  factorial_constant _ _ _ _ (coeff_unit_one _ _ _ _ hq hF hR)

#print axioms factorial_constant
#print axioms factorial_scale_succ
#print axioms factorial_unit_constant

end LeanProofs.IPRA.Algebra.DividedPowers
