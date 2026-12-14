import IPRADerivations.Algebra.FiniteSeries.WeightedInput
import IPRADerivations.Algebra.FiniteSeries.InputDivisibility
import IPRADerivations.Algebra.FiniteSeries.ScalarCoefficient

/-! # Test a cleared row on the original coefficient

Suppose a row is multiplied by w with w·f = p^m modulo p^k,
where f = p^v u and u is a unit. A congruence on the raw row
modulo p^v suffices for the input test at precision p^k. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

variable [ModularCoefficients]

theorem raw_scalar_input (p k m v F w f u j A B T : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (lo : Γ ⊢[PRAAx] le one v) (room : Γ ⊢[PRAAx] le (m+v) k)
    (factor : Γ ⊢[PRAAx] f ≐ pw p v * u)
    (inv : Γ ⊢[PRAAx] rem (j*u) (pw p k) ≐ one)
    (clear : Γ ⊢[PRAAx] rem (w*f) (pw p k) ≐ rem (pw p m) (pw p k))
    (row : Γ ⊢[PRAAx] entry T m ≐ coeffScale (pw p k) F w A)
    (test : let q := pw p k
      Γ ⊢[PRAAx] coeffDivisible q F (pw p v)
        (coeffAdd q F A (coeffScale q F (pw p (pred v) * u) B))) :
    Γ ⊢[PRAAx] scalarInputTest p k F m T B := by
  have hq := pw_one_le hp k
  have hi := le_trans (le_add_left v m) room
  have top := coeff_top_relation _ _ _ _ _ _ _ hp lo hi test
  unfold scalarInputTest
  refine coeff_zero_of_unit_scale _ _ _ _ _ hq inv ?_ ?_
  · refine (scalar_sum_vec _ _ _ _ _ hq).eqTrans ?_
    ipra_rw [scale_mul _ _ _ _ _ hq,scale_mul _ _ _ _ _ hq,one_mul,one_mul] using [subst_coeffAdd,subst_coeffScale]
  · refine (scalar_sum_vec _ _ _ _ _ hq).eqTrans (Prf.eqTrans ?_ top)
    refine sum_congr _ _ ?_ (.eqRefl _)
    refine (scalar_right_congr _ _ _ (scalar_right_congr _ _ _ row)).eqTrans ?_
    exact coeff_weighted_input _ _ _ _ _ _ _ _ _ hp room factor clear

#print axioms raw_scalar_input

end LeanProofs.IPRA.Algebra.FiniteSeries
