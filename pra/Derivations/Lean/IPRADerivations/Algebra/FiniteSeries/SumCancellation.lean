import IPRADerivations.Algebra.FiniteSeries.SumNormalization
import IPRADerivations.Algebra.FiniteSeries.CoefficientSubtraction
import IPRADerivations.Algebra.FiniteSeries.GeometricInverse

/-! # Cancellation in sums of coefficient vectors, and the partial geometric sum

* `coeff_add_one_scaled_right`: `A + (1·B) = A + B`.
* `coeff_add_cancel_left`: `C + A = C + B` gives `A = B` for reduced `A`, `B`;
  nothing is asked of `C`.
* `geometric_partial`: `G_t + n^t = 1 + n·G_t` for the geometric sum
  `G_t = 1 + n + ⋯ + n^(t−1)`, with no hypothesis on `n`. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] [ModularCoefficients] [CoordinateCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

omit [ModularCoefficients] in
/-- Addition does not see the normalization of its second argument. -/
theorem coeff_add_one_scaled_right (q F A B : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] coeffAdd q F A (coeffScale q F one B) ≐ coeffAdd q F A B :=
  (add_comm_vec q F A _).eqTrans ((coeff_add_one_scaled q F B A hq).eqTrans (add_comm_vec q F B A))

/-- Cancellation of a common summand. -/
theorem coeff_add_cancel_left (q F A B C : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hA : Γ ⊢[PRAAx] coeffScale q F one A ≐ A) (hB : Γ ⊢[PRAAx] coeffScale q F one B ≐ B)
    (h : Γ ⊢[PRAAx] coeffAdd q F C A ≐ coeffAdd q F C B) : Γ ⊢[PRAAx] A ≐ B := by
  let C1 := coeffScale q F one C
  have red : Γ ⊢[PRAAx] coeffScale q F one C1 ≐ C1 := coeff_scale_one_scale q F one C hq
  have h' : Γ ⊢[PRAAx] coeffAdd q F A C1 ≐ coeffAdd q F B C1 :=
    (coeff_add_one_scaled_right q F A C hq).eqTrans
      ((add_comm_vec q F A C).eqTrans (h.eqTrans
        ((add_comm_vec q F C B).eqTrans (coeff_add_one_scaled_right q F B C hq).eqSymm)))
  refine (coeff_sub_of_add q F A C1 (coeffAdd q F B C1) hq hA red h').eqTrans ?_
  refine (add_assoc_vec q F B C1 _ hq).eqTrans ?_
  exact (sum_congr q F (.eqRefl B) (coeff_add_inverse q F C1 hq red)).eqTrans
    (coeff_add_zero_of_red q F B hq hB)

omit [ModularCoefficients] [CoordinateCoefficients] in
/-- The partial geometric sum: `G_t + n^t = 1 + n·G_t`. -/
theorem geometric_partial (q F R S m t : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] coeffAdd q F (geometric q F R S m t) (coeffPower q F R S m t) ≐
      coeffAdd q F (coeffUnit q F R S) (coeffMul q F R S m (geometric q F R S m t)) :=
  (geometric_succ q F R S m t).eqSymm.eqTrans (geometric_step q F R S m t hq hF).eqSymm

#print axioms coeff_add_one_scaled_right
#print axioms coeff_add_cancel_left
#print axioms geometric_partial

end LeanProofs.IPRA.Algebra.FiniteSeries
