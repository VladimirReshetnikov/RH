import IPRADerivations.Algebra.FiniteSeries.CoefficientPeriodic

/-! # Moving a summand across a modular equality

Use multiplication by the predecessor of the modulus for negation.
Only the code that appears alone after the move needs normalization. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

private theorem coeff_move (q F X Y U V : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hY : Γ ⊢[PRAAx] coeffScale q F one Y ≐ Y)
    (opp : Γ ⊢[PRAAx] coeffAdd q F U V ≐ coeffZero q F)
    (eq : Γ ⊢[PRAAx] X ≐ coeffAdd q F Y U) :
    Γ ⊢[PRAAx] coeffAdd q F X V ≐ Y := by
  refine (sum_congr _ _ eq (.eqRefl _)).eqTrans ((add_assoc_vec _ _ _ _ _ hq).eqTrans ?_)
  refine (sum_congr _ _ hY.eqSymm opp).eqTrans ((add_comm_vec _ _ _ _).eqTrans ?_)
  exact (zero_scalar _ _ _ _ hq).eqTrans hY

variable [ModularCoefficients]

theorem coeff_add_of_sub (q F A B Z : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hB : Γ ⊢[PRAAx] coeffScale q F one B ≐ B)
    (hZ : Γ ⊢[PRAAx] coeffScale q F one Z ≐ Z)
    (eq : Γ ⊢[PRAAx] A ≐ coeffAdd q F Z (coeffScale q F (pred q) B)) :
    Γ ⊢[PRAAx] coeffAdd q F A B ≐ Z :=
  coeff_move _ _ _ _ _ _ hq hZ ((add_comm_vec _ _ _ _).eqTrans (coeff_add_inverse _ _ _ hq hB)) eq

theorem coeff_sub_of_add (q F A B Z : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hA : Γ ⊢[PRAAx] coeffScale q F one A ≐ A)
    (hB : Γ ⊢[PRAAx] coeffScale q F one B ≐ B)
    (eq : Γ ⊢[PRAAx] coeffAdd q F A B ≐ Z) :
    Γ ⊢[PRAAx] A ≐ coeffAdd q F Z (coeffScale q F (pred q) B) :=
  (coeff_move _ _ _ _ _ _ hq hA (coeff_add_inverse _ _ _ hq hB) eq.eqSymm).eqSymm

#print axioms coeff_add_of_sub
#print axioms coeff_sub_of_add

end LeanProofs.IPRA.Algebra.FiniteSeries
