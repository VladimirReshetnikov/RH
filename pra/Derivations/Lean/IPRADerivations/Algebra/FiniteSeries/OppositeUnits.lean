import IPRADerivations.Algebra.FiniteSeries.CoefficientSubtraction
import IPRADerivations.Algebra.FiniteSeries.CoefficientPowers

/-! # Opposite units and association to a power

If J b = 1 and P J + X^I = 0, then P = X^I (−b) and the inverse
of −b is −J. Only P needs a normalization hypothesis. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

variable [ModularCoefficients]

theorem coeff_opposite_of_sum (q F A B : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hA : Γ ⊢[PRAAx] coeffScale q F one A ≐ A) (hB : Γ ⊢[PRAAx] coeffScale q F one B ≐ B)
    (eq : Γ ⊢[PRAAx] coeffAdd q F A B ≐ coeffZero q F) :
    Γ ⊢[PRAAx] A ≐ coeffScale q F (pred q) B :=
  (coeff_sub_of_add _ _ _ _ _ hq hA hB eq).eqTrans (zero_scalar _ _ _ _ hq)

theorem coeff_opposite_units (q F R S J b : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F)
    (inv : Γ ⊢[PRAAx] coeffMul q F R S J b ≐ coeffUnit q F R S) :
    Γ ⊢[PRAAx] coeffMul q F R S (coeffScale q F (pred q) b) (coeffScale q F (pred q) J) ≐
      coeffUnit q F R S := by
  let U := coeffUnit q F R S
  have norm : Γ ⊢[PRAAx] coeffScale q F one U ≐ U :=
    (scalar_right_congr _ _ _ inv.eqSymm).eqTrans ((one_product _ _ _ _ _ _ hq).eqTrans inv)
  have minus : Γ ⊢[PRAAx] coeffScale q F one (coeffScale q F (pred q) U) ≐
      coeffScale q F (pred q) U := by
    refine (scale_mul _ _ _ _ _ hq).eqTrans ?_
    ipra_rw [one_mul] using [subst_coeffScale]
  have twice := coeff_opposite_of_sum _ _ _ _ hq norm minus (coeff_add_inverse _ _ _ hq norm)
  refine (coeff_mul_comm _ _ _ _ _ _ hq hF).eqTrans ?_
  refine (coeff_scalar_left _ _ _ _ _ _ _ hq).eqTrans (Prf.eqTrans ?_ twice.eqSymm)
  exact scalar_right_congr _ _ _ ((coeff_scalar_right _ _ _ _ _ _ _ hq hF).eqTrans
    (scalar_right_congr _ _ _ inv))

theorem coeff_associate_of_opposite (q F R S P J b X I : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (fixed : Γ ⊢[PRAAx] coeffMul q F R S (coeffUnit q F R S) P ≐ P)
    (inv : Γ ⊢[PRAAx] coeffMul q F R S J b ≐ coeffUnit q F R S)
    (root : Γ ⊢[PRAAx] coeffAdd q F (coeffMul q F R S P J) (coeffPower q F R S X I) ≐ coeffZero q F) :
    Γ ⊢[PRAAx] P ≐ coeffMul q F R S (coeffPower q F R S X I) (coeffScale q F (pred q) b) := by
  have pos := le_trans Common.one_le_two hq
  have unit := coeff_power_unit q F R S X I hq hF hR
  have norm := (scalar_right_congr _ _ one unit.eqSymm).eqTrans
    ((one_product _ _ _ _ _ _ pos).eqTrans unit)
  have neg := coeff_opposite_of_sum _ _ _ _ pos (one_product _ _ _ _ _ _ pos) norm root
  refine fixed.eqSymm.eqTrans ((coeff_mul_comm _ _ _ _ _ _ pos hF).eqTrans ?_)
  refine (mul_pair_congr _ _ _ _ (.eqRefl _) inv.eqSymm).eqTrans ?_
  refine (coeff_mul_assoc _ _ _ _ _ _ _ hq hF hR).eqSymm.eqTrans ?_
  refine (mul_pair_congr _ _ _ _ neg (.eqRefl _)).eqTrans ?_
  exact (coeff_scalar_left _ _ _ _ _ _ _ pos).eqTrans (coeff_scalar_right _ _ _ _ _ _ _ pos hF).eqSymm

#print axioms coeff_opposite_of_sum
#print axioms coeff_opposite_units
#print axioms coeff_associate_of_opposite

end LeanProofs.IPRA.Algebra.FiniteSeries
