import IPRADerivations.Algebra.FiniteSeries.PowerSeparator

/-! # A unit gap supplies the normalized separator

Even when D is an arbitrary code, multiplying it by the
coefficient unit gives a witness with an exact inverse equation. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem separator_of_gap [ModularCoefficients] (q F R S A D : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (fixed : Γ ⊢[PRAAx] coeffMul q F R S (coeffUnit q F R S) A ≐ A)
    (inv : Γ ⊢[PRAAx] coeffMul q F R S
      (coeffAdd q F (coeffUnit q F R S) (coeffScale q F (pred q) A)) D ≐ coeffUnit q F R S) :
    let U := coeffUnit q F R S
    let E := coeffMul q F R S U D
    Γ ⊢[PRAAx] E ≐ coeffAdd q F U (coeffMul q F R S A E) := by
  intro U E
  let B := coeffMul q F R S A D
  have pos := le_trans Common.one_le_two hq
  have gap : Γ ⊢[PRAAx] coeffAdd q F E (coeffScale q F (pred q) B) ≐ U :=
    (sum_congr q F (.eqRefl E) (coeff_scalar_left _ _ _ _ _ _ _ pos).eqSymm).eqTrans
      ((add_mul_vec _ _ _ _ _ _ _ pos).eqSymm.eqTrans inv)
  have neg := coeff_add_inverse q F B pos (one_product _ _ _ _ _ _ pos)
  refine (zero_add_product _ _ _ _ _ _ pos).eqSymm.eqTrans ?_
  refine (sum_congr _ _ neg.eqSymm (.eqRefl _)).eqTrans ?_
  refine (add_assoc_vec _ _ _ _ _ pos).eqTrans ?_
  have finish : Γ ⊢[PRAAx] coeffAdd q F B U ≐ coeffAdd q F U (coeffMul q F R S A E) := by
    refine (add_comm_vec _ _ _ _).eqTrans (sum_congr _ _ (.eqRefl _) ?_)
    exact (mul_pair_congr _ _ _ _ ((coeff_mul_comm q F R S A U pos hF).eqTrans fixed).eqSymm (.eqRefl _)).eqTrans
      (coeff_mul_assoc _ _ _ _ _ _ _ hq hF hR)
  exact (sum_congr _ _ (.eqRefl _) ((add_comm_vec _ _ _ _).eqTrans gap)).eqTrans finish

#print axioms separator_of_gap

end LeanProofs.IPRA.Algebra.FiniteSeries
