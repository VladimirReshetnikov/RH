import IPRADerivations.Algebra.FiniteSeries.CoefficientPeriodic

/-! # Solving a linear equation by a geometric inverse

Given G = 1 + NG, the equation B = Z + NB forces GZ = 1·B.
Both sides are products, so their common summand can be cancelled
without any assumption about the encoding of B or Z. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem coeff_exchange (q F R S G N B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    let mul := coeffMul q F R S
    Γ ⊢[PRAAx] mul G (mul N B) ≐ mul N (mul G B) := by
  refine (coeff_mul_assoc _ _ _ _ _ _ _ hq hF hR).eqSymm.eqTrans ?_
  refine (mul_pair_congr _ _ _ _ (coeff_mul_comm _ _ _ _ _ _ (le_trans Common.one_le_two hq) hF)
    (.eqRefl _)).eqTrans ?_
  exact coeff_mul_assoc _ _ _ _ _ _ _ hq hF hR

variable [ModularCoefficients]

theorem geometric_equation (q F R S G N B Z : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (inv : Γ ⊢[PRAAx] coeffAdd q F (coeffUnit q F R S) (coeffMul q F R S N G) ≐ G)
    (eq : Γ ⊢[PRAAx] B ≐ coeffAdd q F Z (coeffMul q F R S N B)) :
    Γ ⊢[PRAAx] coeffMul q F R S G Z ≐ coeffMul q F R S (coeffUnit q F R S) B := by
  have pos := le_trans Common.one_le_two hq
  let mul := coeffMul q F R S
  let u := coeffUnit q F R S
  let T := mul (mul N G) B
  have common : Γ ⊢[PRAAx] coeffAdd q F (mul G Z) T ≐ coeffAdd q F (mul u B) T := by
    have swap := (coeff_exchange q F R S G N B hq hF hR).eqTrans
      (coeff_mul_assoc q F R S N G B hq hF hR).eqSymm
    refine (sum_congr _ _ (.eqRefl _) swap.eqSymm).eqTrans ?_
    refine (mul_add_vec _ _ _ _ _ _ _ pos).eqSymm.eqTrans ?_
    refine (mul_pair_congr _ _ _ _ inv.eqSymm eq.eqSymm).eqTrans ?_
    exact add_mul_vec _ _ _ _ _ _ _ pos
  have trim (A D : PTm n) : Γ ⊢[PRAAx] coeffAdd q F (mul A D) (coeffZero q F) ≐ mul A D :=
    (add_comm_vec _ _ _ _).eqTrans (zero_add_product _ _ _ _ _ _ pos)
  exact (trim G Z).eqSymm.eqTrans
    ((coeff_cancel_right _ _ _ _ _ pos (one_product _ _ _ _ _ _ pos) common).eqTrans (trim u B))

theorem geometric_equation_scaled (q F R S G N B c C H : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (inv : Γ ⊢[PRAAx] coeffAdd q F (coeffUnit q F R S) (coeffMul q F R S N G) ≐ G)
    (eq : Γ ⊢[PRAAx] B ≐ coeffAdd q F
      (coeffScale q F c (coeffMul q F R S C H)) (coeffMul q F R S N B)) :
    Γ ⊢[PRAAx] coeffScale q F c (coeffMul q F R S C (coeffMul q F R S G H)) ≐
      coeffMul q F R S (coeffUnit q F R S) B := by
  refine (scalar_right_congr _ _ _ (coeff_exchange _ _ _ _ _ _ _ hq hF hR)).eqTrans ?_
  refine (coeff_scalar_right _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) hF).eqSymm.eqTrans ?_
  exact geometric_equation _ _ _ _ _ _ _ _ hq hF hR inv eq

#print axioms coeff_exchange
#print axioms geometric_equation
#print axioms geometric_equation_scaled

end LeanProofs.IPRA.Algebra.FiniteSeries
