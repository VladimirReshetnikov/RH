import IPRADerivations.Algebra.FiniteSeries.QuadraticRootPower

/-! # Restore both factors of a quadratic weight

Multiplying by the removed scalar gives the full power. An extra
factor of ρ also removes one factor V when UV = 1. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem quadratic_weight_power (q F R S p ρ U a u : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (root : Γ ⊢[PRAAx] coeffPower q F R S ρ two ≐ coeffScale q F p U)
    (hi : Γ ⊢[PRAAx] le (two*u) a) :
    Γ ⊢[PRAAx] coeffScale q F (pw p u) (quadraticWeight q F R S ρ U a u) ≐
      coeffPower q F R S ρ a := by
  have e : Γ ⊢[PRAAx] a ≐ u*two + monus a (two*u) :=
    (eq_add_of_le hi).eqTrans (congrAdd (mul_comm _ _) (.eqRefl _))
  refine Prf.eqSymm ((coeff_power_congr _ _ _ _ (.eqRefl _) e).eqTrans ?_)
  refine (coeff_power_add _ _ _ _ _ _ _ hq hF hR).eqTrans ?_
  exact (mul_pair_congr _ _ _ _ (coeff_root_power _ _ _ _ _ _ _ _ _ hq hF hR root)
    (.eqRefl _)).eqTrans (coeff_scalar_left _ _ _ _ _ _ _ (le_trans Common.one_le_two hq))

theorem quadratic_power_inverse (q F R S p ρ U V r : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (root : Γ ⊢[PRAAx] coeffPower q F R S ρ two ≐ coeffScale q F p U)
    (inv : Γ ⊢[PRAAx] coeffMul q F R S U V ≐ coeffUnit q F R S) :
    let mul := coeffMul q F R S
    let pow := coeffPower q F R S
    Γ ⊢[PRAAx] mul ρ (mul (pow ρ (succ r)) V) ≐ coeffScale q F p (pow ρ r) := by
  have pos := le_trans Common.one_le_two hq
  have pair : Γ ⊢[PRAAx] coeffMul q F R S ρ (coeffPower q F R S ρ (succ r)) ≐
      coeffMul q F R S (coeffPower q F R S ρ r) (coeffScale q F p U) := by
    refine (coeff_mul_comm _ _ _ _ _ _ pos hF).eqTrans ((coeff_power_succ _ _ _ _ _ _).eqSymm.eqTrans ?_)
    refine (coeff_power_congr _ _ _ _ (.eqRefl _) (show Γ ⊢[PRAAx] succ (succ r) ≐ r+two by ipra_ring)).eqTrans ?_
    exact (coeff_power_add _ _ _ _ _ _ _ hq hF hR).eqTrans (mul_pair_congr _ _ _ _ (.eqRefl _) root)
  refine (coeff_mul_assoc _ _ _ _ _ _ _ hq hF hR).eqSymm.eqTrans ?_
  refine (mul_pair_congr _ _ _ _ pair (.eqRefl _)).eqTrans ?_
  refine (coeff_mul_assoc _ _ _ _ _ _ _ hq hF hR).eqTrans ?_
  ipra_rw [coeff_scalar_left _ _ _ _ _ _ _ pos,inv,coeff_scalar_right _ _ _ _ _ _ _ pos hF]
    using [subst_coeffScale,subst_coeffMul]
  exact scalar_right_congr _ _ _ ((coeff_mul_comm _ _ _ _ _ _ pos hF).eqTrans
    (coeff_power_unit _ _ _ _ _ _ hq hF hR))

theorem quadratic_weight_product (q F R S p ρ U V r u χ : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (root : Γ ⊢[PRAAx] coeffPower q F R S ρ two ≐ coeffScale q F p U)
    (inv : Γ ⊢[PRAAx] coeffMul q F R S U V ≐ coeffUnit q F R S)
    (hi : Γ ⊢[PRAAx] le (two*u) (succ r)) :
    let mul := coeffMul q F R S
    let w := quadraticWeight q F R S ρ U (succ r) u
    Γ ⊢[PRAAx] mul ρ (coeffScale q F (pw p u) (mul w (mul V χ))) ≐
      coeffScale q F p (mul (coeffPower q F R S ρ r) χ) := by
  have pos := le_trans Common.one_le_two hq
  have reduce := (coeff_scalar_left q F R S (pw p u) (quadraticWeight q F R S ρ U (succ r) u)
    (coeffMul q F R S V χ) pos).eqSymm.eqTrans (mul_pair_congr _ _ _ _
      (quadratic_weight_power _ _ _ _ _ _ _ _ _ hq hF hR root hi) (.eqRefl _))
  refine (mul_pair_congr _ _ _ _ (.eqRefl _) reduce).eqTrans ?_
  refine (mul_pair_congr _ _ _ _ (.eqRefl _) (coeff_mul_assoc _ _ _ _ _ _ _ hq hF hR).eqSymm).eqTrans ?_
  refine (coeff_mul_assoc _ _ _ _ _ _ _ hq hF hR).eqSymm.eqTrans ?_
  exact (mul_pair_congr _ _ _ _ (quadratic_power_inverse _ _ _ _ _ _ _ _ _ hq hF hR root inv)
    (.eqRefl _)).eqTrans (coeff_scalar_left _ _ _ _ _ _ _ pos)

#print axioms quadratic_weight_power
#print axioms quadratic_power_inverse
#print axioms quadratic_weight_product

end LeanProofs.IPRA.Algebra.FiniteSeries
