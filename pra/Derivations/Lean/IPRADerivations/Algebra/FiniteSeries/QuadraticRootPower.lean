import IPRADerivations.Algebra.FiniteSeries.RootPowerAction

/-! # Removing scalar powers using a quadratic root

Suppose ρ² = pU. To replace a factor p^v, combine it with U^v
and move ρ^(2v) to the residual power of ρ. All exponents are
object-language terms. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def quadraticWeight (q F R S ρ U a u : PTm n) :=
  coeffMul q F R S (coeffPower q F R S U u)
    (coeffPower q F R S ρ (monus a (two*u)))
omit [Coefficients] in
ipra_subst quadraticWeight [subst_coeffMul,subst_coeffPower]

theorem quadratic_power_shift (q F R S p ρ U u v n₀ : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (root : Γ ⊢[PRAAx] coeffPower q F R S ρ two ≐ coeffScale q F p U) :
    let pow := coeffPower q F R S
    let mul := coeffMul q F R S
    Γ ⊢[PRAAx] coeffScale q F (pw p v) (mul (pow U (u+v)) (pow ρ n₀)) ≐
      mul (pow U u) (pow ρ (v*two+n₀)) := by
  have pos := le_trans Common.one_le_two hq
  refine Prf.eqTrans ?_ (mul_pair_congr _ _ _ _ (.eqRefl _)
    (coeff_power_add _ _ _ _ _ _ _ hq hF hR)).eqSymm
  refine Prf.eqTrans ?_ (mul_pair_congr _ _ _ _ (.eqRefl _)
    (mul_pair_congr _ _ _ _ (coeff_root_power _ _ _ _ _ _ _ _ _ hq hF hR root) (.eqRefl _))).eqSymm
  ipra_rw [coeff_power_add _ _ _ _ _ _ _ hq hF hR,coeff_mul_assoc _ _ _ _ _ _ _ hq hF hR,
    coeff_scalar_left _ _ _ _ _ _ _ pos,coeff_scalar_right _ _ _ _ _ _ _ pos hF]
    using [subst_coeffScale,subst_coeffMul]

theorem quadratic_weight_shift (q F R S p ρ U a b u v : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (root : Γ ⊢[PRAAx] coeffPower q F R S ρ two ≐ coeffScale q F p U)
    (hi : Γ ⊢[PRAAx] le (two*u) a) (ho : Γ ⊢[PRAAx] le (two*(u+v)) (a+b)) :
    Γ ⊢[PRAAx] coeffScale q F (pw p v) (quadraticWeight q F R S ρ U (a+b) (u+v)) ≐
      coeffMul q F R S (quadraticWeight q F R S ρ U a u) (coeffPower q F R S ρ b) := by
  have e : Γ ⊢[PRAAx] v*two + monus (a+b) (two*(u+v)) ≐ monus a (two*u) + b := by
    ipra_lc natEq (eq_add_of_le hi) - natEq (eq_add_of_le ho)
  unfold quadraticWeight
  refine (quadratic_power_shift _ _ _ _ _ _ _ _ _ _ hq hF hR root).eqTrans ?_
  refine Prf.eqTrans ?_ (coeff_mul_assoc _ _ _ _ _ _ _ hq hF hR).eqSymm
  exact mul_pair_congr _ _ _ _ (.eqRefl _) ((coeff_power_congr _ _ _ _ (.eqRefl _) e).eqTrans
    (coeff_power_add _ _ _ _ _ _ _ hq hF hR))

#print axioms quadratic_power_shift
#print axioms quadratic_weight_shift

end LeanProofs.IPRA.Algebra.FiniteSeries
