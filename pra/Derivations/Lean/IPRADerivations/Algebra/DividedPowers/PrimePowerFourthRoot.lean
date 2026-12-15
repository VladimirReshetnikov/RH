import IPRADerivations.Algebra.DividedPowers.FourthRootLift
import IPRADerivations.Algebra.DividedPowers.PrimePowerRootLift

/-! # Fourth roots of negative units at odd prime powers

When γ⁴ = X − δ and Xᴰ = pU, use the relative error X/δ.
The power Dk annihilates it modulo pᵏ, with D and k terms. -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
  (primePowerInverse subst_primePowerInverse prime_power_inverse)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.PTm (num)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def primePowerFourthRoot (q F R S p k D δ γ X : PTm n) :=
  fourthRootLift q F R S γ (coeffScale q F (primePowerInverse p k δ) X)
    (primePowerInverse p k (num 32)) (D*k)
omit [Coefficients] in
ipra_subst primePowerFourthRoot [subst_fourthRootLift,subst_coeffScale,subst_primePowerInverse]

variable [ModularCoefficients] (c : TableContext Γ)

theorem constant_table_power_four (a : PTm n) :
    constantTable c (coeffPower c.q c.F c.R c.S a (two*two)) = constantTable c a ^ 4 := by
  rw [constant_table_congr c (coeff_power_mul _ _ _ _ _ _ _ c.hq c.hF c.hR),
    constant_table_power_two, constant_table_power_two, ← pow_mul]

theorem prime_power_fourth_root (p k D δ γ X U : PTm n)
    (hq : c.q = pw p k) (hk : Γ ⊢[PRAAx] le one k) (len : Γ ⊢[PRAAx] le one c.N)
    (hp : Γ ⊢[PRAAx] prime p) (odd : Γ ⊢[PRAAx] rem p two ≐ one)
    (unit : Γ ⊢[PRAAx] neg (dvd p δ))
    (start : constantTable c γ ^ 4 = constantTable c X - tableScalar c δ)
    (root : Γ ⊢[PRAAx] coeffPower c.q c.F c.R c.S X D ≐ coeffScale c.q c.F p U) :
    let a := primePowerFourthRoot c.q c.F c.R c.S p k D δ γ X
    Γ ⊢[PRAAx] coeffPower c.q c.F c.R c.S a (two*two) ≐
      coeffScale c.q c.F (pred c.q) (coeffScalar c.q c.F c.R c.S δ) := by
  intro a
  refine of_table_const_exact c len (coeff_power_unit _ _ _ _ _ _ c.hq c.hF c.hR) ?_ ?_
  · exact (coeff_scalar_right _ _ _ _ _ _ _ (table_modulus_pos c) c.hF).eqTrans
      (scalar_right_congr _ _ _ (scalar_unit_fixed _ _ _ _ _ c.hq c.hF c.hR))
  refine (constant_table_power_four c a).trans (Eq.trans ?_
    (of_table_const_neg c (coeffScalar c.q c.F c.R c.S δ)).symm)
  obtain ⟨parity, inv⟩ := lift_parameters c p k hq hk hp odd
  let b := primePowerInverse p k δ
  refine fourth_root_lift c (-tableScalar c δ) γ (coeffScale c.q c.F b X) _ (D*k) parity inv ?_ ?_
  · refine (coeff_power_scaled _ _ _ _ _ _ _ c.hq c.hF c.hR).eqTrans
      (Prf.eqTrans (scalar_right_congr _ _ _ ?_) (scalar_zero_vec _ _ _))
    have h := c.hq
    have hr := c.hR
    rw [hq] at h hr root ⊢
    exact coeff_parameter_nilpotent _ _ _ _ _ _ _ _ h c.hF hr root
  · have inverse := table_scalar_inverse c δ b (by rw [hq]; exact prime_power_inverse _ _ _ hp hk unit)
    rw [start, constant_table_scale]
    linear_combination -constantTable c X * inverse

#print axioms subst_primePowerFourthRoot
#print axioms constant_table_power_four
#print axioms prime_power_fourth_root

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
