import IPRADerivations.Algebra.DividedPowers.QuadraticIteration
import IPRADerivations.Algebra.DividedPowers.TableDerivativeFactor
import IPRADerivations.Algebra.FiniteSeries.InverseScalarAction
import IPRADerivations.Algebra.FiniteSeries.RootPowerAction

/-! # Lifting a square root with residue two

For a nilpotent r, solve 2a² = 8 − rz with a = 2 − 4rU.
The auxiliary equation U = z/32 + rU² is contractive in r.
Only the scalar 32 needs an inverse. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.PTm (num)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def squareLiftCorrection (q F R S r z j i : PTm n) :=
  let U := quadraticIterate q F R S r (coeffScale q F j z) i
  coeffScale q F (pred q) (coeffScale q F (num 4) U)
omit [Coefficients] in
ipra_subst squareLiftCorrection [subst_quadraticIterate,subst_coeffScale]

def squareLift (q F R S r z j i : PTm n) :=
  let two' := coeffScale q F two (coeffUnit q F R S)
  coeffAdd q F two' (coeffMul q F R S r (squareLiftCorrection q F R S r z j i))
omit [Coefficients] in
ipra_subst squareLift [subst_squareLiftCorrection,subst_coeffScale,subst_coeffUnit,subst_coeffAdd,subst_coeffMul]

variable [ModularCoefficients] (c : TableContext Γ)

theorem table_scalar_inverse (m j : PTm n)
    (inv : Γ ⊢[PRAAx] rem (j * m) c.q ≐ one) :
    tableScalar c m * tableScalar c j = 1 := by
  let u := coeffUnit c.q c.F c.R c.S
  have eq := (coeff_inverse_scale c.q c.F m j u (table_modulus_pos c) inv).eqTrans
    (coeff_unit_one _ _ _ _ c.hq c.hF c.hR)
  exact (constant_table_scale c m (coeffScale c.q c.F j u)).symm.trans (constant_table_congr c eq)

theorem constant_table_power_two (r : PTm n) :
    constantTable c (coeffPower c.q c.F c.R c.S r two) = constantTable c r ^ 2 := by
  rw [show two = succ (succ (zero : PTm n)) from rfl,
    constant_table_congr c (coeff_power_succ _ _ _ _ _ _), constant_table_mul,
    constant_table_congr c (coeff_power_succ _ _ _ _ _ _), constant_table_mul,
    constant_table_congr c (coeff_power_zero _ _ _ _ _), constant_table_one]
  ring

theorem root_power_nilpotent (r p U k : PTm n)
    (root : Γ ⊢[PRAAx] coeffPower c.q c.F c.R c.S r two ≐ coeffScale c.q c.F p U)
    (div : Γ ⊢[PRAAx] dvd c.q (pw p k)) :
    Γ ⊢[PRAAx] coeffPower c.q c.F c.R c.S r (k*two) ≐ coeffZero c.q c.F :=
  (coeff_root_power _ _ _ _ _ _ _ _ _ c.hq c.hF c.hR root).eqTrans
    (ModularCoefficients.coeff_scale_dvd _ _ _ _ (table_modulus_pos c) div)

theorem constant_lift_correction (r z j i : PTm n) :
    let U := quadraticIterate c.q c.F c.R c.S r (coeffScale c.q c.F j z) i
    constantTable c (squareLiftCorrection c.q c.F c.R c.S r z j i) =
      -(4 * constantTable c U) := by
  intro U
  refine (of_table_const_neg c (coeffScale c.q c.F (num 4) U)).trans ?_
  change -constantTable c (coeffScale c.q c.F (num 4) U) = _
  rw [constant_table_scale, table_scalar_num]
  norm_num

theorem constant_square_lift (r z j i : PTm n)
    (inv : Γ ⊢[PRAAx] rem (j * num 32) c.q ≐ one)
    (nil : Γ ⊢[PRAAx] coeffPower c.q c.F c.R c.S r i ≐ coeffZero c.q c.F) :
    let a := squareLift c.q c.F c.R c.S r z j i
    2 * constantTable c a ^ 2 = 8 - constantTable c r * constantTable c z := by
  have h := quadratic_fixed_point c r (coeffScale c.q c.F j z) i nil
  have unit := table_scalar_inverse c _ _ inv
  rw [table_scalar_num] at unit
  norm_num at unit
  dsimp only at h
  rw [constant_table_scale] at h
  dsimp only [squareLift]
  rw [constant_table_add,constant_table_two,constant_table_one,constant_table_mul,
    constant_lift_correction]
  linear_combination -32 * constantTable c r * h - constantTable c r * constantTable c z * unit

#print axioms subst_squareLiftCorrection
#print axioms subst_squareLift
#print axioms table_scalar_inverse
#print axioms constant_table_power_two
#print axioms root_power_nilpotent
#print axioms constant_lift_correction
#print axioms constant_square_lift

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
