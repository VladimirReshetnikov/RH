import IPRADerivations.Algebra.DividedPowers.TableCoefficient

/-! # Coefficient representatives fixed by the unit

An arbitrary code may change under multiplication by one. Powers
are fixed, and so are sums, scalar multiples and products whose
left factor is fixed. Constant tables therefore detect exact
equalities between these representatives at any positive length. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}
variable (c : TableContext Γ)

abbrev FixedCoefficient (A : PTm n) : Prop :=
  Γ ⊢[PRAAx] coeffMul c.q c.F c.R c.S (coeffUnit c.q c.F c.R c.S) A ≐ A

namespace FixedCoefficient

theorem unit : FixedCoefficient c (coeffUnit c.q c.F c.R c.S) :=
  unit_square _ _ _ _ c.hq c.hF c.hR

theorem power (A m : PTm n) : FixedCoefficient c (coeffPower c.q c.F c.R c.S A m) :=
  coeff_power_unit _ _ _ _ _ _ c.hq c.hF c.hR

variable {c} {A B : PTm n}

theorem scale (h : FixedCoefficient c A) (m : PTm n) :
    FixedCoefficient c (coeffScale c.q c.F m A) :=
  (coeff_scalar_right _ _ _ _ _ _ _ (table_modulus_pos c) c.hF).eqTrans
    (scalar_right_congr _ _ _ h)

theorem add (h : FixedCoefficient c A) (g : FixedCoefficient c B) :
    FixedCoefficient c (coeffAdd c.q c.F A B) :=
  (mul_add_vec _ _ _ _ _ _ _ (table_modulus_pos c)).eqTrans (sum_congr _ _ h g)

theorem mul (h : FixedCoefficient c A) (Y : PTm n) :
    FixedCoefficient c (coeffMul c.q c.F c.R c.S A Y) :=
  (coeff_mul_assoc _ _ _ _ _ _ _ c.hq c.hF c.hR).eqSymm.eqTrans
    (mul_pair_congr _ _ _ _ h (.eqRefl _))

theorem normalized (h : FixedCoefficient c A) :
    Γ ⊢[PRAAx] coeffScale c.q c.F one A ≐ A :=
  (scalar_right_congr _ _ _ h.eqSymm).eqTrans
    ((one_product _ _ _ _ _ _ (table_modulus_pos c)).eqTrans h)

theorem eq_of_constant (h : FixedCoefficient c A) (g : FixedCoefficient c B)
    (hn : Γ ⊢[PRAAx] le one c.N) (eq : constantTable c A = constantTable c B) :
    Γ ⊢[PRAAx] A ≐ B :=
  of_table_const_exact c hn h g eq

#print axioms unit
#print axioms power
#print axioms scale
#print axioms add
#print axioms mul
#print axioms normalized
#print axioms eq_of_constant

end FixedCoefficient
end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
