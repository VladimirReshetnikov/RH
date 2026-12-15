import IPRADerivations.Algebra.DividedPowers.NumeralNorm
import IPRADerivations.Algebra.DividedPowers.TableHalving
import IPRADerivations.Algebra.FiniteSeries.ScalarUnits

/-! # Reading scalar power identities from constant tables

A positive table length allows the normalized representatives to be
compared at row zero. The power already has a normalized code, even
when its argument is an arbitrary representative. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (halfUnit)
open LeanProofs.IPRA.PTm (num)
open Coefficients

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}
variable (c : TableContext Γ)

theorem constant_power_exact (A B : PTm n) (m : ℕ)
    (hn : Γ ⊢[PRAAx] le one c.N)
    (fixed : Γ ⊢[PRAAx] coeffMul c.q c.F c.R c.S (coeffUnit c.q c.F c.R c.S) B ≐ B)
    (eq : constantTable c A ^ m = constantTable c B) :
    Γ ⊢[PRAAx] coeffPower c.q c.F c.R c.S A (num m) ≐ B :=
  of_table_const_exact c hn (coeff_power_unit _ _ _ _ _ _ c.hq c.hF c.hR) fixed
    ((constant_table_power_num c A m).trans eq)

theorem constant_power_natural (A : PTm n) (m p : ℕ)
    (hn : Γ ⊢[PRAAx] le one c.N)
    (eq : constantTable c A ^ m = (p : Carrier c)) :
    Γ ⊢[PRAAx] coeffPower c.q c.F c.R c.S A (num m) ≐
      coeffScale c.q c.F (num p) (coeffUnit c.q c.F c.R c.S) := by
  refine constant_power_exact c A _ m hn (scalar_unit_fixed _ _ _ _ _ c.hq c.hF c.hR) ?_
  rw [constant_table_scale_num,constant_table_one,mul_one]
  exact eq

theorem table_scalar_neg_one : tableScalar c (pred c.q) = -1 :=
  (of_table_const_neg c (coeffUnit c.q c.F c.R c.S)).trans (congrArg Neg.neg (constant_table_one c))

theorem constant_power_neg_one (A : PTm n) (m : ℕ)
    (hn : Γ ⊢[PRAAx] le one c.N)
    (eq : constantTable c A ^ m = -1) :
    Γ ⊢[PRAAx] coeffPower c.q c.F c.R c.S A (num m) ≐
      coeffScale c.q c.F (pred c.q) (coeffUnit c.q c.F c.R c.S) := by
  refine constant_power_exact c A _ m hn (scalar_unit_fixed _ _ _ _ _ c.hq c.hF c.hR) ?_
  exact eq.trans (table_scalar_neg_one c).symm

theorem constant_power_scalar (A j : PTm n) (m p : ℕ)
    (hn : Γ ⊢[PRAAx] le one c.N)
    (eq : constantTable c A ^ m = (p : Carrier c) * tableScalar c j) :
    Γ ⊢[PRAAx] coeffPower c.q c.F c.R c.S A (num m) ≐
      coeffScale c.q c.F (num p) (coeffScale c.q c.F j (coeffUnit c.q c.F c.R c.S)) := by
  refine constant_power_exact c A _ m hn ?_ ?_
  · exact (coeff_scalar_right _ _ _ _ _ _ _ (table_modulus_pos c) c.hF).eqTrans
      (scalar_right_congr _ _ _ (scalar_unit_fixed _ _ _ _ _ c.hq c.hF c.hR))
  rw [constant_table_scale_num]
  exact eq

theorem constant_power_negative (A : PTm n) (m p : ℕ)
    (hn : Γ ⊢[PRAAx] le one c.N)
    (eq : constantTable c A ^ m = -(p : Carrier c)) :
    Γ ⊢[PRAAx] coeffPower c.q c.F c.R c.S A (num m) ≐
      coeffScale c.q c.F (num p) (coeffScale c.q c.F (pred c.q) (coeffUnit c.q c.F c.R c.S)) := by
  refine constant_power_scalar c A _ m p hn ?_
  rw [eq,table_scalar_neg_one]
  ring

theorem constant_power_negative_half (A : PTm n) (m p : ℕ)
    (hn : Γ ⊢[PRAAx] le one c.N)
    (odd : Γ ⊢[PRAAx] rem c.q two ≐ one)
    (eq : 2 * constantTable c A ^ m = -(p : Carrier c)) :
    Γ ⊢[PRAAx] coeffPower c.q c.F c.R c.S A (num m) ≐
      coeffScale c.q c.F (num p) (coeffScale c.q c.F (pred c.q * halfUnit c.q)
        (coeffUnit c.q c.F c.R c.S)) := by
  refine constant_power_scalar c A _ m p hn ?_
  let U := coeffUnit c.q c.F c.R c.S
  have neg : tableScalar c (pred c.q * halfUnit c.q) = -tableScalar c (halfUnit c.q) :=
    (constant_table_congr c (scale_mul _ _ _ _ U (table_modulus_pos c)).eqSymm).trans
      (of_table_const_neg c _)
  have half : 2 * tableScalar c (halfUnit c.q) = 1 :=
    (table_double_half c odd U).trans (constant_table_one c)
  apply table_two_cancel c odd
  rw [eq,neg]
  linear_combination (p : Carrier c) * half

#print axioms constant_power_exact
#print axioms constant_power_natural
#print axioms table_scalar_neg_one
#print axioms constant_power_neg_one
#print axioms constant_power_scalar
#print axioms constant_power_negative
#print axioms constant_power_negative_half

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
