import IPRADerivations.Algebra.DividedPowers.TableCoefficient
import IPRADerivations.Algebra.FiniteSeries.HalfPrefix

/-! # Halving coefficients in a divided-power ring of odd modulus

Scaling a representative by the modular half gives an exact
inverse of two in the ring of tables. This also allows a common
factor of two to be removed from arbitrary table identities. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (halfUnit subst_halfUnit)

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}
variable (c : TableContext Γ)

theorem table_double_half (odd : Γ ⊢[PRAAx] rem c.q two ≐ one) (a : PTm n) :
    2 * constantTable c (coeffScale c.q c.F (halfUnit c.q) a) = constantTable c a := by
  rw [_root_.two_mul, ← constant_table_add, constant_table_congr c
    (coeff_double_half _ _ _ (table_modulus_pos c) odd)]
  exact of_table_const_scale_one c a

theorem table_two_cancel (odd : Γ ⊢[PRAAx] rem c.q two ≐ one)
    {A B : Carrier c} (eq : 2 * A = 2 * B) : A = B := by
  have inv := table_double_half c odd (coeffUnit c.q c.F c.R c.S)
  rw [constant_table_one,_root_.mul_comm] at inv
  let v := constantTable c (coeffScale c.q c.F (halfUnit c.q) (coeffUnit c.q c.F c.R c.S))
  have both := congrArg (v * ·) eq
  rw [← _root_.mul_assoc, ← _root_.mul_assoc, show v * 2 = 1 from inv,
    _root_.one_mul, _root_.one_mul] at both
  exact both

def halfComplement (q F R S a : PTm n) :=
  coeffScale q F (halfUnit q)
    (coeffAdd q F (coeffUnit q F R S) (coeffScale q F (pred q) a))
omit [Coefficients] [ModularCoefficients] in
ipra_subst halfComplement [subst_coeffScale,subst_halfUnit,subst_coeffAdd,subst_coeffUnit]

theorem table_half_complement (odd : Γ ⊢[PRAAx] rem c.q two ≐ one) (a : PTm n) :
    2 * constantTable c (halfComplement c.q c.F c.R c.S a) = 1 - constantTable c a := by
  unfold halfComplement
  rw [table_double_half c odd,constant_table_add,constant_table_one,_root_.sub_eq_add_neg]
  exact congrArg (1 + ·) (of_table_const_neg c _)

#print axioms table_double_half
#print axioms table_two_cancel
#print axioms table_half_complement

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
