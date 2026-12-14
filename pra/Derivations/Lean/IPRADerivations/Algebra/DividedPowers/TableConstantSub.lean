import IPRADerivations.Algebra.DividedPowers.TableScalars
import IPRADerivations.Algebra.FiniteSeries.FrobeniusGram
import IPRADerivations.Algebra.FiniteSeries.JetRescaleAction

/-! # Subtraction of constant tables

Multiplying by the unit before negating allows arbitrary coefficient codes,
without assuming that the inputs to subtraction are reduced. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)} (c : TableContext Γ)

theorem of_table_const_add (r s : PTm n) :
    ofTable c (jetConst c.q c.F c.N (coeffAdd c.q c.F r s)) =
      ofTable c (jetConst c.q c.F c.N r) + ofTable c (jetConst c.q c.F c.N s) :=
  (of_table_congr c (jet_const_add c.q c.F c.N r s)).trans (of_table_add c _ _)

variable [ModularCoefficients]

theorem of_table_const_neg (s : PTm n) :
    ofTable c (jetConst c.q c.F c.N (coeffScale c.q c.F (pred c.q) s)) =
      -ofTable c (jetConst c.q c.F c.N s) := by
  have e := of_table_congr c (jet_act_scaled_coeff c.q c.F c.R c.S c.N (pred c.q) s
    (jetUnit c.q c.F c.R c.S c.N) (table_modulus_pos c))
  rw [of_table_act, of_table_one, _root_.mul_one, of_table_neg, of_table_act, of_table_one,
    _root_.mul_one] at e
  exact e

theorem of_table_const_sub (r s : PTm n) :
    ofTable c (jetConst c.q c.F c.N (coeffAdd c.q c.F r (coeffScale c.q c.F (pred c.q) s))) =
      ofTable c (jetConst c.q c.F c.N r) - ofTable c (jetConst c.q c.F c.N s) := by
  rw [of_table_const_add, of_table_const_neg, sub_eq_add_neg]

#print axioms of_table_const_add
#print axioms of_table_const_neg
#print axioms of_table_const_sub

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
