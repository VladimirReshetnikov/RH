import IPRADerivations.Algebra.DividedPowers.TableRing

/-! # Constant actions and natural multiples in the table ring

Scaling by one fixes the reduced table of an arbitrary input.
Each successor in the scalar therefore adds one copy of its class. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)} (c : TableContext Γ)

theorem of_table_act (a X : PTm n) :
    ofTable c (jetAct c.q c.F c.R c.S c.N a X) = ofTable c (jetConst c.q c.F c.N a) * ofTable c X :=
  of_table_congr c (table_const_mul _ _ _ _ _ _ _ (table_modulus_pos c)).eqSymm

theorem of_table_scale_one (X : PTm n) :
    ofTable c (jetScale c.q c.F c.N one X) = ofTable c X :=
  (of_table_eq c).2 ((reduce_table_scale c one X).eqTrans (jet_one_act _ _ _ _ _ _ _ (table_modulus_pos c)))

theorem of_table_scale_succ (m X : PTm n) :
    ofTable c (jetScale c.q c.F c.N (succ m) X) =
      ofTable c (jetScale c.q c.F c.N m X) + ofTable c X := by
  refine (of_table_congr c ((jet_scale_congr _ _ _ (succ_eq_add_one m) (.eqRefl X)).eqTrans
    (jet_scale_add _ _ _ _ _ _ (table_modulus_pos c)))).trans ?_
  rw [of_table_add, of_table_scale_one]

variable [ModularCoefficients]

theorem of_table_scale_two (X : PTm n) :
    ofTable c (jetScale c.q c.F c.N two X) = 2 * ofTable c X := by
  rw [show two = succ (one : PTm n) from rfl, of_table_scale_succ, of_table_scale_one, _root_.two_mul]

theorem of_table_scale_three (X : PTm n) :
    ofTable c (jetScale c.q c.F c.N (succ two) X) = 3 * ofTable c X := by
  rw [of_table_scale_succ, of_table_scale_two]
  ring

#print axioms of_table_act
#print axioms of_table_scale_one
#print axioms of_table_scale_succ
#print axioms of_table_scale_two
#print axioms of_table_scale_three

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
