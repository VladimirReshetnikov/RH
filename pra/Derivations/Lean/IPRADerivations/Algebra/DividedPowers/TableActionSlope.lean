import IPRADerivations.Algebra.DividedPowers.TableDifferential
import IPRADerivations.Algebra.DividedPowers.TableScalars
import IPRADerivations.Algebra.FiniteSeries.FrobeniusGram

/-! # Scalars in the derivative of a divided-power polynomial

The coefficient action is multiplication by a constant table.
Its derivative only sees the argument. Scalar multiples of the
coefficient can be read by repeated addition in the table ring. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)} (c : TableContext Γ)

theorem slope_congr {X Y : PTm n} (h : Γ ⊢[PRAAx] X ≐ Y) :
    slope c X = slope c Y := by
  apply of_table_congr
  ipra_rw [h] using [subst_tableDiff]

theorem of_table_act_long (M a X : PTm n) (h : Γ ⊢[PRAAx] le c.N M) :
    ofTable c (jetAct c.q c.F c.R c.S M a X) = ofTable c (jetConst c.q c.F c.N a) * ofTable c X :=
  (of_table_sequence_long c _ M _ h).trans (of_table_act c a X)

variable [ModularCoefficients]

theorem slope_act (M a X : PTm n) (h : Γ ⊢[PRAAx] le (succ c.N) M) :
    slope c (jetAct c.q c.F c.R c.S M a X) = ofTable c (jetConst c.q c.F c.N a) * slope c X := by
  rw [slope_congr c (table_const_mul _ _ _ _ _ _ _ (table_modulus_pos c)).eqSymm,
    slope_mul c _ _ _ h, slope_const c _ _ h, of_table_const_long c _ _ (le_trans (le_succ_self _) h)]
  ring

private theorem const_scale (m a : PTm n) :
    ofTable c (jetConst c.q c.F c.N (coeffScale c.q c.F m a)) =
      ofTable c (jetScale c.q c.F c.N m
        (jetAct c.q c.F c.R c.S c.N a (jetUnit c.q c.F c.R c.S c.N))) := by
  rw [of_table_congr c (jet_act_scaled_coeff _ _ _ _ _ _ _ _ (table_modulus_pos c)).eqSymm,
    of_table_act, of_table_one, _root_.mul_one]

theorem of_table_const_scale_one (a : PTm n) :
    ofTable c (jetConst c.q c.F c.N (coeffScale c.q c.F one a)) =
      ofTable c (jetConst c.q c.F c.N a) := by
  rw [const_scale, of_table_scale_one, of_table_act, of_table_one, _root_.mul_one]

theorem of_table_const_scale_succ (m a : PTm n) :
    ofTable c (jetConst c.q c.F c.N (coeffScale c.q c.F (succ m) a)) =
      ofTable c (jetConst c.q c.F c.N (coeffScale c.q c.F m a)) +
        ofTable c (jetConst c.q c.F c.N a) := by
  rw [const_scale, of_table_scale_succ, const_scale, of_table_act, of_table_one, _root_.mul_one]

#print axioms slope_congr
#print axioms of_table_act_long
#print axioms slope_act
#print axioms of_table_const_scale_one
#print axioms of_table_const_scale_succ

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
