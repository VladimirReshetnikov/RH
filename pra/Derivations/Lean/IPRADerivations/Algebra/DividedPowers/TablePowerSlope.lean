import IPRADerivations.Algebra.DividedPowers.TableActionSlope
import IPRADerivations.Algebra.DividedPowers.TableEvaluation
import IPRADerivations.Algebra.DividedPowers.TableShift

/-! # The power rule for a monomial with an internal exponent

Induct in iPRA on equality of reduced table codes. The coefficient
stays in the statement so that the result applies directly to each
summand in a polynomial evaluation. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Coefficients

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)} (c : TableContext Γ)

private def powerRule (i Z a : PTm n) :=
  let power := tablePower c.q c.F c.R c.S (succ c.N) Z
  let act := jetAct c.q c.F c.R c.S (succ c.N)
  slope c (act a (power (succ i))) =
    ofTable c (act (coeffScale c.q c.F (succ i) a) (power i)) * slope c Z

private theorem power_base (Z a : PTm n) : powerRule c zero Z a := by
  unfold powerRule
  dsimp only
  rw [slope_act c _ _ _ (le_refl _), of_table_act_long c _ _ _ (le_succ_self _),
    slope_congr c (table_power_succ _ _ _ _ _ _ _), slope_mul c _ _ _ (le_refl _),
    slope_congr c (table_power_zero _ _ _ _ _ _), slope_unit c _ (le_refl _),
    show succ (zero : PTm n) = one from rfl, of_table_const_scale_one]
  ring

private theorem power_step (i Z a : PTm n) (ih : powerRule c i Z a) :
    powerRule c (succ i) Z a := by
  unfold powerRule at *
  dsimp only at ih ⊢
  rw [slope_act c _ _ _ (le_refl _), of_table_act_long c _ _ _ (le_succ_self _)] at ih ⊢
  rw [slope_congr c (table_power_succ _ _ _ _ _ _ _), slope_mul c _ _ _ (le_refl _),
    _root_.mul_add, ← _root_.mul_assoc, ih, of_table_const_scale_succ c (succ i) a,
    of_table_congr c (table_power_succ _ _ _ _ _ _ _), of_table_mul_long c _ _ _ (le_succ_self _)]
  ring

theorem slope_table_monomial (i Z a : PTm n) :
    let power := tablePower c.q c.F c.R c.S (succ c.N) Z
    let act := jetAct c.q c.F c.R c.S (succ c.N)
    slope c (act a (power (succ i))) =
      ofTable c (act (coeffScale c.q c.F (succ i) a) (power i)) * slope c Z := by
  dsimp only
  unfold slope
  rw [← of_table_mul, of_table_eq]
  unfold reduceTable
  ipra_induct_upto i using [subst_jetAct,subst_coeffUnit,subst_tablePower,subst_coeffScale,
    subst_tableDiff,subst_tableMul]
  · exact (of_table_eq c).1 (power_base c Z a)
  · ipra_step [ih,_hi] using [subst_jetAct,subst_coeffUnit,subst_tablePower,subst_coeffScale,
      subst_tableDiff,subst_tableMul,Syn.shift]
    exact (of_table_eq (shifted c _ _)).1 (power_step _ (var 0) (Syn.shift Z) (Syn.shift a)
      ((of_table_eq _).2 ih))

#print axioms slope_table_monomial

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
