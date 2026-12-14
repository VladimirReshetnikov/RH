import IPRADerivations.Algebra.DividedPowers.TablePowerSlope
import IPRADerivations.Algebra.DividedPowers.ThetaPairProducts
import IPRADerivations.Algebra.FiniteSeries.ScalarCharacter
import IPRADerivations.Algebra.FiniteSeries.UnitTail

/-! # Powers of a solution of a logarithmic derivative equation

The exponent is an iPRA term. Its image in the derivative ring is
represented by a constant table at one extra row of precision.
Induction on the exponent uses the product rule, with no division
by the exponent or by the initial value. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)} (c : TableContext Γ)

def thetaExponent (k : PTm n) :=
  jetConst c.q c.F (succ c.N) (coeffScalar c.q c.F c.R c.S k)

theorem slope_theta_exponent (k : PTm n) : slope c (thetaExponent c k) = 0 :=
  slope_const c _ _ (le_refl _)

theorem theta_power_initial (f k : PTm n)
    (hf : Γ ⊢[PRAAx] entry f zero ≐ coeffUnit c.q c.F c.R c.S) :
    Γ ⊢[PRAAx] entry (tablePower c.q c.F c.R c.S (succ c.N) f k) zero ≐
      coeffUnit c.q c.F c.R c.S := by
  ipra_induct_upto k using [subst_entry,subst_tablePower,subst_coeffUnit]
  · refine (entry_congr (table_power_zero _ _ _ _ _ _) (.eqRefl _)).eqTrans ?_
    exact jet_unit_at_zero _ _ _ _ _ (Common.one_le_succ _)
  · ipra_step [ih,_hi] with [hf] using [subst_entry,subst_tablePower,subst_coeffUnit,Syn.shift]
    refine (entry_congr (table_power_succ _ _ _ _ _ _ _) (.eqRefl _)).eqTrans ?_
    exact table_mul_initial_unit (shifted c _ _) ih hf

variable [ModularCoefficients]

theorem theta_exponent_succ (k : PTm n) :
    ofTable c (thetaExponent c (succ k)) = ofTable c (thetaExponent c k) + 1 := by
  unfold thetaExponent coeffScalar
  rw [of_table_const_long c _ _ (le_succ_self _), of_table_const_long c _ _ (le_succ_self _),
    of_table_const_scale_succ]
  rfl

theorem theta_exponent_one : ofTable c (thetaExponent c one) = 1 := by
  unfold thetaExponent coeffScalar
  rw [of_table_const_long c _ _ (le_succ_self _), of_table_const_scale_one]
  rfl

theorem theta_exponent_zero : ofTable c (thetaExponent c zero) = 0 := by
  have h := theta_exponent_succ c zero
  rw [show succ (zero : PTm n) = one from rfl, theta_exponent_one] at h
  exact _root_.add_right_cancel (h.symm.trans (_root_.zero_add _).symm)

private def thetaPowerRule (f V k : PTm n) :=
  let P := tablePower c.q c.F c.R c.S (succ c.N) f k
  slope c P = -(ofTable c (thetaExponent c k) * ofTable c V) * ofTable c P

private theorem theta_power_base (f V : PTm n) : thetaPowerRule c f V zero := by
  unfold thetaPowerRule
  dsimp only
  rw [slope_congr c (table_power_zero _ _ _ _ _ _), slope_unit c _ (le_refl _),
    theta_exponent_zero]
  ring

private theorem theta_power_step (f V k : PTm n)
    (h : slope c f = -(ofTable c V) * ofTable c f) (ih : thetaPowerRule c f V k) :
    thetaPowerRule c f V (succ k) := by
  unfold thetaPowerRule at ih ⊢
  dsimp only at ih ⊢
  rw [slope_congr c (table_power_succ _ _ _ _ _ _ _), slope_mul_log c ih h,
    of_table_congr c (table_power_succ _ _ _ _ _ _ _), theta_exponent_succ]
  ring

private theorem shift_theta_equation (φ ψ : Fm PTm (n+1)) (f V : PTm n)
    (h : slope c f = -(ofTable c V) * ofTable c f) :
    let b := shifted c φ ψ
    slope b (Syn.shift f) = -(ofTable b (Syn.shift V)) * ofTable b (Syn.shift f) := by
  have e := congrArg (shiftHom c φ ψ) h
  rw [shift_slope, map_mul, map_neg, shift_table, shift_table] at e
  exact e

theorem slope_theta_power (f V k : PTm n)
    (h : slope c f = -(ofTable c V) * ofTable c f) :
    let P := tablePower c.q c.F c.R c.S (succ c.N) f k
    slope c P = -(ofTable c (thetaExponent c k) * ofTable c V) * ofTable c P := by
  dsimp only
  unfold slope
  rw [← of_table_mul, ← of_table_neg, ← of_table_mul, of_table_eq]
  unfold reduceTable thetaExponent
  ipra_induct_upto k using [subst_jetAct,subst_coeffUnit,subst_tablePower,subst_coeffScalar,
    subst_tableDiff,subst_tableMul,subst_jetScale,subst_jetConst]
  · exact (of_table_eq c).1 (theta_power_base c f V)
  · ipra_step [ih,_hi] using [subst_jetAct,subst_coeffUnit,subst_tablePower,subst_coeffScalar,
      subst_tableDiff,subst_tableMul,subst_jetScale,subst_jetConst,Syn.shift]
    exact (of_table_eq (shifted c _ _)).1 (theta_power_step _ (Syn.shift f) (Syn.shift V) (var 0)
      (shift_theta_equation c _ _ f V h) ((of_table_eq _).2 ih))

#print axioms slope_theta_exponent
#print axioms theta_power_initial
#print axioms theta_exponent_succ
#print axioms theta_exponent_one
#print axioms theta_exponent_zero
#print axioms slope_theta_power

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
