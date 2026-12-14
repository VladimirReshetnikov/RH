import IPRADerivations.Algebra.DividedPowers.CurveEquations
import IPRADerivations.Algebra.DividedPowers.EulerTableStep
import IPRADerivations.Algebra.DividedPowers.TableScalars

/-! # Velocity of the translated curve history

The history through degree N supplies derivatives through degree
N − 1. Read the two recurrence rows in the ring with N entries. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_eq_of_entries)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem curve_diff_x (q F R S a b N H : PTm n)
    (eqs : Γ ⊢[PRAAx] curveEquations q F R S a b N H) :
    let X := sequence readX (succ N) H
    let Y := sequence readY (succ N) H
    Γ ⊢[PRAAx] tableDiff N X ≐ jetAdd q F N (jetScale q F N two Y) (jetAct q F R S N a X) := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [eqs] using
    [subst_curveEquations,subst_tableDiff,subst_sequence,subst_jetAdd,subst_jetScale,subst_jetAct]
  have next := Common.succ_le_succ hi
  have live := le_of_lt next
  refine (table_diff_at _ _ _ hi).eqTrans ((sequence_decode readX next).eqTrans ?_)
  refine (readX_row (curve_equations_at eqs hi)).eqTrans (Prf.eqTrans ?_ (jet_add_at _ _ _ _ _ _ hi).eqSymm)
  refine sum_congr _ _ ?_ ?_
  · exact ((jet_scale_at _ _ _ _ _ _ hi).eqTrans (scalar_right_congr _ _ _ (sequence_decode readY live))).eqSymm
  · exact ((jet_act_at _ _ _ _ _ _ _ _ hi).eqTrans
      (mul_pair_congr _ _ _ _ (.eqRefl _) (sequence_decode readX live))).eqSymm

theorem curve_diff_y (q F R S a b N H : PTm n)
    (eqs : Γ ⊢[PRAAx] curveEquations q F R S a b N H) :
    let X := sequence readX (succ N) H
    let Y := sequence readY (succ N) H
    Γ ⊢[PRAAx] tableDiff N Y ≐
      jetAdd q F N (jetAdd q F N (jetUnit q F R S N)
        (jetScale q F N (succ two) (tableMul q F R S N X X)))
        (jetScale q F N (pred q) (jetAct q F R S N a Y)) := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [eqs] using [subst_curveEquations,subst_tableDiff,subst_sequence,subst_jetAdd,
    subst_jetUnit,subst_jetScale,subst_tableMul,subst_jetAct]
  have next := Common.succ_le_succ hi
  have live := le_of_lt next
  refine (table_diff_at _ _ _ hi).eqTrans ((sequence_decode readY next).eqTrans ?_)
  refine (readY_row (curve_equations_at eqs hi)).eqTrans (Prf.eqTrans ?_ (jet_add_at _ _ _ _ _ _ hi).eqSymm)
  refine (sum_congr _ _ ?_ ?_).eqSymm
  · refine (jet_add_at _ _ _ _ _ _ hi).eqTrans (sum_congr _ _ (sequence_decode constantBody hi) ?_)
    refine (jet_scale_at _ _ _ _ _ _ hi).eqTrans (scalar_right_congr _ _ _ ?_)
    refine (table_mul_at _ _ _ _ _ _ _ _ hi).eqTrans ?_
    exact binomial_convolution_congr _ _ _ _ _ _ _ _ _ _ _ _ _
      (table_read readX _ _ _ live) (table_read readX _ _ _ live)
  · refine (jet_scale_at _ _ _ _ _ _ hi).eqTrans (scalar_right_congr _ _ _ ?_)
    exact (jet_act_at _ _ _ _ _ _ _ _ hi).eqTrans
      (mul_pair_congr _ _ _ _ (.eqRefl _) (sequence_decode readY live))

variable (c : TableContext Γ)

theorem curve_constant_slope (a : PTm n) :
    slope c (jetConst c.q c.F (succ c.N) a) = 0 :=
  slope_const c _ _ (le_refl _)

variable [ModularCoefficients]

theorem curve_motion (a b : PTm n) :
    let H := curveHistory c.q c.F c.R c.S a b c.N
    let x := sequence readX (succ c.N) H
    let y := sequence readY (succ c.N) H
    motion c (jetConst c.q c.F (succ c.N) a) x y 1 := by
  have eqs := curve_history_equations (Γ := Γ) c.q c.F c.R c.S a b c.N
  have ha := of_table_const_long c (succ c.N) a (le_of_lt (le_refl _))
  constructor
  · refine (of_table_congr c (curve_diff_x _ _ _ _ _ _ _ _ eqs)).trans ?_
    rw [of_table_add, of_table_scale_two, of_table_act, ha, _root_.one_mul]
  · refine (of_table_congr c (curve_diff_y _ _ _ _ _ _ _ _ eqs)).trans ?_
    rw [of_table_add, of_table_add, of_table_one, of_table_scale_three, of_table_mul,
      of_table_neg, of_table_act, ha, _root_.one_mul, pow_two, sub_eq_add_neg]

#print axioms curve_diff_x
#print axioms curve_diff_y
#print axioms curve_constant_slope
#print axioms curve_motion

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
