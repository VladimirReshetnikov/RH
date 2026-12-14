import IPRADerivations.Algebra.DividedPowers.TableDifferential
import IPRADerivations.Algebra.SeriesExpr

/-! # Evaluate and differentiate one polynomial in derivative tables

The primitive recursive program and the two ring calculations
are obtained from exactly the same fixed expression. The product
rule requires one extra row at the program's working precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1420000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def tableEval (q F R S M : PTm n) : SeriesExpr (PTm n) → PTm n
  | .atom X => X
  | .unit => jetUnit q F R S M
  | .sum e f => jetAdd q F M (tableEval q F R S M e) (tableEval q F R S M f)
  | .neg e => jetScale q F M (pred q) (tableEval q F R S M e)
  | .prod e f => tableMul q F R S M (tableEval q F R S M e) (tableEval q F R S M f)

theorem subst_tableEval {m : ℕ} (σ : Fin n → PTm m) (q F R S M : PTm n) (e : SeriesExpr (PTm n)) :
    Syn.subst σ (tableEval q F R S M e) = tableEval (Syn.subst σ q) (Syn.subst σ F)
      (Syn.subst σ R) (Syn.subst σ S) (Syn.subst σ M) (e.map (Syn.subst σ)) := by
  induction e <;> simp only [tableEval, SeriesExpr.map, subst_jetUnit, subst_jetAdd,
    subst_jetScale, subst_tableMul, PTm.subst_pred, *]

variable [ModularCoefficients] (c : TableContext Γ)

theorem of_table_eval (M : PTm n) (e : SeriesExpr (PTm n)) (h : Γ ⊢[PRAAx] le c.N M) :
    ofTable c (tableEval c.q c.F c.R c.S M e) = e.value (ofTable c) := by
  induction e with
  | atom => rfl
  | unit => exact of_table_unit_long c M h
  | sum _ _ ih ik => rw [tableEval, of_table_add_long c _ _ _ h, ih, ik, SeriesExpr.value]
  | neg _ ih => rw [tableEval, of_table_neg_long c _ _ h, ih, SeriesExpr.value]
  | prod _ _ ih ik => rw [tableEval, of_table_mul_long c _ _ _ h, ih, ik, SeriesExpr.value]

theorem slope_eval (M : PTm n) (e : SeriesExpr (PTm n)) (h : Γ ⊢[PRAAx] le (succ c.N) M) :
    slope c (tableEval c.q c.F c.R c.S M e) = e.tangent (ofTable c) (slope c) := by
  induction e with
  | atom => rfl
  | unit => exact slope_unit c M h
  | sum _ _ ih ik => rw [tableEval, slope_add c _ _ _ h, ih, ik, SeriesExpr.tangent]
  | neg _ ih => rw [tableEval, slope_neg c _ _ h, ih, SeriesExpr.tangent]
  | prod _ _ ih ik =>
    rw [tableEval, slope_mul c _ _ _ h, ih, ik, of_table_eval c _ _ (le_of_lt h),
      of_table_eval c _ _ (le_of_lt h), SeriesExpr.tangent]

#print axioms subst_tableEval
#print axioms of_table_eval
#print axioms slope_eval

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
