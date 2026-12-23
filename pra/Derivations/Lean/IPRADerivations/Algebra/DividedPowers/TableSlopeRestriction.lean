import IPRADerivations.Algebra.DividedPowers.TableExpression
import IPRADerivations.Algebra.DividedPowers.TableActionSlope
import IPRADerivations.Algebra.DividedPowers.TableRestriction

/-! # Differentiating a polynomial identity in the table quotient

At one extra row, equal reduced representatives have the same slope.
A polynomial identity there supplies both the identity and its tangent
at the original precision. -/

set_option autoImplicit false
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Coefficients

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)} (c : TableContext Γ)

theorem slope_of_table_eq {X Y : PTm n}
    (h : ofTable (atLength c (succ c.N)) X = ofTable (atLength c (succ c.N)) Y) :
    slope c X = slope c Y := by
  have red (U : PTm n) : slope c (reduceTable (atLength c (succ c.N)) U) = slope c U := by
    exact (slope_act c (succ c.N) (coeffUnit c.q c.F c.R c.S) U (le_refl _)).trans
      (_root_.one_mul _)
  exact (red X).symm.trans ((slope_congr c ((of_table_eq _).1 h)).trans (red Y))

theorem value_and_tangent_of_eq (f g : SeriesExpr (PTm n))
    (h : f.value (ofTable (atLength c (succ c.N))) =
      g.value (ofTable (atLength c (succ c.N)))) :
    f.value (ofTable c) = g.value (ofTable c) ∧
      f.tangent (ofTable c) (slope c) = g.tangent (ofTable c) (slope c) := by
  let b := atLength c (succ c.N)
  let E := tableEval c.q c.F c.R c.S (succ c.N)
  have eq : ofTable b (E f) = ofTable b (E g) :=
    (of_table_eval b b.N f (le_refl _)).trans (h.trans (of_table_eval b b.N g (le_refl _)).symm)
  have short : ofTable c (E f) = ofTable c (E g) := congrArg (restrict b c.N (le_succ_self _)) eq
  exact ⟨(of_table_eval c _ f (le_succ_self _)).symm.trans
      (short.trans (of_table_eval c _ g (le_succ_self _))),
    (slope_eval c _ f (le_refl _)).symm.trans
      ((slope_of_table_eq c eq).trans (slope_eval c _ g (le_refl _)))⟩

#print axioms slope_of_table_eq
#print axioms value_and_tangent_of_eq

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
