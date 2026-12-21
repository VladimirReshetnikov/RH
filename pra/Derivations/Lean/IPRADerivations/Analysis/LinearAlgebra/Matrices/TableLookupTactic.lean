import IPRADerivations.Foundations.Table
import IPRADerivations.Core.EvalTactics

/-! # Reading a bounded entry of a coded table -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis

open LeanProofs.IPRA.Foundations.Table (table_lookup)

/-- `ipra_table hi hj [body]` reads an entry of a table on the left side of
an iPRA equality. The bounds `hi` and `hj` prove that the row and column are
in range. The goal determines the generator, dimensions and parameter.
Supply definitions and substitution lemmas for `ipra_eval!` in the optional
list. Use `with [h]` when the parameter is known to equal a pair. Any
remaining equality becomes the next goal. -/
syntax "ipra_table " term:max ppSpace term:max (" [" Lean.Parser.Tactic.simpLemma,* "]")?
  (" with " "[" term,* "]")? : tactic

macro_rules
  | `(tactic| ipra_table $hi $hj $[[$ls,*]]? $[with [$es,*]]?) =>
    `(tactic| (
      -- Infer the table and indices before checking the bounds. A swapped
      -- proof then fails on the inequality without unfolding the table.
      refine (table_lookup _ _ _ _ _ _ ?_ ?_).eqTrans ?_
      · exact $hi
      · exact $hj
      ipra_eval! $[[$ls,*]]? $[with [$es,*]]?))

end LeanProofs.IPRA.Analysis
