import IPRADerivations.Foundations.TableEntries

/-! # Proving equality of generated tables by their entries -/

namespace LeanProofs.IPRA.Analysis.RationalTableExt

open_ipra

/-- Reduce equality of two generated tables of the same dimensions to equality of their
entry codes at an arbitrary in-range row and column. Use `with` to carry derivations
and `using` for substitution lemmas as in `ipra_enter`. -/
syntax "ipra_table_ext" " [" ident ", " ident "]" (" with " "[" ipraCarry,* "]")?
  (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

macro_rules
  | `(tactic| ipra_table_ext [$hi, $hj] $[with [$cs,*]]? $[using [$ls,*]]?) =>
    `(tactic| (
      refine table_ext _ _ _ _ _ _ ?_
      unfold sameCells sameList
      ipra_enter [$hi, $hj] $[with [$cs,*]]? $[using [$ls,*]]?))

end LeanProofs.IPRA.Analysis.RationalTableExt
