import IPRADerivations.Core.EvalTactics

/-! # Evaluating the defining equations of binary primitive recursion -/

set_option autoImplicit false

namespace LeanProofs.IPRA

/-- `ipra_rec2 [data, subst_update]` proves a zero or successor equation
for a term defined using `rec2`. The left side determines the base, step,
counter and parameter, even when the program is hidden behind definitions.
After applying one recursion equation, evaluate the substituted body with
`ipra_eval!`. Its optional lemma list and `with [h]` pair equations are
available here too. Any remaining equality can be proved separately. -/
syntax "ipra_rec2" (" [" Lean.Parser.Tactic.simpLemma,* "]")? (" with " "[" term,* "]")? : tactic

macro_rules
  | `(tactic| ipra_rec2 $[[$ls,*]]? $[with [$hs,*]]?) =>
    `(tactic| (
      (first
        | refine (rec2_zero _ _ _).eqTrans ?_
        | refine (rec2_succ _ _ _ _).eqTrans ?_)
      ipra_eval! $[[$ls,*]]? $[with [$hs,*]]?))

end LeanProofs.IPRA
