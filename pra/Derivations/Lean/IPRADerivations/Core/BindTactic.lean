import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.SequentMeta

/-! # Naming indices and bounds in an iPRA derivation

Use `ipra_bind i hi` for one bounded variable, or `ipra_bind i hi, j hj`
for two in outer-to-inner order. List derivations to carry under the
binders in `with` and terms to shift in `shifting`.

For example, `ipra_bind i hi with [hp] shifting [x, y₁ := y]` names the
index `i`, introduces its bound as `hi`, carries `hp`, and names the shifted
terms `x'` and `y₁`. The optional `using` list is passed to `ipra_enter`.
For a different number of premises and indices, or to name the shift
function and context too, use `ipra_enter` and `ipra_scope` separately. -/

set_option autoImplicit false

namespace LeanProofs.IPRA

open Lean Elab Tactic Meta

syntax "ipra_bind " ident ident (", " ident ident)?
  (" with " "[" ipraCarry,* "]")? (" shifting " "[" ipraShiftItem,+ "]")?
  (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

elab_rules : tactic
  | `(tactic| ipra_bind $i:ident $hi:ident $[, $j:ident $hj:ident]?
        $[with [$cs,*]]? $[shifting [$xs,*]]? $[using [$ls,*]]?) => do
    let (arity₀, _, _) ← SequentMeta.parsePrfGoal (← getMainGoal)
    let bounds := #[hi] ++ hj.toArray
    let mut seen : NameSet := {}
    for id in #[i] ++ j.toArray ++ bounds do
      if seen.contains id.getId then throwErrorAt id "ipra_bind: duplicate name '{id.getId}'"
      seen := seen.insert id.getId
    evalTactic (← `(tactic| ipra_enter [$bounds,*] $[with [$cs,*]]? $[using [$ls,*]]?))
    let (arity₁, _, _) ← SequentMeta.parsePrfGoal (← getMainGoal)
    let expected := mkApp2 (mkConst ``Nat.add) arity₀ (mkNatLit bounds.size)
    unless ← withMainContext (withNewMCtxDepth (isDefEq expected arity₁)) do
      throwError "ipra_bind: expected {bounds.size} new quantified variables, arity changed from {arity₀} to {arity₁}"
    match j with
    | none => evalTactic (← `(tactic| ipra_scope $i:ident _ _ $[shifting [$xs,*]]?))
    | some j => evalTactic (← `(tactic| ipra_scope [$i:ident, $j:ident] _ _ $[shifting [$xs,*]]?))

end LeanProofs.IPRA
