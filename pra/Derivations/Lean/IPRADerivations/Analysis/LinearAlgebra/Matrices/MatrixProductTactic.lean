import IPRADerivations.Core.SequentMeta
import Lean.Elab.Tactic

/-! # Rewriting adjacent matrix factors inside a product

Extend each equation by an arbitrary right factor. Right association now
exposes every consecutive block as the start of a subterm. The two matrix
representations supply their own laws for passing to and from the quotient.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.MatrixProductTactic

open Lean Elab Tactic

/-- Normalize both the new equations and the goal in the same quotient,
then substitute the supplied equations. Optional cleanup laws simplify
the result of a substitution, for example a product containing zero.
For a goal about entire product codes, first use the representation's
extensionality theorem to reduce it to the same entrywise relation. -/
def prove (post : Term) (reduce : TSyntax `tactic) (laws facts : Array Term)
    (afterRules : Array Term := #[]) (discharge : Option (TSyntax `tactic) := none)
    (productCode : Option Term := none) :
    TacticM Unit := focus do
  -- A context-free rule such as transpose_transpose cannot infer its
  -- sequent from its matrix arguments. Give post the goal's context
  -- before elaborating the supplied rule, including inside binders.
  let (_, Γ, goal) ← SequentMeta.parsePrfGoal (← getMainGoal)
  if let some ext := productCode then
    if (SequentMeta.matchFmEq? goal.consumeMData).isSome then
      -- Match only the outer products. Expanding their table programs is expensive.
      evalTactic (← `(tactic| with_reducible apply $ext:term))
  let ctx ← withMainContext do Term.exprToSyntax Γ
  let mut ids : Array Ident := #[]
  for h in facts do
    let i := mkIdent (← mkFreshUserName `matrix_rule)
    evalTactic (← `(tactic| have $i := $post (Γ := $ctx) $h))
    ids := ids.push i
  evalTactic reduce
  evalTactic (← `(tactic| intro))
  let norm ← laws.mapM fun law => `(Lean.Parser.Tactic.simpLemma| $law:term)
  let rules ← ids.mapM fun id => `(Lean.Parser.Tactic.simpLemma| $id:ident)
  let finalLaws ← afterRules.mapM fun law => `(Lean.Parser.Tactic.simpLemma| $law:term)
  let allRules := rules ++ finalLaws
  let finish : TacticM Unit := do
    unless (← getGoals).isEmpty do
      evalTactic (← `(tactic| simp -failIfUnchanged only [$allRules,*]))
  -- A local abbreviation for a dimension can prevent the repeated dimensions
  -- in a product rule from matching. Keep the short forms on the fast path.
  let saved ← saveState
  evalTactic (← `(tactic| simp -failIfUnchanged only [$norm,*] at $ids* ⊢))
  finish
  unless (← getUnsolvedGoals).isEmpty do
    saved.restore
    evalTactic (← `(tactic| simp +zetaDelta -failIfUnchanged only [$norm,*] at $ids* ⊢))
    finish
    if let some solve := discharge then
      unless (← getGoals).isEmpty do
        evalTactic (← `(tactic| $solve:tactic))
    done

end LeanProofs.IPRA.Analysis.MatrixProductTactic
