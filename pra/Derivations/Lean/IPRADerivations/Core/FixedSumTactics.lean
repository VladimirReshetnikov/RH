import IPRADerivations.Core.SumTactics

/-! # Linear induction with fixed sum parameters

Only the count of each exposed sum varies in the induction. In particular,
a table indexed by the final length keeps its original dimensions. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.SumTactics

open Lean Elab Tactic Meta
open LeanProofs.ConciseIPRA

-- Stop at the outer application so that sums nested in its parameters stay fixed.
private def varyBounds (φ N m : Expr) : Expr :=
  φ.replace fun e =>
    if e.isAppOfArity ``ap2 4 || e.isAppOfArity ``ap3 5 then
      let a := e.getAppArgs
      if (a[1]!.isAppOf ``sumF || a[1]!.isAppOf ``sum2F) && a[2]!.consumeMData == N.consumeMData then
        some (mkAppN e.getAppFn (a.set! 2 m))
      else some e
    else none

/-- `ipra_sum_lin_fixed on N [hi]` acts like `ipra_sum_lin on N [hi]`, varying
only bounds written exactly as `N`. Unfold the outer sums before calling it. -/
syntax "ipra_sum_lin_fixed" &" on " term:max " [" ident "]" (" with " "[" ipraCarry,* "]")?
  (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

elab_rules : tactic
  | `(tactic| ipra_sum_lin_fixed on $t [$hi] $[with [$cs,*]]? $[using [$ls,*]]?) => do
    let g ← getMainGoal
    let (n, Γ, φ) ← SequentMeta.parsePrfGoal g
    let m := mkIdent (← mkFreshUserName `_ipra_sum_count)
    let gNext ← g.withContext do
      let ty := mkApp (mkConst ``LeanProofs.ConciseIPRA.PTm) n
      let N ← instantiateMVars (← elabTermEnsuringType t ty)
      -- Generalize to ∀ m, m = N → goal(m). This equality is in Lean, outside the sequent.
      let auxTy ← withLocalDeclD m.getId ty fun k => do
        let ψ := varyBounds φ N k
        if ψ == φ then
          throwErrorAt t "no exposed sum with bound `{N}` found"
        let body ← SequentMeta.mkPrfTy n Γ ψ
        mkForallFVars #[k] (← mkArrow (← mkEq k N) body)
      let aux ← mkFreshExprSyntheticOpaqueMVar auxTy (← g.getTag)
      g.assign (mkApp2 aux N (← mkEqRefl N))
      return (← aux.mvarId!.introNP 2).2
    replaceMainGoal [gNext]
    evalTactic (← `(tactic| ipra_sum_lin on $m [$hi] $[with [$cs,*]]? $[using [$ls,*]]?))
    evalTactic (← `(tactic| subst $m:ident))

end LeanProofs.IPRA.SumTactics
