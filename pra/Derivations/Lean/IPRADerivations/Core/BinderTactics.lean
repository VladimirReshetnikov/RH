import IPRADerivations.Core.BoundedSums
import IPRADerivations.Core.InductionTactic

/-!
# Binder-entry, quantifier-elimination, and bounded-induction tactics

Object-language sequents `Γ ⊢[PRAAx] .all (p ⟶ q)` regularly peel universal
binders and implications, carry derivations from the outer context through
`.shift` and `.wk`, instantiate universally quantified hypotheses with
`Prf.allE`/`Prf.impE`, and run bounded quantifier-free induction (`qfIndUpTo`).

This module provides:

* `Prf.hyp2`, `Prf.hyp3`, `Prf.wk2`, `Prf.wk3`: short structural helpers;
* `qfIndUpTo_of_eq`, `qfInd_of_eq`: induction matching the goal up to a
  substitution equality;
* `step_of_all`, `step1_of_all`, `branch_of_imp`: context-lifting adapters;
* `ipra_enter [p₁, ...] (with [h₁, ...])? (using [l₁, ...])?`: peel `.all` and
  `.imp` layers into named object-language derivations (peeling all leading
  `.all` layers if `[p₁, ...]` is omitted or empty, otherwise stopping after the
  last named `.imp` premise), automatically shifting and weakening any carried
  outer derivations into the resulting context;
* `ipra_elim h at t (with [p₁, ...])? (using [l₁, ...])?`: instantiate a
  universally quantified derivation `h` at `t` and discharge premises;
* `ipra_qfind_upto N with P (hQF)? [l₁, ...]?` and `ipra_qfind_at`: run
  (bounded) quantifier-free induction directly on a goal matching `P[N]`;
* `ipra_step [hI, hlt] (with [h₁, ...])? (using [l₁, ...])?`: return an induction
  step goal to the outer context and enter it via `ipra_enter`;
* `ipra_branch p (with [h₁, ...])? (using [l₁, ...])?`: enter a `Prf.orE` branch
  goal via `branch_of_imp` and `ipra_enter`, keeping carried outer derivations;
* `ipra_eqSubst φ using hab, h [l₁, ...]?`: substitute an object-language
  equality through a formula template `φ`.
-/

namespace LeanProofs.ConciseIPRA.Prf

section Structural

variable {T : ℕ → Type} [Syn T] {Ax : Theory T} {n : ℕ}
  {Γ : List (Fm T n)} {φ ψ χ θ : Fm T n}

theorem hyp2 : χ :: ψ :: φ :: Γ ⊢[Ax] φ := hyp1.wk
theorem hyp3 : θ :: χ :: ψ :: φ :: Γ ⊢[Ax] φ := hyp1.wk.wk
theorem wk2 (h : Γ ⊢[Ax] φ) : χ :: ψ :: Γ ⊢[Ax] φ := h.wk.wk
theorem wk3 (h : Γ ⊢[Ax] φ) : θ :: χ :: ψ :: Γ ⊢[Ax] φ := h.wk.wk.wk

end Structural

end LeanProofs.ConciseIPRA.Prf

namespace LeanProofs.IPRA

open LeanProofs.ConciseIPRA
open ConciseIPRA.PTm (succ zero)
open Syn
open scoped Fm

/-- Bounded quantifier-free induction matching the goal up to a substitution equality. -/
theorem qfIndUpTo_of_eq {n : ℕ} {Γ : List (Fm PTm n)} (N : PTm n) (P : Fm PTm (n + 1)) (hP : P.QF)
    {target : Fm PTm n} (heq : P.subst (Syn.inst N) = target)
    (base : Γ ⊢[PRAAx] P.subst (Syn.inst zero))
    (step : lt (Syn.var 0) (Syn.shift N) :: P :: Γ.map Fm.shift ⊢[PRAAx]
      P.subst (Syn.repl (succ (Syn.var 0)))) :
    Γ ⊢[PRAAx] target :=
  heq ▸ qfIndUpTo N hP base (.impI step)

/-- Unbounded quantifier-free induction instantiated at `N` and matched to the goal up to a substitution equality. -/
theorem qfInd_of_eq {n : ℕ} {Γ : List (Fm PTm n)} (N : PTm n) (P : Fm PTm (n + 1)) (hP : P.QF)
    {target : Fm PTm n} (heq : P.subst (Syn.inst N) = target)
    (base : Γ ⊢[PRAAx] P.subst (Syn.inst zero))
    (step : P :: Γ.map Fm.shift ⊢[PRAAx] P.subst (Syn.repl (succ (Syn.var 0)))) :
    Γ ⊢[PRAAx] target :=
  heq ▸ Prf.allE N (PRA.qfInd P hP base step)

/-- Convert a two-premise bounded induction step goal into a universally quantified implication
in the outer context so `ipra_enter` can shift and weaken outer hypotheses automatically. -/
theorem step_of_all {n : ℕ} {Γ : List (Fm PTm n)} {P Q R : Fm PTm (n + 1)}
    (h : Γ ⊢[PRAAx] Fm.all (P ⟶ Q ⟶ R)) : Q :: P :: Γ.map Fm.shift ⊢[PRAAx] R :=
  ((Prf.allOpen h).wk2.impE Prf.hyp1).impE Prf.hyp0

/-- Convert a one-premise induction step goal into a universally quantified implication
in the outer context so `ipra_enter` can shift and weaken outer hypotheses automatically. -/
theorem step1_of_all {n : ℕ} {Γ : List (Fm PTm n)} {P R : Fm PTm (n + 1)}
    (h : Γ ⊢[PRAAx] Fm.all (P ⟶ R)) : P :: Γ.map Fm.shift ⊢[PRAAx] R :=
  (Prf.allOpen h).wk.impE Prf.hyp0

/-- Convert a `Prf.orE` branch goal `p :: Γ ⊢ q` into an outer implication `Γ ⊢ p ⟶ q`
so `ipra_enter` can weaken carried outer derivations automatically. -/
theorem branch_of_imp {n : ℕ} {Γ : List (Fm PTm n)} {p q : Fm PTm n}
    (h : Γ ⊢[PRAAx] p ⟶ q) : p :: Γ ⊢[PRAAx] q :=
  h.wk.impE Prf.hyp0

/-- Substitute an object-language equality into a formula template `φ`, matching source and goal
up to simplification of `Syn.inst`. -/
theorem eqSubst1_of_eq {n : ℕ} {Γ : List (Fm PTm n)} (φ : Fm PTm (n + 1)) {a b : PTm n}
    {src dst : Fm PTm n} (hsrc : φ.subst (Syn.inst a) = src) (hdst : φ.subst (Syn.inst b) = dst)
    (hab : Γ ⊢[PRAAx] a ≐ b) (h : Γ ⊢[PRAAx] src) : Γ ⊢[PRAAx] dst :=
  hdst ▸ Prf.eqSubst1 φ hab (hsrc.symm ▸ h)

namespace BinderTactics

theorem wkWith {T : ℕ → Type} [Syn T] {Ax : Theory T} {n : ℕ}
    {Γ : List (Fm T n)} {φ : Fm T n} (ψ : Fm T n) (h : Γ ⊢[Ax] φ) : ψ :: Γ ⊢[Ax] φ :=
  h.wk

theorem hyp0With {T : ℕ → Type} [Syn T] (Ax : Theory T) {n : ℕ}
    (Γ : List (Fm T n)) (φ : Fm T n) : φ :: Γ ⊢[Ax] φ :=
  Prf.hyp0

end BinderTactics

end LeanProofs.IPRA

/-! ## Tactics -/

/-- A carried derivation specification for `ipra_enter`: either `h` (reusing the same name)
or `h' := expr` (introducing `expr` under name `h'` after shifting and weakening). -/
declare_syntax_cat ipraCarry
syntax ident : ipraCarry
syntax ident " := " term : ipraCarry

/-- `ipra_enter [p₁, …] (with [h₁, …])? (using [l₁, …])?`: peel leading `.all` binders and `.imp`
premises into named derivations `pᵢ`, and transport each carried outer derivation `hⱼ` into the
inner sequent context by `Prf.shift` and `Prf.wk`, simplifying shifts across all introduced
hypotheses and the conclusion in a single pass.

Stopping semantics:
* When `[p₁, …, pₖ]` is non-empty, peels interleaved `.all` and `.imp` layers until `k`
  implications have been introduced, stopping immediately after the `k`-th implication (leaving any
  trailing `.all` untouched).
* When the premise list is omitted (or empty `[]`), peels all leading `.all` binders and stops
  before the first non-`.all` head. -/
syntax "ipra_enter" (" [" ident,* "]")? (" with " "[" ipraCarry,* "]")?
  (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

open Lean Elab Tactic Meta in
elab_rules : tactic
  | `(tactic| ipra_enter $[[$ps,*]]? $[with [$cs,*]]? $[using [$ls,*]]?) => do
      let pIdents : Array Ident := match ps with
        | some ps => ps.getElems
        | none => #[]
      let carrySpecs : Array (Ident × Term) ← match cs with
        | some cs => cs.getElems.mapM fun c => match c with
          | `(ipraCarry| $id:ident) => return (id, ← `(term| $id:ident))
          | `(ipraCarry| $id:ident := $val:term) => return (id, val)
          | _ => throwUnsupportedSyntax
        | none => pure #[]
      let mut seen : NameSet := {}
      for id in pIdents do
        let nm := id.getId
        if seen.contains nm then
          throwErrorAt id "ipra_enter: duplicate introduced premise name `{nm}`"
        seen := seen.insert nm
      for (id, _) in carrySpecs do
        let nm := id.getId
        if seen.contains nm then
          throwErrorAt id "ipra_enter: duplicate introduced name `{nm}`"
        seen := seen.insert nm
      let userLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma) := match ls with
        | some ls => ls.getElems
        | none => #[]
      let origMVar ← getMainGoal
      let (carried, _) ← origMVar.withContext do
        let origTy ← whnfR (← origMVar.getType)
        let (origAx, origN, origCtx) ← match origTy.getAppFn.constName?, origTy.getAppArgs with
          | some ``LeanProofs.ConciseIPRA.Prf, #[_, _, origAx, origN, origCtx, _] =>
            pure (origAx, origN, origCtx)
          | _, _ => throwError "ipra_enter: expected a `Prf` goal, got {origTy}"
        let carried ← carrySpecs.mapM fun (id, valStx) => do
          let valExpr ← elabTerm valStx none
          let valTy ← whnfR (← inferType valExpr)
          match valTy.getAppFn.constName?, valTy.getAppArgs with
          | some ``LeanProofs.ConciseIPRA.Prf, #[_, _, ax', n', ctx', _] =>
            unless ← isDefEq ax' origAx do
              throwErrorAt id "ipra_enter: carried derivation `{id.getId}` has theory `{ax'}`, expected `{origAx}`"
            unless ← isDefEq n' origN do
              throwErrorAt id "ipra_enter: carried derivation `{id.getId}` has arity `{n'}`, expected `{origN}`"
            unless ← isDefEq ctx' origCtx do
              throwErrorAt id "ipra_enter: carried derivation `{id.getId}` has context `{ctx'}`, expected `{origCtx}`"
          | _, _ =>
            throwErrorAt id "ipra_enter: carried `{id.getId}` is not an object-language derivation (`Prf`), got `{valTy}`"
          return (id, valExpr)
        return (carried, ())
      let mut curMVar := origMVar
      let mut numAlls : Nat := 0
      let mut numImps : Nat := 0
      while (if pIdents.isEmpty then true else numImps < pIdents.size) do
        let step? ← curMVar.withContext do
          let ty ← whnfR (← curMVar.getType)
          let some phi := ty.getAppArgs[5]? | return none
          let phiW ← whnf phi
          if phiW.isAppOf ``LeanProofs.ConciseIPRA.Fm.all then
            return some true
          else if !pIdents.isEmpty && phiW.isAppOf ``LeanProofs.ConciseIPRA.Fm.imp then
            return some false
          else
            return none
        match step? with
        | some true =>
          let [next] ← curMVar.applyConst ``LeanProofs.ConciseIPRA.Prf.allI
            | throwError "ipra_enter: `Prf.allI` produced unexpected subgoals"
          curMVar := next
          numAlls := numAlls + 1
        | some false =>
          let [next] ← curMVar.applyConst ``LeanProofs.ConciseIPRA.Prf.impI
            | throwError "ipra_enter: `Prf.impI` produced unexpected subgoals"
          curMVar := next
          numImps := numImps + 1
        | none => break
      if !pIdents.isEmpty && numImps < pIdents.size then
        throwError "ipra_enter: expected {pIdents.size} implication(s), found only {numImps}"
      let assertItems ← curMVar.withContext do
        let curTy ← whnfR (← curMVar.getType)
        let (axExpr, ctxExpr) ← match curTy.getAppFn.constName?, curTy.getAppArgs with
          | some ``LeanProofs.ConciseIPRA.Prf, #[_, _, axExpr, _, ctxExpr, _] => pure (axExpr, ctxExpr)
          | _, _ => throwError "ipra_enter: unexpected inner goal type {curTy}"
        let mut cur := ctxExpr
        let mut premises : Array Expr := #[]
        let mut tails : Array Expr := #[]
        for _ in [:numImps] do
          let curW ← whnf cur
          match curW.getAppFn.constName?, curW.getAppArgs with
          | some ``List.cons, #[_, hd, tl] =>
            premises := premises.push hd
            tails := tails.push tl
            cur := tl
          | _, _ => throwError "ipra_enter: expected `{numImps}` pushed premises in context {curW}"
        let mut items : Array (Name × Expr × Expr) := #[]
        for i in [:numImps] do
          let idx := numImps - 1 - i
          let mut acc ← mkAppM ``LeanProofs.IPRA.BinderTactics.hyp0With #[axExpr, tails[idx]!, premises[idx]!]
          for step in [:idx] do
            let jIdx := idx - 1 - step
            acc ← mkAppM ``LeanProofs.IPRA.BinderTactics.wkWith #[premises[jIdx]!, acc]
          items := items.push (pIdents[i]!.getId, ← inferType acc, acc)
        for (id, valExpr) in carried do
          let mut acc := valExpr
          for _ in [:numAlls] do
            acc ← mkAppM ``LeanProofs.ConciseIPRA.Prf.shift #[acc]
          for step in [:numImps] do
            let jIdx := numImps - 1 - step
            acc ← mkAppM ``LeanProofs.IPRA.BinderTactics.wkWith #[premises[jIdx]!, acc]
          -- A let-bound context and its expansion agree definitionally, but
          -- simp can fuse nested maps on only the expanded side. Give every
          -- carried proof the goal's context before simplifying them together.
          let .app (.app prf ctx) φ ← whnfR (← inferType acc)
            | throwErrorAt id "ipra_enter: expected a carried derivation"
          unless ← isDefEq ctx ctxExpr do
            throwErrorAt id "ipra_enter: carried derivation has context {ctx}, expected {ctxExpr}"
          items := items.push (id.getId, mkApp2 prf ctxExpr φ, acc)
        return items
      for (nm, ty, pf) in assertItems do
        curMVar ← curMVar.assert nm ty pf
        let (_, next) ← curMVar.intro1P
        curMVar := next
      replaceMainGoal [curMVar]
      if numAlls > 0 || !userLs.isEmpty then
        let locTerms : Array (TSyntax [`term, ``Lean.Parser.Tactic.locationType]) :=
          (pIdents ++ carried.map Prod.fst).map fun id => ⟨id.raw⟩
        let simpLemmas ← if numAlls > 0 then do
          let lFm ← `(Lean.Parser.Tactic.simpLemma| LeanProofs.ConciseIPRA.Fm.shift)
          let lSyn ← `(Lean.Parser.Tactic.simpLemma| LeanProofs.ConciseIPRA.Syn.shift)
          pure (#[lFm, lSyn] ++ userLs)
        else pure userLs
        if locTerms.isEmpty then
          evalTactic (← `(tactic| simp (config := { failIfUnchanged := false }) [$simpLemmas,*]))
        else
          evalTactic (← `(tactic| simp (config := { failIfUnchanged := false })
            [$simpLemmas,*] at $[$locTerms]* ⊢))

/-- `ipra_elim h at t (with [p₁, …])? (using [l₁, …])?`: instantiate a universally
quantified derivation `h` at `t` and apply modus ponens with `[p₁, …]`. -/
syntax "ipra_elim " term " at " term (" with " "[" term,* "]")?
  (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

macro_rules
  | `(tactic| ipra_elim $h at $t $[with [$ps,*]]? $[using [$ls,*]]?) => do
    let extra : Array (Lean.TSyntax ``Lean.Parser.Tactic.simpLemma) := match ls with
      | some ls => ls.getElems
      | none => #[]
    let step ← `(tactic| simpa [LeanProofs.ConciseIPRA.Syn.inst_zero,
        LeanProofs.ConciseIPRA.Syn.subst_inst_shift, $extra,*]
        using LeanProofs.ConciseIPRA.Prf.allE $t $h)
    match ps with
    | none => return step
    | some ps =>
      let elems := ps.getElems
      if elems.isEmpty then
        return step
      else
        let mut acc : Lean.Term ← `(term| ?_)
        for p in elems do
          acc ← `(term| LeanProofs.ConciseIPRA.Prf.impE $acc $p)
        `(tactic| (refine $acc; $step))

/-- `ipra_qfind_upto N with P (hQF)? [l₁, …]?`: bounded quantifier-free induction matching `P[N]`. -/
syntax "ipra_qfind_upto " term " with " term:max (" (" term ")")? (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

macro_rules
  | `(tactic| ipra_qfind_upto $N with $P $[($qf)]? $[[$ls,*]]?) => do
    let qfTerm : Lean.Term ← match qf with
      | some qf => pure qf
      | none => `(term| by trivial)
    let extra : Array (Lean.TSyntax ``Lean.Parser.Tactic.simpLemma) := match ls with
      | some ls => ls.getElems
      | none => #[]
    `(tactic| (refine LeanProofs.IPRA.qfIndUpTo_of_eq $N $P ($qfTerm)
                  (by simp [LeanProofs.ConciseIPRA.Syn.inst_zero,
                    LeanProofs.ConciseIPRA.Syn.subst_inst_shift, $extra,*])
                  ?_ ?_ <;>
        simp [LeanProofs.ConciseIPRA.Syn.inst_zero, LeanProofs.ConciseIPRA.Syn.subst_inst_shift,
          LeanProofs.ConciseIPRA.Syn.repl_zero, LeanProofs.IPRA.subst_repl_shift, $extra,*]))

/-- `ipra_qfind_at N with P (hQF)? [l₁, …]?`: unbounded quantifier-free induction instantiated at `N`. -/
syntax "ipra_qfind_at " term " with " term:max (" (" term ")")? (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

macro_rules
  | `(tactic| ipra_qfind_at $N with $P $[($qf)]? $[[$ls,*]]?) => do
    let qfTerm : Lean.Term ← match qf with
      | some qf => pure qf
      | none => `(term| by trivial)
    let extra : Array (Lean.TSyntax ``Lean.Parser.Tactic.simpLemma) := match ls with
      | some ls => ls.getElems
      | none => #[]
    `(tactic| (refine LeanProofs.IPRA.qfInd_of_eq $N $P ($qfTerm)
                  (by simp [LeanProofs.ConciseIPRA.Syn.inst_zero,
                    LeanProofs.ConciseIPRA.Syn.subst_inst_shift, $extra,*])
                  ?_ ?_ <;>
        simp [LeanProofs.ConciseIPRA.Syn.inst_zero, LeanProofs.ConciseIPRA.Syn.subst_inst_shift,
          LeanProofs.ConciseIPRA.Syn.repl_zero, LeanProofs.IPRA.subst_repl_shift, $extra,*]))

/-- `ipra_step [hI, hlt] (with [h₁, …])? (using [l₁, …])?`: turn a one- or two-premise induction
step goal back into a `Γ`-context quantified implication (`step1_of_all` / `step_of_all`) and enter
it via `ipra_enter`, automatically shifting and weakening outer hypotheses `[h₁, …]`. -/
syntax "ipra_step " "[" ident,* "]" (" with " "[" ipraCarry,* "]")?
  (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

macro_rules
  | `(tactic| ipra_step [$ps,*] $[with [$cs,*]]? $[using [$ls,*]]?) => do
    match ps.getElems.size with
    | 1 =>
      `(tactic| (refine LeanProofs.IPRA.step1_of_all ?_
                 ipra_enter [$ps,*] $[with [$cs,*]]? $[using [$ls,*]]?))
    | 2 =>
      `(tactic| (refine LeanProofs.IPRA.step_of_all ?_
                 ipra_enter [$ps,*] $[with [$cs,*]]? $[using [$ls,*]]?))
    | _ => Lean.Macro.throwError "ipra_step expects one or two premise names"

/-- `ipra_branch p (with [h₁, …])? (using [l₁, …])?`: turn a `Prf.orE` branch goal `p :: Γ ⊢ q`
back into an outer implication (`branch_of_imp`) and enter it via `ipra_enter`, naming the branch
assumption `p` and automatically weakening carried outer derivations `[h₁, …]`. -/
syntax "ipra_branch " ident (" with " "[" ipraCarry,* "]")?
  (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

macro_rules
  | `(tactic| ipra_branch $p $[with [$cs,*]]? $[using [$ls,*]]?) =>
    `(tactic| (refine LeanProofs.IPRA.branch_of_imp ?_
               ipra_enter [$p] $[with [$cs,*]]? $[using [$ls,*]]?))

/-- `ipra_eqSubst φ using hab, h [l₁, …]?`: transport `h : Γ ⊢ φ[a]` to `Γ ⊢ φ[b]` along `hab : Γ ⊢ a ≐ b`. -/
syntax "ipra_eqSubst " term:max " using " term ", " term:max (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

macro_rules
  | `(tactic| ipra_eqSubst $φ using $hab, $h $[[$ls,*]]?) => do
    let extra : Array (Lean.TSyntax ``Lean.Parser.Tactic.simpLemma) := match ls with
      | some ls => ls.getElems
      | none => #[]
    `(tactic| refine LeanProofs.IPRA.eqSubst1_of_eq $φ
        (by simp [LeanProofs.ConciseIPRA.Syn.inst_zero,
          LeanProofs.ConciseIPRA.Syn.subst_inst_shift, $extra,*])
        (by simp [LeanProofs.ConciseIPRA.Syn.inst_zero,
          LeanProofs.ConciseIPRA.Syn.subst_inst_shift, $extra,*])
        $hab $h)
