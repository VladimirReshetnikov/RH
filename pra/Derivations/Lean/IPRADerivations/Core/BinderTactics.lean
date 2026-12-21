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
  universally quantified derivation `h` at `t` and discharge premises.
  Repeat `at` for interleaved quantifiers and implications, for example
  `ipra_elim h at i with [hi] at j with [hj]`;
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

namespace LeanProofs.IPRA.BinderTactics
open Lean Meta

/-- Enter the first `count` implications, opening intervening universals. A zero
count opens just the leading universals. Return the number of shifts needed. -/
def openBinders (tactic : String) (goal : MVarId) (count : Nat) : MetaM (MVarId × Nat) := do
  let mut g := goal
  let mut shifts := 0
  let mut imps := 0
  while count == 0 || imps < count do
    let head : Option Name ← g.withContext do
      let some φ := (← whnfR (← g.getType)).getAppArgs[5]? | return none
      return (← whnf φ).getAppFn.constName?
    if head == some ``LeanProofs.ConciseIPRA.Fm.all then
      let [next] ← g.applyConst ``LeanProofs.ConciseIPRA.Prf.allI
        | throwError "{tactic}: unexpected subgoals from `Prf.allI`"
      g := next
      shifts := shifts + 1
    else if count != 0 && head == some ``LeanProofs.ConciseIPRA.Fm.imp then
      let [next] ← g.applyConst ``LeanProofs.ConciseIPRA.Prf.impI
        | throwError "{tactic}: unexpected subgoals from `Prf.impI`"
      g := next
      imps := imps + 1
    else break
  if imps < count then
    throwError "{tactic}: expected {count} implication(s), found only {imps}"
  return (g, shifts)

/-- Introduce the first named premises and carry proofs from the outer context.
Names follow implication order. The context stores the newest premise first.
Sum tactics can omit names for some or all of the new premises. -/
def introduceProofs (tactic : String) (goal : MVarId) (shifts numImps : Nat)
    (names : Array Ident) (carried : Array (Ident × Expr)) : MetaM MVarId := do
  let items ← goal.withContext do
    let ty ← whnfR (← goal.getType)
    let (ax, ctx) ← match ty.getAppFn.constName?, ty.getAppArgs with
      | some ``LeanProofs.ConciseIPRA.Prf, #[_, _, ax, _, ctx, _] => pure (ax, ctx)
      | _, _ => throwError "{tactic}: unexpected inner goal type {ty}"
    let mut tail := ctx
    let mut premises : Array Expr := #[]
    let mut tails : Array Expr := #[]
    for _ in [:numImps] do
      -- Opening a later universal can wrap this cons in a context shift.
      let cons ← whnf tail
      match cons.getAppFn.constName?, cons.getAppArgs with
      | some ``List.cons, #[_, hd, tl] =>
        premises := premises.push hd
        tails := tails.push tl
        tail := tl
      | _, _ => throwError "{tactic}: expected {numImps} pushed premises in {ctx}"
    let weaken : Expr → Nat → MetaM Expr := fun pf count => do
      let mut acc := pf
      for i in [:count] do
        acc ← mkAppM ``wkWith #[premises[count - 1 - i]!, acc]
      pure acc
    let mut items : Array (Name × Expr × Expr) := #[]
    for id in names, i in [:numImps] do
      let j := numImps - 1 - i
      let pf ← mkAppM ``hyp0With #[ax, tails[j]!, premises[j]!]
      let acc ← weaken pf j
      items := items.push (id.getId, ← inferType acc, acc)
    for (id, pf) in carried do
      let mut shifted := pf
      for _ in [:shifts] do
        shifted ← mkAppM ``LeanProofs.ConciseIPRA.Prf.shift #[shifted]
      let acc ← weaken shifted numImps
      -- Keep let-bound contexts identical when simp fuses nested maps.
      let .app (.app prf actual) φ ← whnfR (← inferType acc)
        | throwErrorAt id "{tactic}: expected a carried derivation"
      unless ← isDefEq actual ctx do
        throwErrorAt id "{tactic}: carried derivation has context {actual}, expected {ctx}"
      items := items.push (id.getId, mkApp2 prf ctx φ, acc)
    return items
  let mut g := goal
  for (nm, ty, pf) in items do
    let (_, next) ← (← g.assert nm ty pf).intro1P
    g := next
  return g

end LeanProofs.IPRA.BinderTactics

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
      let (inner, numAlls) ← LeanProofs.IPRA.BinderTactics.openBinders "ipra_enter" origMVar pIdents.size
      let curMVar ← LeanProofs.IPRA.BinderTactics.introduceProofs "ipra_enter" inner numAlls
        pIdents.size pIdents carried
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

namespace LeanProofs.IPRA.BinderTactics

open Lean

/-- Apply the object-language premises in order. -/
def applyPremises (proof : Term) (premises : Array Term) : MacroM Term := do
  let mut result := proof
  for p in premises do
    result ← `(term| LeanProofs.ConciseIPRA.Prf.impE $result $p)
  return result

/-- Bind the result of one specialization. Keep the syntax for named
specialization in its own module so that importing the binder tactics
alone leaves `as` available as an identifier. -/
def mkSpecialization (h t : Term) (name : Ident) (premises : Array Term)
    (extra : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) : MacroM Lean.Syntax.Tactic := do
  let step ← `(tactic| (
    have $name := LeanProofs.ConciseIPRA.Prf.allE $t $h
    simp -failIfUnchanged [LeanProofs.ConciseIPRA.Syn.inst_zero,
      LeanProofs.ConciseIPRA.Syn.subst_inst_shift, $extra,*] at $name:ident))
  if premises.isEmpty then return step
  let result ← applyPremises name premises
  `(tactic| ($step; replace $name := $result))

end LeanProofs.IPRA.BinderTactics

syntax ipraElimStep := " at " term (" with " "[" term,* "]")?
  (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")?

/-- Instantiate one universal quantifier at each `at` and apply the corresponding
premises before proceeding. Each step has its own optional substitution lemmas.
For example, `ipra_elim h at i with [hi] at j with [hj]` uses a proof of
`∀ i, P i → ∀ j, Q i j → R i j`. -/
syntax "ipra_elim " term ipraElimStep+ : tactic

open LeanProofs.IPRA.BinderTactics in
macro_rules
  | `(tactic| ipra_elim $h at $t $[with [$ps,*]]? $[using [$ls,*]]? $rest:ipraElimStep*) => do
    let extra := (ls.map (·.getElems)).getD #[]
    let premises := (ps.map (·.getElems)).getD #[]
    if !rest.isEmpty then
      let name ← `(ident| intermediate)
      let step ← mkSpecialization h t name premises extra
      return ← `(tactic| ($step; ipra_elim $name $rest:ipraElimStep*))
    let step ← `(tactic| simpa [LeanProofs.ConciseIPRA.Syn.inst_zero,
        LeanProofs.ConciseIPRA.Syn.subst_inst_shift, $extra,*]
        using LeanProofs.ConciseIPRA.Prf.allE $t $h)
    if premises.isEmpty then return step
    let target ← applyPremises (← `(term| ?_)) premises
    `(tactic| (refine $target; $step))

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
