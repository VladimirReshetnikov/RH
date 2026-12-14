import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.SumLemmas
import IPRADerivations.Core.SumOrder
import IPRADerivations.Core.ProdLemmas

/-!
# Goal-abstracted induction, bounded sum/product entry, and multi-binder elimination tactics

This zero-fan-out leaf tactic module extends `Core/BinderTactics` with:

* `ipra_induct N (hQF)? (using [l₁, …])?` and `ipra_induct_upto N (hQF)? (using [l₁, …])?`:
  automatically abstract target term `N : PTm n` from the current `PRAAx` goal into `var 0` of
  a formula template `P : Fm PTm (n + 1)` (preserving closed `zero` and shifting `N`-free
  subterms/integer terms/formulas automatically), prove `P.QF` and `P[N] = goal`, invoke
  `qfInd_of_eq` / `qfIndUpTo_of_eq`, and push substitutions through both base and step goals;
* `ipra_sum_congr`, `ipra_sum_zero`, `ipra_prod_congr`: apply bounded congruence / vanishing lemmas
  and enter the quantified pointwise goal via `ipra_enter`;
* `ipra_cases disj as [h₁, h₂] ...` / `ipra_cases disj as h ...`: split `Prf.orE disj` and enter
  both branches cleanly via `ipra_branch`;
* `ipra_elims h at [t₁, …] (with [p₁, …])? (using [l₁, …])?`: instantiate multiple `.all`
  binders at `[t₁, …]` and discharge `.imp` premises `[p₁, …]`;
* `ipra_obtain pat := h (with [c₁, …])? (using [l₁, …])?`: destructure nested conjunctions `⋏`
  via `Prf.andE₁`/`Prf.andE₂` or unpack an existential `Fm.ex` via `exE_of_all` + `ipra_enter`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs true
set_option linter.unusedVariables true

namespace LeanProofs.IPRA.InductTactics

open LeanProofs.ConciseIPRA
open Syn
open scoped Fm

/-! ## Helper lemmas for shifted integer terms, formulas, and vector literals -/

/-- Weaken an integer term by one fresh de Bruijn variable (index `0`). -/
def ztShift {n : ℕ} (u : ZT n) : ZT (n + 1) :=
  u.subst (fun i => Syn.var i.succ)

@[simp] theorem ztShift_subst_inst {n : ℕ} (u : ZT n) (t : PTm n) :
    (ztShift u).subst (Syn.inst t) = u := by
  rcases u with ⟨p, q⟩
  simp [ztShift, ZT.subst, Syn.subst_subst]

@[simp] theorem ztShift_subst_repl {n : ℕ} (u : ZT n) (s : PTm (n + 1)) :
    (ztShift u).subst (Syn.repl s) = ztShift u := by
  rcases u with ⟨p, q⟩
  simp [ztShift, ZT.subst, Syn.subst_subst]

@[simp] theorem fmShift_subst_inst {n : ℕ} (φ : Fm PTm n) (t : PTm n) :
    (Fm.shift φ).subst (Syn.inst t) = φ := by
  rw [Fm.subst_shift]
  simp

@[simp] theorem fmShift_subst_repl {n : ℕ} (φ : Fm PTm n) (s : PTm (n + 1)) :
    (Fm.shift φ).subst (Syn.repl s) = Fm.shift φ := by
  rw [Fm.subst_shift]
  simp [Fm.shift]

@[simp] theorem up_two {n m : ℕ} (σ : Fin (n + 2) → PTm m) :
    Syn.up σ 2 = Syn.shift (σ 1) := Syn.up_succ σ 1
@[simp] theorem up_three {n m : ℕ} (σ : Fin (n + 3) → PTm m) :
    Syn.up σ 3 = Syn.shift (σ 2) := Syn.up_succ σ 2
@[simp] theorem up_four {n m : ℕ} (σ : Fin (n + 4) → PTm m) :
    Syn.up σ 4 = Syn.shift (σ 3) := Syn.up_succ σ 3
@[simp] theorem up_five {n m : ℕ} (σ : Fin (n + 5) → PTm m) :
    Syn.up σ 5 = Syn.shift (σ 4) := Syn.up_succ σ 4

@[simp] theorem fmShift_QF {n : ℕ} (φ : Fm PTm n) (h : φ.QF) : (Fm.shift φ).QF := by
  induction φ with
  | eq _ _ => trivial
  | bot => trivial
  | and _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | or _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | imp _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | all _ _ => cases h
  | ex _ _ => cases h

@[simp] theorem fmQF_eq {n : ℕ} (s t : PTm n) : (s ≐ t).QF := True.intro
@[simp] theorem fmQF_bot {n : ℕ} : (Fm.bot : Fm PTm n).QF := True.intro
@[simp] theorem fmQF_and {n : ℕ} (φ ψ : Fm PTm n) : (φ ⋏ ψ).QF ↔ φ.QF ∧ ψ.QF := Iff.rfl
@[simp] theorem fmQF_or {n : ℕ} (φ ψ : Fm PTm n) : (φ ⋎ ψ).QF ↔ φ.QF ∧ ψ.QF := Iff.rfl
@[simp] theorem fmQF_imp {n : ℕ} (φ ψ : Fm PTm n) : (φ ⟶ ψ).QF ↔ φ.QF ∧ ψ.QF := Iff.rfl
@[simp] theorem neg_QF {n : ℕ} (φ : Fm PTm n) : (neg φ).QF ↔ φ.QF := by
  simp [neg, Fm.QF]
@[simp] theorem ztEq_QF {n : ℕ} (u v : ZT n) : (ZT.eq u v).QF := True.intro

@[simp] theorem ztPos_subst {n m : ℕ} (σ : Fin n → PTm m) (u : ZT n) :
    Syn.subst σ u.pos = (u.subst σ).pos := rfl

@[simp] theorem ztNeg_subst {n m : ℕ} (σ : Fin n → PTm m) (u : ZT n) :
    Syn.subst σ u.neg = (u.subst σ).neg := rfl

/-- Push substitution into a `Matrix.vecCons` tuple of `PTm` terms. -/
theorem subst_vecCons {n m k : ℕ} (σ : Fin n → PTm m) (x : PTm n) (xs : Fin k → PTm n) :
    (fun i => Syn.subst σ (Matrix.vecCons x xs i)) =
      Matrix.vecCons (Syn.subst σ x) (fun i => Syn.subst σ (xs i)) :=
  funext (Fin.cases rfl (fun _ => rfl))

/-- Push substitution into `Matrix.vecEmpty`. -/
theorem subst_vecEmpty {n m : ℕ} (σ : Fin n → PTm m) :
    (fun i : Fin 0 => Syn.subst σ (Matrix.vecEmpty i)) = Matrix.vecEmpty := by
  funext i
  exact Fin.elim0 i

/-- Collapse a constant `Fin 1` function back into a singleton vector literal. -/
theorem vecFun_singleton {α : Type*} (x : α) :
    (fun _ : Fin 1 => x) = ![x] := by
  funext i
  exact Subsingleton.elim i 0 ▸ rfl

/-- Convert an existential elimination goal into a universally quantified implication in the outer
context so `ipra_enter` can shift and weaken carried outer derivations automatically. -/
theorem exE_of_all {n : ℕ} {Γ : List (Fm PTm n)} {φ : Fm PTm (n + 1)} {ψ : Fm PTm n}
    (hex : Γ ⊢[PRAAx] Fm.ex φ)
    (h : Γ ⊢[PRAAx] Fm.all (φ ⟶ Fm.shift ψ)) :
    Γ ⊢[PRAAx] ψ :=
  Prf.exE hex ((Prf.allOpen h).wk.impE Prf.hyp0)

/-! ## MetaM Auto-Abstraction Engine -/

open Lean Elab Tactic Meta

private inductive ArityKind where
  | tm | zt | fm | other
  deriving BEq

private def parsePrfGoal (goal : MVarId) : MetaM (Expr × Expr × Expr) :=
  goal.withContext do
    let ty ← instantiateMVars (← whnfR (← goal.getType))
    match ty.getAppFn.constName?, ty.getAppArgs with
    | some ``LeanProofs.ConciseIPRA.Prf, #[_, _, ax, n, Γ, φ] =>
      unless ← withNewMCtxDepth (isDefEq ax (mkConst ``LeanProofs.ConciseIPRA.PRAAx)) do
        throwError "expected a `PRAAx` derivation goal, got theory `{ax}`"
      return (n, Γ, φ)
    | _, _ =>
      throwError "expected a `Prf` goal, got `{ty}`"

private def classifyExprType (n ty : Expr) : MetaM ArityKind := do
  let ty ← whnfR ty
  match ty.getAppFn.constName?, ty.getAppArgs with
  | some ``LeanProofs.ConciseIPRA.PTm, #[k] =>
    if ← withNewMCtxDepth (isDefEq k n) then return .tm else return .other
  | some ``LeanProofs.IPRA.ZT, #[k] =>
    if ← withNewMCtxDepth (isDefEq k n) then return .zt else return .other
  | some ``LeanProofs.ConciseIPRA.Fm, args =>
    if let some k := args.back? then
      if ← withNewMCtxDepth (isDefEq k n) then return .fm else return .other
    else
      return .other
  | _, _ => return .other

private def classifyTypeArg (n arg : Expr) : MetaM (Option ArityKind) := do
  let ty ← whnfR (← inferType arg)
  if !ty.isSort then return none
  let k ← classifyExprType n arg
  if k == .other then return none else return some k

private def isPTmVecLiteral (n e : Expr) : MetaM Bool := do
  let mut cur := e
  while true do
    if cur.isAppOfArity ``Matrix.vecEmpty 1 then
      let k ← classifyExprType n cur.getAppArgs[0]!
      return k == .tm
    else if cur.isAppOfArity ``Matrix.vecCons 4 then
      let args := cur.getAppArgs
      let k ← classifyExprType n args[0]!
      if k != .tm then return false
      cur := args[3]!
    else
      return false
  return false

private def findArityParam? (params args : Array Expr) (body : Expr) : MetaM (Option FVarId) := do
  let bodyW ← whnfR body
  let candidate? : Option Expr := match bodyW.getAppFn.constName?, bodyW.getAppArgs with
    | some ``LeanProofs.ConciseIPRA.PTm, #[p] => some p
    | some ``LeanProofs.IPRA.ZT, #[p] => some p
    | some ``LeanProofs.ConciseIPRA.Fm, bArgs => bArgs.back?
    | none, bArgs =>
      match bodyW.getAppFn.fvarId? with
      | some fid =>
        match params.findIdx? (·.fvarId! == fid) with
        | some j =>
          if j < args.size then
            let argFn := args[j]!.getAppFn.constName?
            if argFn == some ``LeanProofs.ConciseIPRA.PTm ||
               argFn == some ``LeanProofs.IPRA.ZT ||
               argFn == some ``LeanProofs.ConciseIPRA.Fm then
              bArgs.back?
            else none
          else none
        | none => none
      | none => none
    | _, _ => none
  match candidate? with
  | some p =>
    if p.isFVar && params.any (·.fvarId! == p.fvarId!) then
      return some p.fvarId!
    else
      return none
  | none => return none

private def hasAnyFVar (set : FVarIdSet) (e : Expr) : Bool :=
  e.hasAnyFVar (set.contains ·)

private def isOpaqueBinderOrShiftHead (fn : Name) : Bool :=
  fn == ``LeanProofs.ConciseIPRA.Fm.all || fn == ``LeanProofs.ConciseIPRA.Fm.ex ||
  fn == ``LeanProofs.ConciseIPRA.Syn.var ||
  fn == ``LeanProofs.ConciseIPRA.Syn.shift ||
  fn == ``LeanProofs.ConciseIPRA.Fm.shift ||
  fn == ``LeanProofs.IPRA.InductTactics.ztShift

private def mkAdd1 (n : Expr) : MetaM Expr :=
  mkAppM ``HAdd.hAdd #[n, mkNatLit 1]

private def mkVar0 (n1 : Expr) : MetaM Expr := do
  let finTy := mkApp (mkConst ``Fin) n1
  let fin0 ← mkAppOptM ``OfNat.ofNat #[some finTy, some (mkRawNatLit 0), none]
  mkAppOptM ``LeanProofs.ConciseIPRA.Syn.var
    #[some (mkConst ``LeanProofs.ConciseIPRA.PTm), none, some n1, some fin0]

private def shiftTm (e : Expr) : MetaM Expr := do
  if e.isAppOfArity ``LeanProofs.ConciseIPRA.PTm.zero 1 then
    let n1 ← mkAdd1 e.getAppArgs[0]!
    mkAppOptM ``LeanProofs.ConciseIPRA.PTm.zero #[some n1]
  else
    mkAppOptM ``LeanProofs.ConciseIPRA.Syn.shift
      #[some (mkConst ``LeanProofs.ConciseIPRA.PTm), none, none, some e]

private def shiftZt (e : Expr) : MetaM Expr :=
  mkAppM ``LeanProofs.IPRA.InductTactics.ztShift #[e]

private def shiftFm (e : Expr) : MetaM Expr :=
  mkAppM ``LeanProofs.ConciseIPRA.Fm.shift #[e]

private def unfoldLocalLet? (e : Expr) : MetaM (Option Expr) := do
  if e.isFVar then
    if let some ldecl := (← getLCtx).find? e.fvarId! then
      return ldecl.value?
  return none

private partial def abstractVec (n n1 targetN var0 : Expr)
    (onTm : Expr → MetaM (Expr × Bool)) (v : Expr) : MetaM (Option (Expr × Bool)) := do
  if v.isAppOfArity ``Matrix.vecEmpty 1 then
    let ptmN1 := mkApp (mkConst ``LeanProofs.ConciseIPRA.PTm) n1
    let res ← mkAppOptM ``Matrix.vecEmpty #[some ptmN1]
    return some (res, false)
  else if v.isAppOfArity ``Matrix.vecCons 4 then
    let args := v.getAppArgs
    let (hd', fHd) ← onTm args[2]!
    let some (tl', fTl) ← abstractVec n n1 targetN var0 onTm args[3]! | return none
    let res ← mkAppM ``Matrix.vecCons #[hd', tl']
    return some (res, fHd || fTl)
  else
    return none

private def abstractApp (n n1 targetN var0 : Expr) (e : Expr)
    (onTm : Expr → MetaM (Expr × Bool))
    (onZt : Expr → MetaM (Expr × Bool))
    (onFm : Expr → MetaM (Expr × Bool)) : MetaM (Option (Expr × Bool)) := do
  let fn := e.getAppFn
  let some fnName := fn.constName? | return none
  if isOpaqueBinderOrShiftHead fnName then return none
  let args := e.getAppArgs
  if fnName == ``LeanProofs.IPRA.ZT.pos || fnName == ``LeanProofs.IPRA.ZT.neg then
    if let some last := args.back? then
      if last.getAppFn.constName?.isNone && !last.isFVar then
        return none
  let ptmN1 := mkApp (mkConst ``LeanProofs.ConciseIPRA.PTm) n1
  let ztN1 := mkApp (mkConst ``LeanProofs.IPRA.ZT) n1
  let fmN1 := mkApp2 (mkConst ``LeanProofs.ConciseIPRA.Fm)
    (mkConst ``LeanProofs.ConciseIPRA.PTm) n1
  let fnConst ← getConstInfo fnName
  let fnTy := fnConst.instantiateTypeLevelParams fn.constLevels!
  forallBoundedTelescope fnTy (some args.size) fun params body => do
    if params.size != args.size then return none
    let arityParam? ← findArityParam? params args body
    let mut depVars : FVarIdSet := {}
    if let some ap := arityParam? then
      depVars := depVars.insert ap
    let mut optArgs : Array (Option Expr) := #[]
    let mut anyFound := false
    for i in [:args.size] do
      let param := params[i]!
      let arg := args[i]!
      let pDecl ← param.fvarId!.getDecl
      if some param.fvarId! == arityParam? then
        optArgs := optArgs.push (some n1)
      else if arityParam?.isSome && !hasAnyFVar depVars pDecl.type then
        -- Keep arity-independent instances. Re-synthesizing one inside
        -- forallBoundedTelescope can capture its temporary local instance,
        -- which goes out of scope before we instantiate the induction formula.
        optArgs := optArgs.push (some arg)
      else if pDecl.binderInfo.isInstImplicit then
        depVars := depVars.insert param.fvarId!
        optArgs := optArgs.push none
      else if let some tyKind ← classifyTypeArg n arg then
        depVars := depVars.insert param.fvarId!
        match tyKind with
        | .tm => optArgs := optArgs.push (some ptmN1)
        | .zt => optArgs := optArgs.push (some ztN1)
        | .fm => optArgs := optArgs.push (some fmN1)
        | .other => return none
      else
        let argTy ← inferType arg
        let argKind ← classifyExprType n argTy
        match argKind with
        | .tm =>
          depVars := depVars.insert param.fvarId!
          let (sub', f) ← onTm arg
          anyFound := anyFound || f
          optArgs := optArgs.push (some sub')
        | .zt =>
          depVars := depVars.insert param.fvarId!
          let (sub', f) ← onZt arg
          anyFound := anyFound || f
          optArgs := optArgs.push (some sub')
        | .fm =>
          depVars := depVars.insert param.fvarId!
          let (sub', f) ← onFm arg
          anyFound := anyFound || f
          optArgs := optArgs.push (some sub')
        | .other =>
          if ← isPTmVecLiteral n arg then
            depVars := depVars.insert param.fvarId!
            let some (vec', f) ← abstractVec n n1 targetN var0 onTm arg | return none
            anyFound := anyFound || f
            optArgs := optArgs.push (some vec')
          else
            if hasAnyFVar depVars pDecl.type then return none
            if n.isFVar && (arg.containsFVar n.fvarId! || argTy.containsFVar n.fvarId!) then
              return none
            optArgs := optArgs.push (some arg)
    if !anyFound then
      return some (e, false)
    let built ← try
      mkAppOptM fnName optArgs
    catch _ =>
      return none
    return some (built, true)

mutual

private partial def abstractTm (n n1 targetN var0 : Expr) (e : Expr) :
    MetaM (Expr × Bool) := do
  if ← withNewMCtxDepth (isDefEq e targetN) then
    return (var0, true)
  if let some (built, found) ← abstractApp n n1 targetN var0 e
      (abstractTm n n1 targetN var0)
      (abstractZt n n1 targetN var0)
      (abstractFm n n1 targetN var0) then
    if found then
      return (built, true)
    else
      return (← shiftTm e, false)
  if let some val ← unfoldLocalLet? e then
    let (built, found) ← abstractTm n n1 targetN var0 val
    if found then
      return (built, true)
  return (← shiftTm e, false)

private partial def abstractZt (n n1 targetN var0 : Expr) (e : Expr) :
    MetaM (Expr × Bool) := do
  if let some (built, found) ← abstractApp n n1 targetN var0 e
      (abstractTm n n1 targetN var0)
      (abstractZt n n1 targetN var0)
      (abstractFm n n1 targetN var0) then
    if found then
      return (built, true)
    else
      return (← shiftZt e, false)
  if let some val ← unfoldLocalLet? e then
    let (built, found) ← abstractZt n n1 targetN var0 val
    if found then
      return (built, true)
  return (← shiftZt e, false)

private partial def abstractFm (n n1 targetN var0 : Expr) (e : Expr) :
    MetaM (Expr × Bool) := do
  if let some (built, found) ← abstractApp n n1 targetN var0 e
      (abstractTm n n1 targetN var0)
      (abstractZt n n1 targetN var0)
      (abstractFm n n1 targetN var0) then
    if found then
      return (built, true)
    else
      return (← shiftFm e, false)
  if let some val ← unfoldLocalLet? e then
    let (built, found) ← abstractFm n n1 targetN var0 val
    if found then
      return (built, true)
  return (← shiftFm e, false)

end

private def proveQFMVar (goal : MVarId) (P : Expr)
    (userLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) : TacticM Expr :=
  goal.withContext do
    let qfTy ← mkAppOptM ``LeanProofs.ConciseIPRA.Fm.QF #[some (mkConst ``LeanProofs.ConciseIPRA.PTm), none, some P]
    let st ← saveState
    let m ← mkFreshExprMVar qfTy
    let origGoals ← getGoals
    try
      setGoals [m.mvarId!]
      let closed ← try
        withOptions (fun o => o.setBool `linter.unusedSimpArgs false) do
          try evalTactic (← `(tactic| trivial)) catch _ => pure ()
          if !(← getGoals).isEmpty then
            try
              evalTactic (← `(tactic| simp only [
                LeanProofs.ConciseIPRA.Fm.QF,
                LeanProofs.IPRA.InductTactics.fmQF_eq,
                LeanProofs.IPRA.InductTactics.fmQF_bot,
                LeanProofs.IPRA.InductTactics.fmQF_and,
                LeanProofs.IPRA.InductTactics.fmQF_or,
                LeanProofs.IPRA.InductTactics.fmQF_imp,
                LeanProofs.IPRA.InductTactics.fmShift_QF,
                LeanProofs.IPRA.InductTactics.neg_QF,
                LeanProofs.IPRA.InductTactics.ztEq_QF,
                LeanProofs.IPRA.le_QF,
                LeanProofs.IPRA.lt_QF,
                $userLs,*]))
            catch _ => pure ()
        pure (← getGoals).isEmpty
      catch _ => pure false
      if closed then
        let res ← instantiateMVars m
        setGoals origGoals
        return res
      restoreState st
      throwError "ipra_induct: could not prove `{← instantiateMVars qfTy}` (formula may contain quantifiers, or pass explicit `(hQF)` / add `.QF` lemma to `using [...]`)"
    catch e =>
      restoreState st
      throw e

private def proveInstEqMVar (goal : MVarId) (eqTy : Expr)
    (userLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) : TacticM Expr :=
  goal.withContext do
    let st ← saveState
    let m ← mkFreshExprMVar eqTy
    let origGoals ← getGoals
    try
      setGoals [m.mvarId!]
      let closed ← try
        withOptions (fun o => o.setBool `linter.unusedSimpArgs false) do
          try
            evalTactic (← `(tactic| simp (config := { failIfUnchanged := false }) [
              LeanProofs.ConciseIPRA.Syn.inst_zero,
              LeanProofs.ConciseIPRA.Syn.subst_inst_shift,
              LeanProofs.IPRA.InductTactics.ztShift_subst_inst,
              LeanProofs.IPRA.InductTactics.fmShift_subst_inst,
              LeanProofs.IPRA.InductTactics.subst_vecCons,
              LeanProofs.IPRA.InductTactics.subst_vecEmpty,
              LeanProofs.IPRA.InductTactics.vecFun_singleton,
              LeanProofs.ConciseIPRA.Fm.subst_subst,
              LeanProofs.ConciseIPRA.Syn.subst_subst,
              $userLs,*]))
          catch _ => pure ()
          if !(← getGoals).isEmpty then
            try evalTactic (← `(tactic| rfl)) catch _ => pure ()
        pure (← getGoals).isEmpty
      catch _ => pure false
      if closed then
        let res ← instantiateMVars m
        setGoals origGoals
        return res
      restoreState st
      throwError "ipra_induct: could not discharge instantiation equality `{← instantiateMVars eqTy}` (try adding `subst_*` lemmas to `using [...]`)"
    catch e =>
      restoreState st
      throw e

def runAutoInduct (bounded : Bool) (nTerm : Term) (qfTerm? : Option Term)
    (userLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) : TacticM Unit := do
  let goal ← getMainGoal
  let (n, Γ, goalFm) ← parsePrfGoal goal
  let ptmN := mkApp (mkConst ``LeanProofs.ConciseIPRA.PTm) n
  let targetN ← goal.withContext (elabTermEnsuringType nTerm ptmN)
  let (P, found) ← goal.withContext do
    let n1 ← mkAdd1 n
    let var0 ← mkVar0 n1
    abstractFm n n1 targetN var0 goalFm
  if !found then
    throwError "ipra_induct: target term `{targetN}` does not occur in goal `{goalFm}`"
  let qfExpr ← match qfTerm? with
    | some t =>
      let qfTy ← goal.withContext do
        mkAppOptM ``LeanProofs.ConciseIPRA.Fm.QF #[some (mkConst ``LeanProofs.ConciseIPRA.PTm), none, some P]
      goal.withContext (elabTermEnsuringType t qfTy)
    | none => proveQFMVar goal P userLs
  let heqExpr ← goal.withContext do
    let instN ← mkAppOptM ``LeanProofs.ConciseIPRA.Syn.inst
      #[some (mkConst ``LeanProofs.ConciseIPRA.PTm), none, some n, some targetN]
    let pInstN ← mkAppM ``LeanProofs.ConciseIPRA.Fm.subst #[P, instN]
    let heqTy ← mkEq pInstN goalFm
    proveInstEqMVar goal heqTy userLs
  let indThm := if bounded then ``LeanProofs.IPRA.qfIndUpTo_of_eq else ``LeanProofs.IPRA.qfInd_of_eq
  let rest ← getGoals
  let newGoals ← goal.withContext do
    let refineTerm ← mkAppOptM indThm #[some n, some Γ, some targetN, some P, some qfExpr, some goalFm, some heqExpr]
    goal.apply refineTerm
  if newGoals.length != 2 then
    throwError "ipra_induct: unexpected number of induction subgoals ({newGoals.length})"
  let baseGoal := newGoals[0]!
  let stepGoal := newGoals[1]!
  let simpGoals (g : MVarId) : TacticM (List MVarId) := do
    setGoals [g]
    withOptions (fun o => o.setBool `linter.unusedSimpArgs false) do
      evalTactic (← `(tactic| simp (config := { failIfUnchanged := false }) [
        LeanProofs.ConciseIPRA.Syn.inst_zero,
        LeanProofs.ConciseIPRA.Syn.subst_inst_shift,
        LeanProofs.ConciseIPRA.Syn.repl_zero,
        LeanProofs.IPRA.subst_repl_shift,
        LeanProofs.IPRA.InductTactics.ztShift_subst_inst,
        LeanProofs.IPRA.InductTactics.ztShift_subst_repl,
        LeanProofs.IPRA.InductTactics.fmShift_subst_inst,
        LeanProofs.IPRA.InductTactics.fmShift_subst_repl,
        LeanProofs.IPRA.InductTactics.subst_vecCons,
        LeanProofs.IPRA.InductTactics.subst_vecEmpty,
        LeanProofs.IPRA.InductTactics.vecFun_singleton,
        LeanProofs.ConciseIPRA.Fm.subst_subst,
        LeanProofs.ConciseIPRA.Syn.subst_subst,
        $userLs,*]))
    getGoals
  let baseAfter ← simpGoals baseGoal
  let stepAfter ← simpGoals stepGoal
  setGoals (baseAfter ++ stepAfter ++ rest.drop 1)

end LeanProofs.IPRA.InductTactics

/-! ## User-Facing Tactics -/

/-- `ipra_induct N (hQF)? (using [l₁, …])?`: automatically abstract `N` into `var 0` of a
quantifier-free template `P : Fm PTm (n + 1)` and apply unbounded quantifier-free induction
(`qfInd_of_eq`), leaving simplified base and step subgoals. -/
syntax "ipra_induct " term:max (" (" term ")")? (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

/-- `ipra_induct_upto N (hQF)? (using [l₁, …])?`: bounded counterpart to `ipra_induct`
via `qfIndUpTo_of_eq`. -/
syntax "ipra_induct_upto " term:max (" (" term ")")? (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

open Lean Elab Tactic in
elab_rules : tactic
  | `(tactic| ipra_induct $n $[($qf)]? $[using [$ls,*]]?) =>
    let extra := match ls with | some ls => ls.getElems | none => #[]
    LeanProofs.IPRA.InductTactics.runAutoInduct false n qf extra
  | `(tactic| ipra_induct_upto $n $[($qf)]? $[using [$ls,*]]?) =>
    let extra := match ls with | some ls => ls.getElems | none => #[]
    LeanProofs.IPRA.InductTactics.runAutoInduct true n qf extra

/-- `ipra_sum_congr ([hi])? (with [c₁, …])? (using [l₁, …])?`: apply `sum_congr_bounded`
and enter the bounded pointwise equality goal with `ipra_enter`. -/
syntax "ipra_sum_congr" (" [" ident "]")? (" with " "[" ipraCarry,* "]")?
  (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

macro_rules
  | `(tactic| ipra_sum_congr $[[$h]]? $[with [$cs,*]]? $[using [$ls,*]]?) =>
    let hId := h.getD (Lean.mkIdent `_i)
    `(tactic| (refine LeanProofs.IPRA.sum_congr_bounded _ _ _ _ _ ?_
               ipra_enter [$hId] $[with [$cs,*]]? $[using [$ls,*]]?))

/-- `ipra_sum_zero ([hi])? (with [c₁, …])? (using [l₁, …])?`: apply `sum_zero_of_bounded`
and enter the bounded pointwise vanishing goal with `ipra_enter`. -/
syntax "ipra_sum_zero" (" [" ident "]")? (" with " "[" ipraCarry,* "]")?
  (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

macro_rules
  | `(tactic| ipra_sum_zero $[[$h]]? $[with [$cs,*]]? $[using [$ls,*]]?) =>
    let hId := h.getD (Lean.mkIdent `_i)
    `(tactic| (refine LeanProofs.IPRA.sum_zero_of_bounded _ _ _ ?_
               ipra_enter [$hId] $[with [$cs,*]]? $[using [$ls,*]]?))

/-- `ipra_prod_congr ([hi])? (with [c₁, …])? (using [l₁, …])?`: apply `prod_congr_bounded`
and enter the bounded pointwise equality goal with `ipra_enter`. -/
syntax "ipra_prod_congr" (" [" ident "]")? (" with " "[" ipraCarry,* "]")?
  (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

macro_rules
  | `(tactic| ipra_prod_congr $[[$h]]? $[with [$cs,*]]? $[using [$ls,*]]?) =>
    let hId := h.getD (Lean.mkIdent `_i)
    `(tactic| (refine LeanProofs.IPRA.prod_congr_bounded _ _ _ _ _ ?_
               ipra_enter [$hId] $[with [$cs,*]]? $[using [$ls,*]]?))

/-- `ipra_sum_le ([hi])? (with [c₁, …])? (using [l₁, …])?`: apply `sum_le_params`
and enter the bounded pointwise inequality goal with `ipra_enter`. -/
syntax "ipra_sum_le" (" [" ident "]")? (" with " "[" ipraCarry,* "]")?
  (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

macro_rules
  | `(tactic| ipra_sum_le $[[$h]]? $[with [$cs,*]]? $[using [$ls,*]]?) =>
    let hId := h.getD (Lean.mkIdent `_i)
    `(tactic| (refine LeanProofs.IPRA.sum_le_params _ _ _ _ _ ?_
               ipra_enter [$hId] $[with [$cs,*]]? $[using [$ls,*]]?))

/-- `ipra_cases disj as [h₁, h₂] (with [c₁, …])? (using [l₁, …])?`: split a disjunction
via `Prf.orE` and enter both branches via `ipra_branch`. -/
syntax "ipra_cases " term " as " "[" ident ", " ident "]" (" with " "[" ipraCarry,* "]")?
  (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

/-- `ipra_cases disj as h (with [c₁, …])? (using [l₁, …])?`: same with shared branch name `h`. -/
syntax "ipra_cases " term " as " ident (" with " "[" ipraCarry,* "]")?
  (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

open Lean Elab Tactic in
elab_rules : tactic
  | `(tactic| ipra_cases $disj as [$h1, $h2] $[with [$cs,*]]? $[using [$ls,*]]?) => do
    evalTactic (← `(tactic| refine LeanProofs.ConciseIPRA.Prf.orE $disj ?_ ?_))
    let g1 :: g2 :: rest ← getGoals | throwError "ipra_cases: expected two branch goals"
    setGoals [g1]
    evalTactic (← `(tactic| ipra_branch $h1 $[with [$cs,*]]? $[using [$ls,*]]?))
    let gs1 ← getGoals
    setGoals [g2]
    evalTactic (← `(tactic| ipra_branch $h2 $[with [$cs,*]]? $[using [$ls,*]]?))
    let gs2 ← getGoals
    setGoals (gs1 ++ gs2 ++ rest)
  | `(tactic| ipra_cases $disj as $h $[with [$cs,*]]? $[using [$ls,*]]?) => do
    evalTactic (← `(tactic| ipra_cases $disj as [$h, $h] $[with [$cs,*]]? $[using [$ls,*]]?))

/-- `ipra_elims h at [t₁, …] (with [p₁, …])? (using [l₁, …])?`: instantiate one or more
leading `.all` binders at `[t₁, …]` and discharge `.imp` premises `[p₁, …]`. -/
syntax "ipra_elims " term " at " "[" term,* "]" (" with " "[" term,* "]")?
  (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

open Lean Elab Tactic in
elab_rules : tactic
  | `(tactic| ipra_elims $h at [$ts,*] $[with [$ps,*]]? $[using [$ls,*]]?) => do
    let tsArr := ts.getElems
    if tsArr.isEmpty then
      throwError "ipra_elims: expected at least one term in `at [...]`"
    let mut allTm : Term := h
    for t in tsArr do
      allTm ← `(term| LeanProofs.ConciseIPRA.Prf.allE $t $allTm)
    let extra : Array (TSyntax ``Lean.Parser.Tactic.simpLemma) := match ls with
      | some ls => ls.getElems
      | none => #[]
    let runSimpa : TacticM Unit :=
      withOptions (fun o => o.setBool `linter.unusedSimpArgs false) do
        evalTactic (← `(tactic| simpa [
          LeanProofs.ConciseIPRA.Fm.subst_subst,
          LeanProofs.ConciseIPRA.Syn.subst_subst,
          LeanProofs.ConciseIPRA.Fm.subst_shift,
          LeanProofs.ConciseIPRA.Syn.subst_shift,
          LeanProofs.ConciseIPRA.Syn.up_succ,
          LeanProofs.ConciseIPRA.Syn.inst_zero,
          LeanProofs.ConciseIPRA.Syn.subst_inst_shift,
          $extra,*] using $allTm))
    match ps with
    | none => runSimpa
    | some ps =>
      let elems := ps.getElems
      if elems.isEmpty then
        runSimpa
      else
        let mut acc : Term ← `(term| ?_)
        for p in elems do
          acc ← `(term| LeanProofs.ConciseIPRA.Prf.impE $acc $p)
        evalTactic (← `(tactic| refine $acc))
        let g :: _ ← getGoals | throwError "ipra_elims: expected subgoal after `refine`"
        let orig ← getGoals
        setGoals [g]
        runSimpa
        let rem ← getGoals
        setGoals (rem ++ orig.drop 1)

/-- Pattern for `ipra_obtain`: identifier, `_` wildcard, or nested tuple `⟨p₁, p₂, …⟩`. -/
declare_syntax_cat ipraObtainPat
syntax ident : ipraObtainPat
syntax "_" : ipraObtainPat
syntax "⟨" ipraObtainPat,+ "⟩" : ipraObtainPat

/-- `ipra_obtain pat := h (with [c₁, …])? (using [l₁, …])?`:
destructure nested conjunctions `⋏` via `Prf.andE₁`/`Prf.andE₂` or unpack an existential
`Fm.ex φ` via `exE_of_all` + `ipra_enter` (optionally also destructuring `φ`). -/
syntax "ipra_obtain " ipraObtainPat " := " term (" with " "[" ipraCarry,* "]")?
  (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

section ObtainTactic

open Lean Elab Tactic Meta

private inductive ObtainPat where
  | wild
  | ident (stx : Ident)
  | tuple (elems : Array ObtainPat)

private instance : Inhabited ObtainPat := ⟨.wild⟩

private partial def parseObtainPat : TSyntax `ipraObtainPat → TacticM ObtainPat
  | `(ipraObtainPat| _) => return .wild
  | `(ipraObtainPat| $id:ident) => return .ident id
  | `(ipraObtainPat| ⟨$ps,*⟩) => return .tuple (← ps.getElems.mapM parseObtainPat)
  | _ => throwUnsupportedSyntax

private def checkPrfFormula (label : MessageData) (e : Expr) : MetaM Expr := do
  let ty ← instantiateMVars (← whnfR (← inferType e))
  match ty.getAppFn.constName?, ty.getAppArgs with
  | some ``LeanProofs.ConciseIPRA.Prf, #[_, _, ax, _, _, φ] =>
    unless ← withNewMCtxDepth (isDefEq ax (mkConst ``LeanProofs.ConciseIPRA.PRAAx)) do
      throwError "{label} has theory `{ax}`, expected `PRAAx`"
    return φ
  | _, _ =>
    throwError "{label} is not an object-language derivation (`Prf`), got `{ty}`"

private partial def destructureAnd (goal : MVarId) (pat : ObtainPat) (curExpr : Expr) :
    TacticM MVarId := do
  match pat with
  | .wild => return goal
  | .ident id =>
    goal.withContext do
      let ty ← instantiateMVars (← inferType curExpr)
      let g1 ← goal.assert id.getId ty curExpr
      let (_, g2) ← g1.intro1P
      return g2
  | .tuple elems =>
    if elems.size == 0 then
      return goal
    else if elems.size == 1 then
      destructureAnd goal elems[0]! curExpr
    else
      let φ ← goal.withContext (checkPrfFormula m!"conjunction" curExpr)
      let φHead ← goal.withContext (whnf φ)
      unless φHead.isAppOfArity ``LeanProofs.ConciseIPRA.Fm.and 4 do
        throwError "ipra_obtain: expected a conjunction `⋏`, got `{φ}`"
      let (e1, e2) ← goal.withContext do
        let e1 ← mkAppM ``LeanProofs.ConciseIPRA.Prf.andE₁ #[curExpr]
        let e2 ← mkAppM ``LeanProofs.ConciseIPRA.Prf.andE₂ #[curExpr]
        pure (e1, e2)
      let gLeft ← destructureAnd goal elems[0]! e1
      let restPat := if elems.size == 2 then elems[1]! else .tuple (elems.extract 1 elems.size)
      destructureAnd gLeft restPat e2

elab_rules : tactic
  | `(tactic| ipra_obtain $patStx := $hStx $[with [$cs,*]]? $[using [$ls,*]]?) => do
    let pat ← parseObtainPat patStx
    let mainGoal :: rest ← getGoals | throwNoGoalsToBeSolved
    let (hExpr, φ) ← mainGoal.withContext do
      let hExpr ← elabTerm hStx none
      let φ ← checkPrfFormula m!"source `{hStx}`" hExpr
      pure (hExpr, φ)
    let φHead ← mainGoal.withContext (whnf φ)
    if φHead.isAppOfArity ``LeanProofs.ConciseIPRA.Fm.ex 3 then
      evalTactic (← `(tactic| refine LeanProofs.IPRA.InductTactics.exE_of_all $hStx ?_))
      match pat with
      | .ident id | .tuple #[.ident id] =>
        evalTactic (← `(tactic| ipra_enter [$id] $[with [$cs,*]]? $[using [$ls,*]]?))
      | .wild | .tuple #[.wild] =>
        let hWild := mkIdent `_h
        evalTactic (← `(tactic| ipra_enter [$hWild] $[with [$cs,*]]? $[using [$ls,*]]?))
      | _ =>
        let destPat := match pat with
          | .tuple #[inner] => inner
          | _ => pat
        let bodyId := mkIdent `_ipra_ex_body
        evalTactic (← `(tactic| ipra_enter [$bodyId] $[with [$cs,*]]? $[using [$ls,*]]?))
        let g :: rem ← getGoals | return
        let ldecl ← g.withContext (getLocalDeclFromUserName `_ipra_ex_body)
        let g2 ← destructureAnd g destPat ldecl.toExpr
        let g3 ← g2.tryClear ldecl.fvarId
        setGoals (g3 :: rem)
    else
      if cs.isSome then
        throwError "ipra_obtain: `with [...]` is only used when unpacking an existential `Fm.ex`"
      if hExpr.isFVar then
        let g2 ← destructureAnd mainGoal pat hExpr
        setGoals (g2 :: rest)
      else
        let tmpId ← mkFreshUserName `_ipra_obtain_tmp
        let hTy ← mainGoal.withContext (instantiateMVars (← inferType hExpr))
        let g1 ← mainGoal.assert tmpId hTy hExpr
        let (tmpFVar, g2) ← g1.intro1P
        let g3 ← destructureAnd g2 pat (mkFVar tmpFVar)
        let g4 ← g3.tryClear tmpFVar
        setGoals (g4 :: rest)

end ObtainTactic
