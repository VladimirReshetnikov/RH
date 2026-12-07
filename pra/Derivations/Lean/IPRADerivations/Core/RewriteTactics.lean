import Lean.Meta.Tactic.Unfold
import IPRADerivations.Core.CongruenceTactic
import IPRADerivations.Core.LinearCombination
import IPRADerivations.Core.Definitions

/-!
# Template-free rewriting, transport, and congruence tactics

This leaf module introduces zero-fan-out equality-rewriting and congruence
tactics built on top of `eqSubstPairs_of_eq`, `eqCongrPairs`, and `ipra_lc`:

* `subst_vecCons`, `subst_vecEmpty`, `eqCongrPairs_of_eq`: vector-literal
  substitution helpers and equality-normalized term congruence;
* `ipra_transport raw (with [e₁, …])? (using [l₁, …])?`: structurally diffs
  `raw`'s formula against the goal, reuses unchanged slots via `.eqRefl`,
  matches supplied equations (including quantified rules and `.eqSymm`),
  closes algebraic gaps with `ipra_lc`, and leaves any remaining differing
  `PTm` slots as subgoals;
* `ipra_rw [rule₁, …] (at h)? (using [l₁, …])?`, `ipra_rw!`, `ipra_rw*`, and
  `ipra_rw!*`: rewrite object equalities (`e` forward, `← e` / `<- e`
  backward, including universally quantified rules) once or to fixpoint with
  cycle detection in the goal or a local derivation `h`, auto-closing
  reflexive equality goals (`ipra_rw!` and `ipra_rw!*` also try `ipra_lc`);
* `ipra_congr! (with [e₁, …])? (using [l₁, …])?`: template-free term
  congruence that splits matching heads, closes unchanged/supplied/`ipra_lc`
  children, and emits differing children as subgoals.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs true
set_option linter.unusedVariables true

namespace LeanProofs.IPRA.RewriteTactics

open LeanProofs.ConciseIPRA
open Syn
open scoped Fm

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

/-- Term congruence in all variables with explicit left- and right-hand side equalities. -/
theorem eqCongrPairs_of_eq {n k : ℕ} {Γ : List (Fm PTm n)} (t : PTm k) (v : Fin k → EqPair Γ)
    {lhs rhs : PTm n}
    (hl : Syn.subst (fun i => (v i).lhs) t = lhs)
    (hr : Syn.subst (fun i => (v i).rhs) t = rhs) :
    Γ ⊢[PRAAx] lhs ≐ rhs :=
  hl ▸ hr ▸ eqCongrPairs t v

/-- Push substitution into `ZT.mk`. -/
theorem subst_ztMk {n m : ℕ} (σ : Fin n → PTm m) (p q : PTm n) :
    (ZT.mk p q).subst σ = ZT.mk (Syn.subst σ p) (Syn.subst σ q) := rfl

end LeanProofs.IPRA.RewriteTactics

/-! ## MetaM Template Synthesis and Rewriting Engine -/

namespace LeanProofs.IPRA.RewriteTactics

open Lean Elab Tactic Meta

inductive ArityKind where
  | tm | zt | fm | other
  deriving BEq

mutual

inductive Tmpl where
  | slot (idx : Nat)
  | bvar (idx : Nat)
  | all (body : Tmpl)
  | ex (body : Tmpl)
  | app (fn : Name) (args : Array TmplArg)
  | vecCons (hd tl : Tmpl)
  | vecEmpty

inductive TmplArg where
  | infer
  | arity
  | tyTm
  | tyZt
  | tyFm
  | fixed (e : Expr)
  | sub (t : Tmpl)

end

def isClosedPTmConst (e : Expr) : Bool :=
  match e.getAppFn.constName? with
  | some ``LeanProofs.ConciseIPRA.PTm.zero => true
  | some ``LeanProofs.IPRA.PTm.num => true
  | some c => c == `LeanProofs.IPRA.one || c == `LeanProofs.IPRA.two
  | none => false

private def isRingOp (fn : Name) : Bool :=
  fn == ``HAdd.hAdd || fn == ``HMul.hMul || fn == ``Add.add || fn == ``Mul.mul ||
  fn == ``LeanProofs.ConciseIPRA.PTm.succ ||
  fn == `LeanProofs.IPRA.PTm.add || fn == `LeanProofs.IPRA.PTm.mul

def isOpaqueSyntaxHead (fn : Name) : Bool :=
  fn == ``LeanProofs.ConciseIPRA.Fm.all || fn == ``LeanProofs.ConciseIPRA.Fm.ex ||
  fn == ``LeanProofs.ConciseIPRA.Syn.var || fn == ``LeanProofs.ConciseIPRA.Syn.subst ||
  fn == ``LeanProofs.ConciseIPRA.Fm.subst || fn == ``LeanProofs.ConciseIPRA.Syn.shift ||
  fn == ``LeanProofs.ConciseIPRA.Fm.shift || fn == ``LeanProofs.IPRA.ZT.subst

def exprHasUnsafeNum (e : Expr) : Bool :=
  Option.isSome <| Expr.find? (fun sub =>
    if sub.isAppOfArity ``LeanProofs.IPRA.PTm.num 2 then
      match sub.getAppArgs[1]!.nat? with
      | some v => v >= 16
      | none => true
    else
      false) e

def isDefEqSafe (a b : Expr) : MetaM Bool := do
  if a == b then return true
  let a ← if a.hasExprMVar then instantiateMVars a else pure a
  let b ← if b.hasExprMVar then instantiateMVars b else pure b
  if a == b then return true
  if exprHasUnsafeNum a || exprHasUnsafeNum b then
    withTransparency .reducible (isDefEq a b)
  else
    isDefEq a b

def classifyExprType (n ty : Expr) : MetaM ArityKind := do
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

def classifyTypeArg (n arg : Expr) : MetaM (Option ArityKind) := do
  let ty ← whnfR (← inferType arg)
  if !ty.isSort then return none
  let k ← classifyExprType n arg
  if k == .other then return none else return some k

def isPTmVecLiteral (n e : Expr) : MetaM Bool := do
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

def findArityParam? (params : Array Expr) (body : Expr) : MetaM (Option FVarId) := do
  let bodyW ← whnfR body
  let candidate? : Option Expr := match bodyW.getAppFn.constName?, bodyW.getAppArgs with
    | some ``LeanProofs.ConciseIPRA.PTm, #[p] => some p
    | some ``LeanProofs.IPRA.ZT, #[p] => some p
    | some ``LeanProofs.ConciseIPRA.Fm, args => args.back?
    | _, _ => none
  match candidate? with
  | some p =>
    if p.isFVar && params.any (·.fvarId! == p.fvarId!) then
      return some p.fvarId!
    else
      return none
  | none => return none

def hasAnyFVar (set : FVarIdSet) (e : Expr) : Bool :=
  e.hasAnyFVar (set.contains ·)

def mkAddN (e : Expr) : Nat → MetaM Expr
  | 0 => pure e
  | d + 1 => do
    let inner ← mkAddN e d
    mkAppM ``HAdd.hAdd #[inner, mkNatLit 1]

def mkBVarFin (nBase : Expr) (depth j : Nat) : MetaM Expr := do
  let effN ← mkAddN nBase depth
  let finTy := mkApp (mkConst ``Fin) effN
  mkAppOptM ``OfNat.ofNat #[some finTy, some (mkRawNatLit j), none]

partial def materialize (k : Nat) (t : Tmpl) (depth : Nat := 0) : MetaM Expr := do
  let effK ← mkAddN (mkNatLit k) depth
  let ptmK := mkApp (mkConst ``LeanProofs.ConciseIPRA.PTm) effK
  let ztK := mkApp (mkConst ``LeanProofs.IPRA.ZT) effK
  let fmK := mkApp2 (mkConst ``LeanProofs.ConciseIPRA.Fm) (mkConst ``LeanProofs.ConciseIPRA.PTm) effK
  match t with
  | .slot idx =>
    let finTy := mkApp (mkConst ``Fin) effK
    let jFin ← mkAppOptM ``OfNat.ofNat #[some finTy, some (mkRawNatLit idx), none]
    mkAppOptM ``LeanProofs.ConciseIPRA.Syn.var
      #[some (mkConst ``LeanProofs.ConciseIPRA.PTm), none, some effK, some jFin]
  | .bvar idx =>
    let jFin ← mkBVarFin (mkNatLit k) depth idx
    mkAppOptM ``LeanProofs.ConciseIPRA.Syn.var
      #[some (mkConst ``LeanProofs.ConciseIPRA.PTm), none, some effK, some jFin]
  | .all body =>
    let bE ← materialize k body (depth + 1)
    mkAppOptM ``LeanProofs.ConciseIPRA.Fm.all
      #[some (mkConst ``LeanProofs.ConciseIPRA.PTm), some effK, some bE]
  | .ex body =>
    let bE ← materialize k body (depth + 1)
    mkAppOptM ``LeanProofs.ConciseIPRA.Fm.ex
      #[some (mkConst ``LeanProofs.ConciseIPRA.PTm), some effK, some bE]
  | .vecEmpty =>
    mkAppOptM ``Matrix.vecEmpty #[some ptmK]
  | .vecCons hd tl =>
    let hdE ← materialize k hd depth
    let tlE ← materialize k tl depth
    mkAppM ``Matrix.vecCons #[hdE, tlE]
  | .app fn specs =>
    let optArgs ← specs.mapM fun
      | .infer => pure none
      | .arity => pure (some effK)
      | .tyTm => pure (some ptmK)
      | .tyZt => pure (some ztK)
      | .tyFm => pure (some fmK)
      | .fixed e => pure (some e)
      | .sub inner => do pure (some (← materialize k inner depth))
    mkAppOptM fn optArgs

def parsePrfGoal (goal : MVarId) : MetaM (Expr × Expr × Expr × Expr) :=
  goal.withContext do
    let ty ← instantiateMVars (← whnfR (← goal.getType))
    match ty.getAppFn.constName?, ty.getAppArgs with
    | some ``LeanProofs.ConciseIPRA.Prf, #[_, _, ax, n, Γ, φ] =>
      unless ← withNewMCtxDepth (isDefEq ax (mkConst ``LeanProofs.ConciseIPRA.PRAAx)) do
        throwError "expected a `PRAAx` derivation goal, got theory `{ax}`"
      return (ax, n, Γ, φ)
    | _, _ =>
      throwError "expected a `Prf` goal, got `{ty}`"

def checkPrfExpr (label : MessageData) (e n Γ : Expr) : MetaM Expr := do
  let ty ← instantiateMVars (← whnfR (← inferType e))
  match ty.getAppFn.constName?, ty.getAppArgs with
  | some ``LeanProofs.ConciseIPRA.Prf, #[_, _, ax', n', Γ', φ] =>
    unless ← isDefEq ax' (mkConst ``LeanProofs.ConciseIPRA.PRAAx) do
      throwError "{label} has theory `{ax'}`, expected `PRAAx`"
    unless ← isDefEq n' n do
      throwError "{label} has variable arity `{n'}`, expected `{n}`"
    unless ← isDefEqSafe Γ' Γ do
      throwError "{label} has context `{Γ'}`, expected `{Γ}`"
    return φ
  | _, _ =>
    throwError "{label} is not an object-language derivation (`Prf`), got `{ty}`"

def parseEqFormula (label : MessageData) (φ : Expr) : MetaM (Expr × Expr) := do
  let φW ← whnfR φ
  match φW.getAppFn.constName?, φW.getAppArgs with
  | some ``LeanProofs.ConciseIPRA.Fm.eq, #[_, _, lhs, rhs] =>
    return (lhs, rhs)
  | _, _ =>
    throwError "{label} is not an object equality `s ≐ t`, got `{φ}`"

def instantiatePrfRule (label : MessageData) (e : Expr) (maxBinders : Nat := 32) :
    MetaM (Expr × Array MVarId) := do
  let mut cur := e
  let mut instMVars : Array MVarId := #[]
  for _ in [:maxBinders] do
    let ty ← instantiateMVars (← inferType cur)
    if ty.isAppOfArity ``LeanProofs.ConciseIPRA.Prf 6 then
      return (cur, instMVars)
    let tyW ← whnfR ty
    if tyW.isAppOfArity ``LeanProofs.ConciseIPRA.Prf 6 then
      return (cur, instMVars)
    match tyW with
    | .forallE name dom _ bi =>
      if bi.isInstImplicit then
        let m ← mkFreshExprMVar (some dom) .synthetic name
        instMVars := instMVars.push m.mvarId!
        cur := mkApp cur m
      else
        let domW ← whnfR dom
        if domW.isAppOfArity ``LeanProofs.ConciseIPRA.Prf 6 then
          throwError "{label} requires explicit derivation argument `{name} : {← instantiateMVars dom}`"
        if ← isProp domW then
          throwError "{label} requires explicit proof argument `{name} : {← instantiateMVars dom}`"
        let m ← mkFreshExprMVar (some dom) .natural name
        cur := mkApp cur m
    | _ => return (cur, instMVars)
  return (cur, instMVars)

def synthDeferredInsts (instMVars : Array MVarId) : MetaM Unit := do
  for mv in instMVars do
    unless ← mv.isAssigned do
      let ty ← instantiateMVars (← mv.getType)
      if let some inst ← synthInstance? ty then
        mv.assign inst

def mkEqPairVec (n Γ : Expr) (pairs : Array (Expr × Expr × Expr)) : MetaM Expr := do
  let eqPairTy := mkAppN (mkConst ``LeanProofs.IPRA.EqPair) #[n, Γ]
  let mut acc ← mkAppOptM ``Matrix.vecEmpty #[some eqPairTy]
  for (lhs, rhs, pf) in pairs.reverse do
    let item ← mkAppOptM ``LeanProofs.IPRA.EqPair.mk #[some n, some Γ, some lhs, some rhs, some pf]
    acc ← mkAppM ``Matrix.vecCons #[item, acc]
  return acc

def mkLhsRhsFns (k : Nat) (vecExpr : Expr) : MetaM (Expr × Expr) := do
  let finTy := mkApp (mkConst ``Fin) (mkNatLit k)
  let lhsFn ← withLocalDeclD `i finTy fun i => do
    let vi := mkApp vecExpr i
    let lhsProj ← mkAppM ``LeanProofs.IPRA.EqPair.lhs #[vi]
    mkLambdaFVars #[i] lhsProj
  let rhsFn ← withLocalDeclD `i finTy fun i => do
    let vi := mkApp vecExpr i
    let rhsProj ← mkAppM ``LeanProofs.IPRA.EqPair.rhs #[vi]
    mkLambdaFVars #[i] rhsProj
  return (lhsFn, rhsFn)

def unfoldLocalLetOnce? (e : Expr) : MetaM (Option Expr) := do
  if e.isFVar then
    if let some ldecl := (← getLCtx).find? e.fvarId! then
      if let some val := ldecl.value? then
        return some val
  return none

def tryCloseRing (goal : MVarId) (n Γ a b : Expr)
    (userLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) : TacticM (Option Expr) :=
  goal.withContext do
    let eqFm ← mkAppM ``LeanProofs.ConciseIPRA.Fm.eq #[a, b]
    let eqTy ← mkAppOptM ``LeanProofs.ConciseIPRA.Prf
      #[some (mkConst ``LeanProofs.ConciseIPRA.PTm), none, some (mkConst ``LeanProofs.ConciseIPRA.PRAAx),
        some n, some Γ, some eqFm]
    let st ← saveState
    let m ← mkFreshExprMVar eqTy
    let origGoals ← getGoals
    try
      setGoals [m.mvarId!]
      let okNoUser ← try
        evalTactic (← `(tactic| ipra_lc))
        pure (← getGoals).isEmpty
      catch _ =>
        pure false
      if okNoUser then
        let res ← instantiateMVars m
        if !res.hasMVar then
          setGoals origGoals
          return some res
      if !userLs.isEmpty then
        restoreState st
        let m2 ← mkFreshExprMVar eqTy
        setGoals [m2.mvarId!]
        let okUser ← try
          withOptions (fun o => o.setBool `linter.unusedSimpArgs false) do
            evalTactic (← `(tactic| ipra_lc [$userLs,*]))
          pure (← getGoals).isEmpty
        catch _ =>
          pure false
        if okUser then
          let res ← instantiateMVars m2
          if !res.hasMVar then
            setGoals origGoals
            return some res
      restoreState st
      return none
    catch _ =>
      restoreState st
      return none

private def isProtectedSubstHead (nm : Name) : Bool :=
  nm == ``LeanProofs.ConciseIPRA.PTm.zero ||
  nm == ``LeanProofs.ConciseIPRA.PTm.succ ||
  nm == ``LeanProofs.ConciseIPRA.PTm.app ||
  nm == ``LeanProofs.ConciseIPRA.Syn.var ||
  nm == ``LeanProofs.ConciseIPRA.Syn.subst ||
  nm == ``LeanProofs.ConciseIPRA.Syn.shift ||
  nm == ``LeanProofs.ConciseIPRA.Syn.inst ||
  nm == ``LeanProofs.ConciseIPRA.Syn.repl ||
  nm == ``LeanProofs.ConciseIPRA.Syn.up ||
  nm == ``LeanProofs.IPRA.PTm.num ||
  nm == ``LeanProofs.IPRA.PTm.pred ||
  nm == ``LeanProofs.IPRA.PTm.monus ||
  nm == `LeanProofs.IPRA.PTm.add ||
  nm == `LeanProofs.IPRA.PTm.mul ||
  nm == ``LeanProofs.IPRA.ap1 ||
  nm == ``LeanProofs.IPRA.ap2 ||
  nm == ``LeanProofs.ConciseIPRA.Fm.eq ||
  nm == ``LeanProofs.ConciseIPRA.Fm.and ||
  nm == ``LeanProofs.ConciseIPRA.Fm.or ||
  nm == ``LeanProofs.ConciseIPRA.Fm.imp ||
  nm == ``LeanProofs.ConciseIPRA.Fm.all ||
  nm == ``LeanProofs.ConciseIPRA.Fm.ex ||
  nm == ``LeanProofs.ConciseIPRA.Fm.bot ||
  nm == ``LeanProofs.ConciseIPRA.Fm.subst ||
  nm == ``LeanProofs.ConciseIPRA.Fm.shift ||
  nm == ``LeanProofs.IPRA.ZT.mk ||
  nm == ``LeanProofs.IPRA.ZT.pos ||
  nm == ``LeanProofs.IPRA.ZT.neg ||
  nm == ``LeanProofs.IPRA.ZT.subst ||
  nm == ``HAdd.hAdd ||
  nm == ``HMul.hMul ||
  nm == ``HSub.hSub ||
  nm == ``Neg.neg ||
  nm == ``Matrix.vecCons ||
  nm == ``Matrix.vecEmpty ||
  nm == ``OfNat.ofNat ||
  nm == ``Fin.succ ||
  nm == ``Fin.mk

private def tryAddStuckDef (env : Environment) (t : Expr) :
    StateT (NameSet × Array Name) MetaM Unit := do
  let t ← instantiateMVars t
  if let some fn := t.getAppFn.constName? then
    if !isProtectedSubstHead fn then
      if let some (.defnInfo _) := env.find? fn then
        if !(← Meta.isInstance fn) then
          let (seen, out) ← get
          if !seen.contains fn then
            set (seen.insert fn, out.push fn)

partial def collectStuckSubstDefs (e : Expr) : MetaM (Array Name) := do
  let env ← getEnv
  let rec scan (x : Expr) : StateT (NameSet × Array Name) MetaM Unit := do
    let x ← instantiateMVars x
    let fn := x.getAppFn.constName?
    let args := x.getAppArgs
    if fn == some ``LeanProofs.ConciseIPRA.Syn.subst && args.size >= 6 then
      tryAddStuckDef env args[5]!
    else if fn == some ``LeanProofs.ConciseIPRA.Fm.subst && args.size >= 6 then
      tryAddStuckDef env args[4]!
    else if fn == some ``LeanProofs.IPRA.ZT.subst && args.size >= 4 then
      tryAddStuckDef env args[3]!
    match x with
    | .app f a => scan f; scan a
    | .lam _ t b _ => scan t; scan b
    | .forallE _ t b _ => scan t; scan b
    | .letE _ t v b _ => scan t; scan v; scan b
    | .mdata _ b => scan b
    | .proj _ _ b => scan b
    | _ => pure ()
  let (_, (_, out)) ← (scan e).run ({}, #[])
  return out

def proveSubstEq (ctxGoal : MVarId) (eqTy : Expr) (errContext : MessageData)
    (userLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) : TacticM Expr :=
  ctxGoal.withContext do
    let st ← saveState
    let m ← mkFreshExprMVar eqTy
    let origGoals ← getGoals
    try
      setGoals [m.mvarId!]
      let okBase ← try
        withOptions (fun o => o.setBool `linter.unusedSimpArgs false) do
          try
            evalTactic (← `(tactic| simp only [
              Matrix.cons_val,
              LeanProofs.IPRA.RewriteTactics.subst_vecCons,
              LeanProofs.IPRA.RewriteTactics.subst_vecEmpty,
              LeanProofs.IPRA.RewriteTactics.vecFun_singleton,
              LeanProofs.IPRA.RewriteTactics.subst_ztMk,
              LeanProofs.ConciseIPRA.Syn.subst_var,
              LeanProofs.ConciseIPRA.PTm.subst_zero,
              LeanProofs.ConciseIPRA.PTm.subst_succ,
              LeanProofs.IPRA.PTm.subst_num,
              LeanProofs.IPRA.PTm.subst_pred,
              LeanProofs.IPRA.PTm.subst_monus,
              LeanProofs.IPRA.PTm.subst_add,
              LeanProofs.IPRA.PTm.subst_mul,
              LeanProofs.IPRA.subst_ap1,
              LeanProofs.IPRA.subst_ap2,
              LeanProofs.ConciseIPRA.Fm.subst_eq]))
          catch _ =>
            pure ()
          if !(← getGoals).isEmpty then
            try
              evalTactic (← `(tactic| simp [
                Matrix.cons_val,
                LeanProofs.IPRA.RewriteTactics.subst_vecCons,
                LeanProofs.IPRA.RewriteTactics.subst_vecEmpty,
                LeanProofs.IPRA.RewriteTactics.vecFun_singleton,
                LeanProofs.IPRA.RewriteTactics.subst_ztMk]))
            catch _ =>
              pure ()
          if !(← getGoals).isEmpty then
            try evalTactic (← `(tactic| rfl)) catch _ => pure ()
        pure (← getGoals).isEmpty
      catch _ =>
        pure false
      if okBase then
        let res ← instantiateMVars m
        setGoals origGoals
        return res
      if !userLs.isEmpty then
        restoreState st
        let m2 ← mkFreshExprMVar eqTy
        setGoals [m2.mvarId!]
        let okUser ← try
          withOptions (fun o => o.setBool `linter.unusedSimpArgs false) do
            try
              evalTactic (← `(tactic| simp [
                Matrix.cons_val,
                LeanProofs.IPRA.RewriteTactics.subst_vecCons,
                LeanProofs.IPRA.RewriteTactics.subst_vecEmpty,
                LeanProofs.IPRA.RewriteTactics.vecFun_singleton,
                LeanProofs.IPRA.RewriteTactics.subst_ztMk,
                $userLs,*]))
            catch _ =>
              pure ()
            if !(← getGoals).isEmpty then
              try evalTactic (← `(tactic| rfl)) catch _ => pure ()
          pure (← getGoals).isEmpty
        catch _ =>
          pure false
        if okUser then
          let res ← instantiateMVars m2
          setGoals origGoals
          return res
      let runAutoSimp : TacticM Unit := do
        if !(← getGoals).isEmpty then
          try
            if userLs.isEmpty then
              evalTactic (← `(tactic| simp [
                Matrix.cons_val,
                LeanProofs.IPRA.RewriteTactics.subst_vecCons,
                LeanProofs.IPRA.RewriteTactics.subst_vecEmpty,
                LeanProofs.IPRA.RewriteTactics.vecFun_singleton,
                LeanProofs.IPRA.RewriteTactics.subst_ztMk]))
            else
              evalTactic (← `(tactic| simp [
                Matrix.cons_val,
                LeanProofs.IPRA.RewriteTactics.subst_vecCons,
                LeanProofs.IPRA.RewriteTactics.subst_vecEmpty,
                LeanProofs.IPRA.RewriteTactics.vecFun_singleton,
                LeanProofs.IPRA.RewriteTactics.subst_ztMk,
                $userLs,*]))
          catch _ =>
            pure ()
        if !(← getGoals).isEmpty then
          try evalTactic (← `(tactic| rfl)) catch _ => pure ()
      restoreState st
      let m3 ← mkFreshExprMVar eqTy
      setGoals [m3.mvarId!]
      let okAuto ← try
        withOptions (fun o => o.setBool `linter.unusedSimpArgs false) do
          runAutoSimp
          for _ in [:4] do
            if (← getGoals).isEmpty then break
            let mut defs : Array Name := #[]
            let mut seen : NameSet := {}
            for g in ← getGoals do
              let ty ← instantiateMVars (← g.getType)
              for d in ← g.withContext (collectStuckSubstDefs ty) do
                if !seen.contains d then
                  seen := seen.insert d
                  defs := defs.push d
            if defs.isEmpty then break
            let mut unfolded := false
            let mut nextGs : Array MVarId := #[]
            for g in ← getGoals do
              let mut curG := g
              for d in defs do
                let (changed, curG') ← curG.withContext do
                  let tgt ← instantiateMVars (← curG.getType)
                  let res ← Lean.Meta.unfold tgt d
                  if res.expr != tgt then
                    let g' ← Lean.Meta.applySimpResultToTarget curG tgt res
                    pure (true, g')
                  else
                    pure (false, curG)
                if changed then
                  curG := curG'
                  unfolded := true
              nextGs := nextGs.push curG
            setGoals nextGs.toList
            if !unfolded then break
            runAutoSimp
        pure (← getGoals).isEmpty
      catch _ =>
        pure false
      if okAuto then
        let res ← instantiateMVars m3
        setGoals origGoals
        return res
      restoreState st
      throwError "{errContext}: could not discharge substitution equality `{← instantiateMVars eqTy}` (try adding `subst_*` lemmas or definitions to `using [...]`)"
    catch e =>
      restoreState st
      throw e

/-! ### Shared Struct / Slot Collector -/

private structure SlotEntry where
  lhs : Expr
  rhs : Expr
  pf  : Expr
  deriving Inhabited

private structure BuildState where
  slots     : Array SlotEntry := #[]
  unsolved  : Array MVarId := #[]
  withEqs   : Array (Expr × Expr × Expr × Array MVarId) := #[]
  n         : Expr
  Γ         : Expr
  goal      : MVarId
  userLs    : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)

private abbrev BuildM := StateRefT BuildState TacticM

private def findOrAddSlot (lhs rhs pf : Expr) (isHole : Option MVarId := none) : BuildM Nat := do
  let st ← get
  for i in [:st.slots.size] do
    let entry := st.slots[i]!
    if (← withNewMCtxDepth (isDefEqSafe lhs entry.lhs)) &&
       (← withNewMCtxDepth (isDefEqSafe rhs entry.rhs)) then
      return i
  let idx := st.slots.size
  set { st with
    slots := st.slots.push { lhs, rhs, pf }
    unsolved := match isHole with | some m => st.unsolved.push m | none => st.unsolved }
  return idx

private def tryMatchWithPair? (a b lhs rhs pf : Expr) (instMVars : Array MVarId)
    (symm : Bool := false) : MetaM (Option Expr) := do
  let mctxSt ← Meta.saveState
  let ok ← try
    let lhs0 ← instantiateMVars lhs
    let rhs0 ← instantiateMVars rhs
    if lhs0.isMVar && rhs0.isMVar then
      pure false
    else if ← isDefEqSafe a lhs then
      isDefEqSafe b rhs
    else
      pure false
  catch _ =>
    pure false
  if ok then
    synthDeferredInsts instMVars
    let pf' ← instantiateMVars pf
    mctxSt.restore
    if !pf'.hasExprMVar then
      if symm then
        return some (← mkAppM ``LeanProofs.ConciseIPRA.Prf.eqSymm #[pf'])
      else
        return some pf'
  else
    mctxSt.restore
  return none

private def matchWithEq? (a b : Expr) : BuildM (Option Expr) := do
  let st ← get
  for (lhs, rhs, pf, instMVars) in st.withEqs do
    if let some res ← tryMatchWithPair? a b lhs rhs pf instMVars false then
      return some res
    if let some res ← tryMatchWithPair? a b rhs lhs pf instMVars true then
      return some res
  return none

private def canMatchSide (e side : Expr) : MetaM Bool := do
  let side ← instantiateMVars side
  if side.isMVar then return false
  let st ← Meta.saveState
  let ok ← try isDefEqSafe e side catch _ => pure false
  st.restore
  return ok

private partial def hasWithSubterm (e : Expr) : BuildM Bool := do
  let st ← get
  if st.withEqs.isEmpty then return false
  let mut found := false
  for (lhs, rhs, _, _) in st.withEqs do
    if (← canMatchSide e lhs) || (← canMatchSide e rhs) then
      found := true
      break
  if found then return true
  if isOpaqueSyntaxHead (e.getAppFn.constName?.getD .anonymous) then return false
  for arg in e.getAppArgs do
    let k ← classifyExprType st.n (← inferType arg)
    if k == .tm || k == .zt || k == .fm then
      if ← hasWithSubterm arg then return true
    else if ← isPTmVecLiteral st.n arg then
      if ← hasWithSubterm arg then return true
  return false

private partial def diffVecLiteral (onTm : Expr → Expr → BuildM Tmpl) (v1 v2 : Expr) : BuildM (Option Tmpl) := do
  if v1.isAppOfArity ``Matrix.vecEmpty 1 && v2.isAppOfArity ``Matrix.vecEmpty 1 then
    return some .vecEmpty
  else if v1.isAppOfArity ``Matrix.vecCons 4 && v2.isAppOfArity ``Matrix.vecCons 4 then
    let a1 := v1.getAppArgs
    let a2 := v2.getAppArgs
    let hTmpl ← onTm a1[2]! a2[2]!
    let some tTmpl ← diffVecLiteral onTm a1[3]! a2[3]! | return none
    return some (.vecCons hTmpl tTmpl)
  else
    return none

private def classifyAppPair (e1 e2 : Expr)
    (onTm : Expr → Expr → BuildM Tmpl)
    (onZt : Expr → Expr → BuildM Tmpl)
    (onFm : Expr → Expr → BuildM Tmpl) : BuildM (Option (Name × Array TmplArg)) := do
  let st ← get
  let fn1 := e1.getAppFn
  let fn2 := e2.getAppFn
  let some fnName1 := fn1.constName? | return none
  let some fnName2 := fn2.constName? | return none
  if fnName1 != fnName2 then return none
  if isOpaqueSyntaxHead fnName1 then return none
  let args1 := e1.getAppArgs
  let args2 := e2.getAppArgs
  if args1.size != args2.size then return none
  if fnName1 == ``LeanProofs.IPRA.ZT.pos || fnName1 == ``LeanProofs.IPRA.ZT.neg then
    if let (some last1, some last2) := (args1.back?, args2.back?) then
      if last1.getAppFn.constName?.isNone || last2.getAppFn.constName?.isNone then
        return none
  let fnConst ← getConstInfo fnName1
  let fnTy := fnConst.instantiateTypeLevelParams fn1.constLevels!
  forallBoundedTelescope fnTy (some args1.size) fun params body => do
    if params.size != args1.size then return none
    let arityParam? ← findArityParam? params body
    let mut hasArityDep := arityParam?.isSome
    let mut depVars : FVarIdSet := {}
    if let some ap := arityParam? then
      depVars := depVars.insert ap
    let mut specs : Array TmplArg := #[]
    for i in [:args1.size] do
      let param := params[i]!
      let arg1 := args1[i]!
      let arg2 := args2[i]!
      let pDecl ← param.fvarId!.getDecl
      if some param.fvarId! == arityParam? then
        specs := specs.push .arity
      else if pDecl.binderInfo.isInstImplicit then
        depVars := depVars.insert param.fvarId!
        specs := specs.push .infer
      else if let some tyKind ← classifyTypeArg st.n arg1 then
        let some tyKind2 ← classifyTypeArg st.n arg2 | return none
        if tyKind != tyKind2 then return none
        depVars := depVars.insert param.fvarId!
        hasArityDep := true
        match tyKind with
        | .tm => specs := specs.push .tyTm
        | .zt => specs := specs.push .tyZt
        | .fm => specs := specs.push .tyFm
        | .other => return none
      else
        let argKind ← classifyExprType st.n (← inferType arg1)
        match argKind with
        | .tm =>
          depVars := depVars.insert param.fvarId!
          specs := specs.push (.sub (← onTm arg1 arg2))
        | .zt =>
          depVars := depVars.insert param.fvarId!
          specs := specs.push (.sub (← onZt arg1 arg2))
        | .fm =>
          depVars := depVars.insert param.fvarId!
          specs := specs.push (.sub (← onFm arg1 arg2))
        | .other =>
          let isVec1 ← isPTmVecLiteral st.n arg1
          let isVec2 ← isPTmVecLiteral st.n arg2
          if isVec1 && isVec2 then
            depVars := depVars.insert param.fvarId!
            let some vecTmpl ← diffVecLiteral onTm arg1 arg2 | return none
            specs := specs.push (.sub vecTmpl)
          else
            if hasAnyFVar depVars pDecl.type then return none
            unless ← withNewMCtxDepth (isDefEqSafe arg1 arg2) do return none
            specs := specs.push (.fixed arg1)
    unless hasArityDep do return none
    return some (fnName1, specs)

private def allocPTmHole (a b : Expr) : BuildM Nat := do
  let st ← get
  for i in [:st.slots.size] do
    let entry := st.slots[i]!
    if (← withNewMCtxDepth (isDefEqSafe a entry.lhs)) &&
       (← withNewMCtxDepth (isDefEqSafe b entry.rhs)) then
      return i
  let eqFm ← mkAppM ``LeanProofs.ConciseIPRA.Fm.eq #[a, b]
  let eqTy ← mkAppOptM ``LeanProofs.ConciseIPRA.Prf
    #[some (mkConst ``LeanProofs.ConciseIPRA.PTm), none, some (mkConst ``LeanProofs.ConciseIPRA.PRAAx),
      some st.n, some st.Γ, some eqFm]
  let hole ← st.goal.withContext (mkFreshExprMVar eqTy)
  findOrAddSlot a b hole (some hole.mvarId!)

private def allocPTmRefl (a : Expr) : BuildM Nat := do
  let st ← get
  let refl ← mkAppOptM ``LeanProofs.ConciseIPRA.Prf.eqRefl
    #[some (mkConst ``LeanProofs.ConciseIPRA.PTm), none, some (mkConst ``LeanProofs.ConciseIPRA.PRAAx),
      some st.n, some st.Γ, some a]
  findOrAddSlot a a refl

private def diffTmAtom (a b : Expr) : BuildM Tmpl := do
  let st ← get
  if ← withNewMCtxDepth (isDefEqSafe a b) then
    return .slot (← allocPTmRefl a)
  if let some pf ← matchWithEq? a b then
    return .slot (← findOrAddSlot a b pf)
  if let some ringPf ← liftM (tryCloseRing st.goal st.n st.Γ a b st.userLs) then
    return .slot (← findOrAddSlot a b ringPf)
  return .slot (← allocPTmHole a b)

private partial def extractFinNat? (e : Expr) : MetaM (Option Nat) := do
  let e ← instantiateMVars e
  if e.isAppOfArity ``OfNat.ofNat 3 then
    let lit ← whnf e.getAppArgs[1]!
    return lit.rawNatLit?
  else if e.isAppOfArity ``Fin.mk 3 then
    let lit ← whnf e.getAppArgs[1]!
    return lit.rawNatLit?
  else if e.isAppOfArity ``Fin.succ 2 then
    return (← extractFinNat? e.getAppArgs[1]!).map (· + 1)
  else if e.isAppOfArity ``Fin.castSucc 2 then
    extractFinNat? e.getAppArgs[1]!
  else
    let eW ← whnf e
    if eW.isAppOfArity ``Fin.mk 3 then
      let lit ← whnf eW.getAppArgs[1]!
      return lit.rawNatLit?
    return none

private partial def rearityClosedVec (onTm : Expr → MetaM (Option Tmpl)) (v : Expr) :
    MetaM (Option Tmpl) := do
  if v.isAppOfArity ``Matrix.vecEmpty 1 then
    return some .vecEmpty
  else if v.isAppOfArity ``Matrix.vecCons 4 then
    let a := v.getAppArgs
    let some ht ← onTm a[2]! | return none
    let some tt ← rearityClosedVec onTm a[3]! | return none
    return some (.vecCons ht tt)
  else
    return none

private def rearityClosedApp (nBase nEff : Expr) (e : Expr)
    (onTm : Expr → MetaM (Option Tmpl))
    (onZt : Expr → MetaM (Option Tmpl))
    (onFm : Expr → MetaM (Option Tmpl)) : MetaM (Option (Name × Array TmplArg)) := do
  let fn := e.getAppFn
  let some fnName := fn.constName? | return none
  if isOpaqueSyntaxHead fnName then return none
  let args := e.getAppArgs
  if fnName == ``LeanProofs.IPRA.ZT.pos || fnName == ``LeanProofs.IPRA.ZT.neg then
    if let some last := args.back? then
      if last.getAppFn.constName?.isNone then
        return none
  let fnConst ← getConstInfo fnName
  let fnTy := fnConst.instantiateTypeLevelParams fn.constLevels!
  forallBoundedTelescope fnTy (some args.size) fun params body => do
    if params.size != args.size then return none
    let arityParam? ← findArityParam? params body
    let mut depVars : FVarIdSet := {}
    if let some ap := arityParam? then
      depVars := depVars.insert ap
    let mut specs : Array TmplArg := #[]
    for i in [:args.size] do
      let param := params[i]!
      let arg := args[i]!
      let pDecl ← param.fvarId!.getDecl
      if some param.fvarId! == arityParam? then
        specs := specs.push .arity
      else if pDecl.binderInfo.isInstImplicit then
        depVars := depVars.insert param.fvarId!
        specs := specs.push .infer
      else if let some tyKind ← classifyTypeArg nEff arg then
        depVars := depVars.insert param.fvarId!
        match tyKind with
        | .tm => specs := specs.push .tyTm
        | .zt => specs := specs.push .tyZt
        | .fm => specs := specs.push .tyFm
        | .other => return none
      else
        let argTy ← inferType arg
        let argKind ← classifyExprType nEff argTy
        match argKind with
        | .tm =>
          depVars := depVars.insert param.fvarId!
          let some t ← onTm arg | return none
          specs := specs.push (.sub t)
        | .zt =>
          depVars := depVars.insert param.fvarId!
          let some t ← onZt arg | return none
          specs := specs.push (.sub t)
        | .fm =>
          depVars := depVars.insert param.fvarId!
          let some t ← onFm arg | return none
          specs := specs.push (.sub t)
        | .other =>
          if ← isPTmVecLiteral nEff arg then
            depVars := depVars.insert param.fvarId!
            let some vt ← rearityClosedVec onTm arg | return none
            specs := specs.push (.sub vt)
          else
            if hasAnyFVar depVars pDecl.type then return none
            if nBase.isFVar && (arg.containsFVar nBase.fvarId! || argTy.containsFVar nBase.fvarId!) then
              return none
            specs := specs.push (.fixed arg)
    return some (fnName, specs)

mutual

private partial def rearityClosedTm (nBase nEff : Expr) (depth : Nat) (e : Expr) :
    MetaM (Option Tmpl) := do
  if e.isAppOfArity ``LeanProofs.ConciseIPRA.Syn.var 4 then
    if let some idx ← extractFinNat? e.getAppArgs[3]! then
      if idx < depth then
        return some (.bvar idx)
    return none
  if let some (fn, specs) ← rearityClosedApp nBase nEff e
      (rearityClosedTm nBase nEff depth)
      (rearityClosedZt nBase nEff depth)
      (rearityClosedFm nBase nEff depth) then
    return some (.app fn specs)
  return none

private partial def rearityClosedZt (nBase nEff : Expr) (depth : Nat) (e : Expr) :
    MetaM (Option Tmpl) := do
  if let some (fn, specs) ← rearityClosedApp nBase nEff e
      (rearityClosedTm nBase nEff depth)
      (rearityClosedZt nBase nEff depth)
      (rearityClosedFm nBase nEff depth) then
    return some (.app fn specs)
  let eW ← whnfR e
  if let some (fn, specs) ← rearityClosedApp nBase nEff eW
      (rearityClosedTm nBase nEff depth)
      (rearityClosedZt nBase nEff depth)
      (rearityClosedFm nBase nEff depth) then
    return some (.app fn specs)
  return none

private partial def rearityClosedFm (nBase nEff : Expr) (depth : Nat) (e : Expr) :
    MetaM (Option Tmpl) := do
  if e.isAppOfArity ``LeanProofs.ConciseIPRA.Fm.all 3 then
    let body := e.getAppArgs[2]!
    let nNext ← mkAddN nEff 1
    let some bt ← rearityClosedFm nBase nNext (depth + 1) body | return none
    return some (.all bt)
  if e.isAppOfArity ``LeanProofs.ConciseIPRA.Fm.ex 3 then
    let body := e.getAppArgs[2]!
    let nNext ← mkAddN nEff 1
    let some bt ← rearityClosedFm nBase nNext (depth + 1) body | return none
    return some (.ex bt)
  if let some (fn, specs) ← rearityClosedApp nBase nEff e
      (rearityClosedTm nBase nEff depth)
      (rearityClosedZt nBase nEff depth)
      (rearityClosedFm nBase nEff depth) then
    return some (.app fn specs)
  return none

end

mutual

private partial def diffTm (a b : Expr) (allowRingSplit : Bool := false) : BuildM Tmpl := do
  let st ← get
  if ← withNewMCtxDepth (isDefEqSafe a b) then
    if isClosedPTmConst a then
      if let some (fn, specs) ← classifyAppPair a b (diffTm · · allowRingSplit) diffZt diffFm then
        return .app fn specs
    return .slot (← allocPTmRefl a)
  if let some pf ← matchWithEq? a b then
    return .slot (← findOrAddSlot a b pf)
  if let some ringPf ← liftM (tryCloseRing st.goal st.n st.Γ a b st.userLs) then
    return .slot (← findOrAddSlot a b ringPf)
  let fn1 := a.getAppFn.constName?
  let fn2 := b.getAppFn.constName?
  if let (some f1, some f2) := (fn1, fn2) then
    if f1 == f2 && !isOpaqueSyntaxHead f1 then
      let canSplit ← if allowRingSplit || !isRingOp f1 then
        pure true
      else
        let mut hasDefEqRec := false
        let args1 := a.getAppArgs
        let args2 := b.getAppArgs
        if args1.size == args2.size then
          for i in [:args1.size] do
            if (← classifyExprType st.n (← inferType args1[i]!)) == .tm then
              if ← withNewMCtxDepth (isDefEqSafe args1[i]! args2[i]!) then
                hasDefEqRec := true
                break
        if hasDefEqRec then pure true
        else pure ((← hasWithSubterm a) || (← hasWithSubterm b))
      if canSplit then
        let checkpoint ← get
        if let some (fn, specs) ← classifyAppPair a b (diffTm · · allowRingSplit) diffZt diffFm then
          return .app fn specs
        set checkpoint
  return .slot (← allocPTmHole a b)

private partial def diffZt (u v : Expr) : BuildM Tmpl := do
  let checkpoint ← get
  if let some (fn, specs) ← classifyAppPair u v (diffTm · · false) diffZt diffFm then
    return .app fn specs
  set checkpoint
  let uW ← whnfR u
  let vW ← whnfR v
  if let some (fn, specs) ← classifyAppPair uW vW (diffTm · · false) diffZt diffFm then
    return .app fn specs
  set checkpoint
  let uPos ← mkAppM ``LeanProofs.IPRA.ZT.pos #[u]
  let uNeg ← mkAppM ``LeanProofs.IPRA.ZT.neg #[u]
  let vPos ← mkAppM ``LeanProofs.IPRA.ZT.pos #[v]
  let vNeg ← mkAppM ``LeanProofs.IPRA.ZT.neg #[v]
  let posTmpl ← diffTmAtom uPos vPos
  let negTmpl ← diffTmAtom uNeg vNeg
  return .app ``LeanProofs.IPRA.ZT.mk #[.arity, .sub posTmpl, .sub negTmpl]

private partial def diffFm (f1 f2 : Expr) : BuildM Tmpl := do
  let st ← get
  let checkpoint ← get
  if let some (fn, specs) ← classifyAppPair f1 f2 (diffTm · · false) diffZt diffFm then
    return .app fn specs
  set checkpoint
  if (f1.isAppOfArity ``LeanProofs.ConciseIPRA.Fm.all 3 && f2.isAppOfArity ``LeanProofs.ConciseIPRA.Fm.all 3) ||
     (f1.isAppOfArity ``LeanProofs.ConciseIPRA.Fm.ex 3 && f2.isAppOfArity ``LeanProofs.ConciseIPRA.Fm.ex 3) then
    if ← withNewMCtxDepth (isDefEqSafe f1 f2) then
      if let some tmpl ← liftM (rearityClosedFm st.n st.n 0 f1) then
        return tmpl
  let f1' := (← unfoldLocalLetOnce? f1).getD f1
  let f2' := (← unfoldLocalLetOnce? f2).getD f2
  if f1' != f1 || f2' != f2 then
    if let some (fn, specs) ← classifyAppPair f1' f2' (diffTm · · false) diffZt diffFm then
      return .app fn specs
    set checkpoint
    if (f1'.isAppOfArity ``LeanProofs.ConciseIPRA.Fm.all 3 && f2'.isAppOfArity ``LeanProofs.ConciseIPRA.Fm.all 3) ||
       (f1'.isAppOfArity ``LeanProofs.ConciseIPRA.Fm.ex 3 && f2'.isAppOfArity ``LeanProofs.ConciseIPRA.Fm.ex 3) then
      if ← withNewMCtxDepth (isDefEqSafe f1' f2') then
        if let some tmpl ← liftM (rearityClosedFm st.n st.n 0 f1') then
          return tmpl
  throwError "ipra_transport: incompatible formula heads `{f1}` and `{f2}` (try unfolding or adding definitions to `using [...]`)"

end

/-! ### `ipra_transport` Implementation -/

def runTransport (goal : MVarId) (rawStx : Term)
    (withStx? : Option (Syntax.TSepArray `term ","))
    (userLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) : TacticM Unit := do
  let (_, n, Γ, dstFm) ← parsePrfGoal goal
  let (rawExpr, srcFm, withEqs) ← goal.withContext do
    let rawExpr ← elabTerm rawStx none
    let srcFm ← checkPrfExpr m!"carried derivation `{rawStx}`" rawExpr n Γ
    let eqArr : Array (Expr × Expr × Expr × Array MVarId) ← match withStx? with
      | none => pure #[]
      | some es => es.getElems.mapM fun eStx => do
        let (eExpr, instMVars) ← instantiatePrfRule m!"`with` derivation `{eStx}`" (← elabTerm eStx none)
        let eqFm ← checkPrfExpr m!"`with` derivation `{eStx}`" eExpr n Γ
        let (lhs, rhs) ← parseEqFormula m!"`with` derivation `{eStx}`" eqFm
        pure (lhs, rhs, eExpr, instMVars)
    pure (rawExpr, srcFm, eqArr)
  let initSt : BuildState := { withEqs, n, Γ, goal, userLs }
  let (tmpl, finalSt) ← goal.withContext ((diffFm srcFm dstFm).run initSt)
  let k := finalSt.slots.size
  let (φTmpl, vecExpr, hsTy, hdTy) ← goal.withContext do
    let φTmpl ← materialize k tmpl
    let pairs := finalSt.slots.map fun s => (s.lhs, s.rhs, s.pf)
    let vecExpr ← mkEqPairVec n Γ pairs
    let (lhsFn, rhsFn) ← mkLhsRhsFns k vecExpr
    let srcSub ← mkAppM ``LeanProofs.ConciseIPRA.Fm.subst #[φTmpl, lhsFn]
    let dstSub ← mkAppM ``LeanProofs.ConciseIPRA.Fm.subst #[φTmpl, rhsFn]
    let hsTy ← mkEq srcSub srcFm
    let hdTy ← mkEq dstSub dstFm
    return (φTmpl, vecExpr, hsTy, hdTy)
  let hsPf ← proveSubstEq goal hsTy m!"ipra_transport (source)" userLs
  let hdPf ← proveSubstEq goal hdTy m!"ipra_transport (target)" userLs
  let proof ← goal.withContext do
    mkAppM ``LeanProofs.IPRA.eqSubstPairs_of_eq #[φTmpl, vecExpr, hsPf, hdPf, rawExpr]
  goal.assign proof
  replaceMainGoal finalSt.unsolved.toList

/-! ### `ipra_congr!` Implementation -/

def runCongrBang (goal : MVarId) (withStx? : Option (Syntax.TSepArray `term ","))
    (userLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) : TacticM Unit := do
  let (_, n, Γ, phi) ← parsePrfGoal goal
  let (lhs, rhs) ← goal.withContext (parseEqFormula m!"goal" phi)
  if ← goal.withContext (withNewMCtxDepth (isDefEqSafe lhs rhs)) then
    let pf ← goal.withContext do
      mkAppOptM ``LeanProofs.ConciseIPRA.Prf.eqRefl
        #[some (mkConst ``LeanProofs.ConciseIPRA.PTm), none, some (mkConst ``LeanProofs.ConciseIPRA.PRAAx),
          some n, some Γ, some lhs]
    goal.assign pf
    replaceMainGoal []
    return
  let withEqs ← goal.withContext do
    match withStx? with
    | none => pure #[]
    | some es => es.getElems.mapM fun eStx => do
      let (eExpr, instMVars) ← instantiatePrfRule m!"`with` derivation `{eStx}`" (← elabTerm eStx none)
      let eqFm ← checkPrfExpr m!"`with` derivation `{eStx}`" eExpr n Γ
      let (l, r) ← parseEqFormula m!"`with` derivation `{eStx}`" eqFm
      pure (l, r, eExpr, instMVars)
  for (l, r, pf, instMVars) in withEqs do
    if let some res ← goal.withContext (tryMatchWithPair? lhs rhs l r pf instMVars false) then
      goal.assign res
      replaceMainGoal []
      return
    if let some res ← goal.withContext (tryMatchWithPair? lhs rhs r l pf instMVars true) then
      goal.assign res
      replaceMainGoal []
      return
  let initSt : BuildState := { withEqs, n, Γ, goal, userLs }
  let (tmpl, finalSt) ← goal.withContext <| (do
    let some (fn, specs) ← classifyAppPair lhs rhs (diffTm · · true) diffZt diffFm
      | throwError "ipra_congr!: mismatched term heads `{lhs}` and `{rhs}`"
    return Tmpl.app fn specs).run initSt
  let k := finalSt.slots.size
  let (tTmpl, vecExpr, hlTy, hrTy) ← goal.withContext do
    let tTmpl ← materialize k tmpl
    let pairs := finalSt.slots.map fun s => (s.lhs, s.rhs, s.pf)
    let vecExpr ← mkEqPairVec n Γ pairs
    let (lhsFn, rhsFn) ← mkLhsRhsFns k vecExpr
    let lhsSub ← mkAppM ``LeanProofs.ConciseIPRA.Syn.subst #[lhsFn, tTmpl]
    let rhsSub ← mkAppM ``LeanProofs.ConciseIPRA.Syn.subst #[rhsFn, tTmpl]
    let hlTy ← mkEq lhsSub lhs
    let hrTy ← mkEq rhsSub rhs
    return (tTmpl, vecExpr, hlTy, hrTy)
  let hlPf ← proveSubstEq goal hlTy m!"ipra_congr! (lhs)" userLs
  let hrPf ← proveSubstEq goal hrTy m!"ipra_congr! (rhs)" userLs
  let proof ← goal.withContext do
    mkAppM ``LeanProofs.IPRA.RewriteTactics.eqCongrPairs_of_eq #[tTmpl, vecExpr, hlPf, hrPf]
  goal.assign proof
  replaceMainGoal finalSt.unsolved.toList

/-! ### `ipra_rw` / `ipra_rw!` Implementation -/

private structure RwState where
  matchedPat? : Option Expr := none
  foundCount  : Nat := 0
  others      : Array Expr := #[]
  n           : Expr

private abbrev RwM := StateRefT RwState MetaM

private def allocRwOther (e : Expr) : RwM Nat := do
  let st ← get
  for i in [:st.others.size] do
    if ← withNewMCtxDepth (isDefEqSafe e st.others[i]!) then
      return i + 1
  let idx := st.others.size + 1
  set { st with others := st.others.push e }
  return idx

private def matchPatternOnce? (pat sub : Expr) : RwM Bool := do
  let st ← get
  let targetPat := st.matchedPat?.getD pat
  let mctxSt ← Meta.saveState
  let ok ← try isDefEqSafe sub targetPat catch _ => pure false
  if ok then
    if st.matchedPat?.isNone then
      set { st with matchedPat? := some (← instantiateMVars pat), foundCount := st.foundCount + 1 }
    else
      set { st with foundCount := st.foundCount + 1 }
    return true
  else
    mctxSt.restore
    return false

private partial def rwVecLiteral (onTm : Expr → RwM Tmpl) (v : Expr) : RwM (Option Tmpl) := do
  if v.isAppOfArity ``Matrix.vecEmpty 1 then
    return some .vecEmpty
  else if v.isAppOfArity ``Matrix.vecCons 4 then
    let a := v.getAppArgs
    let ht ← onTm a[2]!
    let some tt ← rwVecLiteral onTm a[3]! | return none
    return some (.vecCons ht tt)
  else
    return none

private def rwClassifyApp (e : Expr)
    (onTm : Expr → RwM Tmpl)
    (onZt : Expr → RwM Tmpl)
    (onFm : Expr → RwM Tmpl) : RwM (Option Tmpl) := do
  let st ← get
  let fn := e.getAppFn
  let some fnName := fn.constName? | return none
  if isOpaqueSyntaxHead fnName then return none
  let args := e.getAppArgs
  if fnName == ``LeanProofs.IPRA.ZT.pos || fnName == ``LeanProofs.IPRA.ZT.neg then
    if let some last := args.back? then
      if last.getAppFn.constName?.isNone then
        return none
  let fnConst ← getConstInfo fnName
  let fnTy := fnConst.instantiateTypeLevelParams fn.constLevels!
  forallBoundedTelescope fnTy (some args.size) fun params body => do
    if params.size != args.size then return none
    let arityParam? ← findArityParam? params body
    let mut hasArityDep := arityParam?.isSome
    let mut depVars : FVarIdSet := {}
    if let some ap := arityParam? then
      depVars := depVars.insert ap
    let mut specs : Array TmplArg := #[]
    for i in [:args.size] do
      let param := params[i]!
      let arg := args[i]!
      let pDecl ← param.fvarId!.getDecl
      if some param.fvarId! == arityParam? then
        specs := specs.push .arity
      else if pDecl.binderInfo.isInstImplicit then
        depVars := depVars.insert param.fvarId!
        specs := specs.push .infer
      else if let some tyKind ← classifyTypeArg st.n arg then
        depVars := depVars.insert param.fvarId!
        hasArityDep := true
        match tyKind with
        | .tm => specs := specs.push .tyTm
        | .zt => specs := specs.push .tyZt
        | .fm => specs := specs.push .tyFm
        | .other => return none
      else
        let argKind ← classifyExprType st.n (← inferType arg)
        match argKind with
        | .tm =>
          depVars := depVars.insert param.fvarId!
          specs := specs.push (.sub (← onTm arg))
        | .zt =>
          depVars := depVars.insert param.fvarId!
          specs := specs.push (.sub (← onZt arg))
        | .fm =>
          depVars := depVars.insert param.fvarId!
          specs := specs.push (.sub (← onFm arg))
        | .other =>
          if ← isPTmVecLiteral st.n arg then
            depVars := depVars.insert param.fvarId!
            let some vt ← rwVecLiteral onTm arg | return none
            specs := specs.push (.sub vt)
          else
            if hasAnyFVar depVars pDecl.type then return none
            specs := specs.push (.fixed arg)
    unless hasArityDep do return none
    return some (.app fnName specs)

private def rwTmLeaf (pat e : Expr) : RwM Tmpl := do
  if ← matchPatternOnce? pat e then
    return .slot 0
  return .slot (← allocRwOther e)

mutual

private partial def rwGoTm (pat e : Expr) : RwM Tmpl := do
  if ← matchPatternOnce? pat e then
    return .slot 0
  let ck ← get
  if let some res ← rwClassifyApp e (rwGoTm pat) (rwGoZt pat) (rwGoFm pat) then
    if (← get).foundCount > ck.foundCount then
      return res
  set ck
  return .slot (← allocRwOther e)

private partial def rwGoZt (pat e : Expr) : RwM Tmpl := do
  let ck ← get
  if let some res ← rwClassifyApp e (rwGoTm pat) (rwGoZt pat) (rwGoFm pat) then
    if (← get).foundCount > ck.foundCount then
      return res
  set ck
  let eW ← whnfR e
  if let some res ← rwClassifyApp eW (rwGoTm pat) (rwGoZt pat) (rwGoFm pat) then
    if (← get).foundCount > ck.foundCount then
      return res
  set ck
  let ePos ← mkAppM ``LeanProofs.IPRA.ZT.pos #[e]
  let eNeg ← mkAppM ``LeanProofs.IPRA.ZT.neg #[e]
  let posT ← rwTmLeaf pat ePos
  let negT ← rwTmLeaf pat eNeg
  return .app ``LeanProofs.IPRA.ZT.mk #[.arity, .sub posT, .sub negT]

private partial def rwGoFm (pat e : Expr) : RwM Tmpl := do
  let st ← get
  let ck ← get
  if let some res ← rwClassifyApp e (rwGoTm pat) (rwGoZt pat) (rwGoFm pat) then
    return res
  set ck
  if e.isAppOfArity ``LeanProofs.ConciseIPRA.Fm.all 3 ||
     e.isAppOfArity ``LeanProofs.ConciseIPRA.Fm.ex 3 then
    if let some tmpl ← liftM (rearityClosedFm st.n st.n 0 e) then
      return tmpl
  if let some e' ← unfoldLocalLetOnce? e then
    if let some res ← rwClassifyApp e' (rwGoTm pat) (rwGoZt pat) (rwGoFm pat) then
      return res
    set ck
    if e'.isAppOfArity ``LeanProofs.ConciseIPRA.Fm.all 3 ||
       e'.isAppOfArity ``LeanProofs.ConciseIPRA.Fm.ex 3 then
      if let some tmpl ← liftM (rearityClosedFm st.n st.n 0 e') then
        return tmpl
  throwError "ipra_rw: cannot traverse formula `{e}`"

end

private partial def instTmplWithRepl (n repl : Expr) (others : Array Expr) (t : Tmpl)
    (depth : Nat := 0) : MetaM Expr := do
  let effN ← mkAddN n depth
  let ptmN := mkApp (mkConst ``LeanProofs.ConciseIPRA.PTm) effN
  let ztN := mkApp (mkConst ``LeanProofs.IPRA.ZT) effN
  let fmN := mkApp2 (mkConst ``LeanProofs.ConciseIPRA.Fm) (mkConst ``LeanProofs.ConciseIPRA.PTm) effN
  match t with
  | .slot 0 => pure repl
  | .slot (i + 1) => pure others[i]!
  | .bvar idx =>
    let jFin ← mkBVarFin n depth idx
    mkAppOptM ``LeanProofs.ConciseIPRA.Syn.var
      #[some (mkConst ``LeanProofs.ConciseIPRA.PTm), none, some effN, some jFin]
  | .all body =>
    let bE ← instTmplWithRepl n repl others body (depth + 1)
    mkAppOptM ``LeanProofs.ConciseIPRA.Fm.all
      #[some (mkConst ``LeanProofs.ConciseIPRA.PTm), some effN, some bE]
  | .ex body =>
    let bE ← instTmplWithRepl n repl others body (depth + 1)
    mkAppOptM ``LeanProofs.ConciseIPRA.Fm.ex
      #[some (mkConst ``LeanProofs.ConciseIPRA.PTm), some effN, some bE]
  | .vecEmpty => mkAppOptM ``Matrix.vecEmpty #[some ptmN]
  | .vecCons h tl =>
    let hE ← instTmplWithRepl n repl others h depth
    let tlE ← instTmplWithRepl n repl others tl depth
    mkAppM ``Matrix.vecCons #[hE, tlE]
  | .app fn specs =>
    let optArgs ← specs.mapM fun
      | .infer => pure none
      | .arity => pure (some effN)
      | .tyTm => pure (some ptmN)
      | .tyZt => pure (some ztN)
      | .tyFm => pure (some fmN)
      | .fixed e => pure (some e)
      | .sub s => do pure (some (← instTmplWithRepl n repl others s depth))
    mkAppOptM fn optArgs

inductive RwStepResult where
  | applied (newFm : Expr)
  | noMatch (pat tgt : Expr)

def tryRewriteSingleStep (goal : MVarId) (atHyp? : Option Ident)
    (rev : Bool) (eqTerm : Term) (userLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) :
    TacticM RwStepResult := do
  let (_, n, Γ, goalFm) ← parsePrfGoal goal
  let targetFm ← match atHyp? with
    | none => pure goalFm
    | some hypId => goal.withContext do
      let ldecl ← getLocalDeclFromUserName hypId.getId
      checkPrfExpr m!"hypothesis `{hypId.getId}`" ldecl.toExpr n Γ
  let (mctxSaved, eqRaw, patRaw, replRaw, instMVars) ← goal.withContext do
    let mctxSaved ← Meta.saveState
    try
      let e0 ← elabTerm eqTerm none
      let (e, instMVars) ← instantiatePrfRule m!"rewrite rule `{eqTerm}`" e0
      let φ ← checkPrfExpr m!"rewrite rule `{eqTerm}`" e n Γ
      let (l, r) ← parseEqFormula m!"rewrite rule `{eqTerm}`" φ
      let (patRaw, replRaw) := if rev then (r, l) else (l, r)
      let pat0 ← instantiateMVars patRaw
      if pat0.isMVar then
        throwError "ipra_rw: rewrite pattern `{pat0}` cannot be an unconstrained metavariable"
      pure (mctxSaved, e, patRaw, replRaw, instMVars)
    catch err =>
      mctxSaved.restore
      throw err
  let (tmpl, finalSt) ← try
    goal.withContext ((rwGoFm patRaw targetFm).run { n })
  catch err =>
    mctxSaved.restore
    throw err
  if finalSt.foundCount == 0 then
    let patErr ← goal.withContext (instantiateMVars patRaw)
    mctxSaved.restore
    return .noMatch patErr targetFm
  let (patInst, replInst, eqInst) ← try
    goal.withContext do
      synthDeferredInsts instMVars
      let p ← instantiateMVars patRaw
      let r ← instantiateMVars replRaw
      let q ← instantiateMVars eqRaw
      if q.hasExprMVar then
        throwError "ipra_rw: rewrite rule `{eqTerm}` still has unassigned metavariables after matching `{p}`"
      pure (p, r, q)
  catch err =>
    mctxSaved.restore
    throw err
  let k := 1 + finalSt.others.size
  let (φTmpl, newFm, vecExpr, hsTy, hdTy) ← goal.withContext do
    let φTmpl ← materialize k tmpl
    let newFm ← instTmplWithRepl n replInst finalSt.others tmpl
    let slot0Pair ← if atHyp?.isSome then
      let pf ← if rev then mkAppM ``LeanProofs.ConciseIPRA.Prf.eqSymm #[eqInst] else pure eqInst
      pure (patInst, replInst, pf)
    else
      let pf ← if rev then pure eqInst else mkAppM ``LeanProofs.ConciseIPRA.Prf.eqSymm #[eqInst]
      pure (replInst, patInst, pf)
    let mut pairs : Array (Expr × Expr × Expr) := #[slot0Pair]
    for o in finalSt.others do
      let refl ← mkAppOptM ``LeanProofs.ConciseIPRA.Prf.eqRefl
        #[some (mkConst ``LeanProofs.ConciseIPRA.PTm), none, some (mkConst ``LeanProofs.ConciseIPRA.PRAAx),
          some n, some Γ, some o]
      pairs := pairs.push (o, o, refl)
    let vecExpr ← mkEqPairVec n Γ pairs
    let (lhsFn, rhsFn) ← mkLhsRhsFns k vecExpr
    let srcExpected := if atHyp?.isSome then targetFm else newFm
    let dstExpected := if atHyp?.isSome then newFm else targetFm
    let hsTy ← mkEq (← mkAppM ``LeanProofs.ConciseIPRA.Fm.subst #[φTmpl, lhsFn]) srcExpected
    let hdTy ← mkEq (← mkAppM ``LeanProofs.ConciseIPRA.Fm.subst #[φTmpl, rhsFn]) dstExpected
    return (φTmpl, newFm, vecExpr, hsTy, hdTy)
  let hsPf ← proveSubstEq goal hsTy m!"ipra_rw (source)" userLs
  let hdPf ← proveSubstEq goal hdTy m!"ipra_rw (target)" userLs
  match atHyp? with
  | none =>
    let newGoalTy ← goal.withContext do
      mkAppOptM ``LeanProofs.ConciseIPRA.Prf
        #[some (mkConst ``LeanProofs.ConciseIPRA.PTm), none, some (mkConst ``LeanProofs.ConciseIPRA.PRAAx),
          some n, some Γ, some newFm]
    let newGoal ← goal.withContext (mkFreshExprMVar newGoalTy)
    let proof ← goal.withContext do
      mkAppM ``LeanProofs.IPRA.eqSubstPairs_of_eq #[φTmpl, vecExpr, hsPf, hdPf, newGoal]
    goal.assign proof
    replaceMainGoal [newGoal.mvarId!]
    let resFm ← newGoal.mvarId!.withContext (instantiateMVars newFm)
    return .applied resFm
  | some hypId =>
    let (newHypPf, newHypTy, oldFVarId) ← goal.withContext do
      let ldecl ← getLocalDeclFromUserName hypId.getId
      let newHypPf ← mkAppM ``LeanProofs.IPRA.eqSubstPairs_of_eq #[φTmpl, vecExpr, hsPf, hdPf, ldecl.toExpr]
      let newHypTy ← mkAppOptM ``LeanProofs.ConciseIPRA.Prf
        #[some (mkConst ``LeanProofs.ConciseIPRA.PTm), none, some (mkConst ``LeanProofs.ConciseIPRA.PRAAx),
          some n, some Γ, some newFm]
      return (newHypPf, newHypTy, ldecl.fvarId)
    let goal1 ← goal.assert hypId.getId newHypTy newHypPf
    let (_, goal2) ← goal1.intro1P
    let goal3 ← goal2.tryClear oldFVarId
    replaceMainGoal [goal3]
    let resFm ← goal3.withContext (instantiateMVars newFm)
    return .applied resFm

def rewriteSingleStep (goal : MVarId) (atHyp? : Option Ident)
    (rev : Bool) (eqTerm : Term) (userLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) : TacticM Unit := do
  match ← tryRewriteSingleStep goal atHyp? rev eqTerm userLs with
  | .applied _ => return ()
  | .noMatch patErr tgt =>
    throwError "ipra_rw: pattern `{patErr}` not found in `{tgt}`"

def tryAutoCloseAfterRw (bang : Bool) (userLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) : TacticM Unit := do
  let gs ← getGoals
  if gs.isEmpty then return
  let goal ← getMainGoal
  let closedRefl ← try
    let (_, n, Γ, phi) ← parsePrfGoal goal
    let (lhs, rhs) ← goal.withContext (parseEqFormula m!"goal" phi)
    if ← goal.withContext (withNewMCtxDepth (isDefEqSafe lhs rhs)) then
      let pf ← goal.withContext do
        mkAppOptM ``LeanProofs.ConciseIPRA.Prf.eqRefl
          #[some (mkConst ``LeanProofs.ConciseIPRA.PTm), none, some (mkConst ``LeanProofs.ConciseIPRA.PRAAx),
            some n, some Γ, some lhs]
      goal.assign pf
      replaceMainGoal []
      pure true
    else
      pure false
  catch _ =>
    pure false
  if closedRefl || !bang then return
  let (_, n, Γ, phi) ← parsePrfGoal goal
  try
    let (lhs, rhs) ← goal.withContext (parseEqFormula m!"goal" phi)
    if let some pf ← tryCloseRing goal n Γ lhs rhs userLs then
      goal.assign pf
      replaceMainGoal []
  catch _ =>
    pure ()

def runRewriteFixpoint (bang : Bool) (atHyp? : Option Ident)
    (rules : Array (Bool × Term)) (userLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) : TacticM Unit := do
  if rules.isEmpty then
    throwError "ipra_rw*: requires at least one rewrite rule"
  let goal ← getMainGoal
  let (_, n, Γ, goalFm) ← parsePrfGoal goal
  let initFm ← match atHyp? with
    | none => goal.withContext (instantiateMVars goalFm)
    | some hypId => goal.withContext do
      let ldecl ← getLocalDeclFromUserName hypId.getId
      let hypFm ← checkPrfExpr m!"hypothesis `{hypId.getId}`" ldecl.toExpr n Γ
      instantiateMVars hypFm
  let maxSteps := 32
  let mut visited : Array Expr := #[initFm]
  let mut steps := 0
  for _ in [:maxSteps + 1] do
    let mut matched := false
    for (rev, termStx) in rules do
      let curGoal ← getMainGoal
      match ← tryRewriteSingleStep curGoal atHyp? rev termStx userLs with
      | .noMatch _ _ => continue
      | .applied newFm =>
        if steps >= maxSteps then
          throwError "ipra_rw*: exceeded maximum iteration limit ({maxSteps}); check for expanding or cyclic rules"
        if visited.any (· == newFm) then
          throwError "ipra_rw*: detected rewrite cycle after {steps + 1} step(s) (check for symmetric rules like add_comm)"
        visited := visited.push newFm
        steps := steps + 1
        matched := true
        break
    if !matched then break
  if steps == 0 then
    throwError "ipra_rw*: no rewrite rule matched"
  if atHyp?.isNone then
    tryAutoCloseAfterRw bang userLs

end LeanProofs.IPRA.RewriteTactics

/-! ## Public Tactic Frontend -/

/-- `ipra_transport raw (with [e₁, …])? (using [l₁, …])?`: structurally transport `raw`'s formula
to the goal by aligning subterms, reusing unchanged parts, matching `with` equations (or their `.eqSymm`),
closing algebraic differences via `ipra_lc`, and emitting remaining differing `PTm` slots as subgoals. -/
syntax "ipra_transport " term (" with " "[" term,* "]")?
  (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

/-- `ipra_congr! (with [e₁, …])? (using [l₁, …])?`: template-free term congruence that splits matching
heads, closes unchanged/supplied/`ipra_lc` children, and emits differing children as subgoals. -/
syntax "ipra_congr!" (" with " "[" term,* "]")?
  (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

/-- A single object-equality rewrite rule (`e` forward or `← e` / `<- e` backward). -/
declare_syntax_cat ipraRwRule
syntax ("← " <|> "<- ")? term : ipraRwRule

/-- `ipra_rw [r₁, …] (at h)? (using [l₁, …])?`: rewrite object-language equalities in the goal or
a local derivation `h`, auto-closing reflexive goals. -/
syntax "ipra_rw " "[" ipraRwRule,* "]" (" at " ident)?
  (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

/-- `ipra_rw! [r₁, …] (at h)? (using [l₁, …])?`: like `ipra_rw`, also attempting to close remaining
equality goals via `ipra_lc`. -/
syntax "ipra_rw! " "[" ipraRwRule,* "]" (" at " ident)?
  (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

/-- `ipra_rw* [r₁, …] (at h)? (using [l₁, …])?`: repeatedly rewrite object-language equalities to
fixpoint with cycle detection and auto-closing of reflexive goals. -/
syntax "ipra_rw" "*" " [" ipraRwRule,* "]" (" at " ident)?
  (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

/-- `ipra_rw!* [r₁, …] (at h)? (using [l₁, …])?`: like `ipra_rw*`, also attempting to close remaining
equality goals via `ipra_lc`. -/
syntax "ipra_rw!" "*" " [" ipraRwRule,* "]" (" at " ident)?
  (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

section RewriteTacticsFrontend

open Lean Elab Tactic

private def parseRwRules (rs : Syntax.TSepArray `ipraRwRule ",") : TacticM (Array (Bool × Term)) :=
  rs.getElems.mapM fun
    | `(ipraRwRule| ← $t:term) => pure (true, t)
    | `(ipraRwRule| <- $t:term) => pure (true, t)
    | `(ipraRwRule| $t:term) => pure (false, t)
    | _ => throwUnsupportedSyntax

elab_rules : tactic
  | `(tactic| ipra_transport $rawStx $[with [$es,*]]? $[using [$ls,*]]?) => do
    let userLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma) := match ls with
      | some ls => ls.getElems
      | none => #[]
    LeanProofs.IPRA.RewriteTactics.runTransport (← getMainGoal) rawStx es userLs
  | `(tactic| ipra_congr! $[with [$es,*]]? $[using [$ls,*]]?) => do
    let userLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma) := match ls with
      | some ls => ls.getElems
      | none => #[]
    LeanProofs.IPRA.RewriteTactics.runCongrBang (← getMainGoal) es userLs
  | `(tactic| ipra_rw [$rs,*] $[at $h:ident]? $[using [$ls,*]]?) => do
    let userLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma) := match ls with
      | some ls => ls.getElems
      | none => #[]
    for (rev, termStx) in ← parseRwRules rs do
      LeanProofs.IPRA.RewriteTactics.rewriteSingleStep (← getMainGoal) h rev termStx userLs
    if h.isNone then
      LeanProofs.IPRA.RewriteTactics.tryAutoCloseAfterRw false userLs
  | `(tactic| ipra_rw! [$rs,*] $[at $h:ident]? $[using [$ls,*]]?) => do
    let userLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma) := match ls with
      | some ls => ls.getElems
      | none => #[]
    for (rev, termStx) in ← parseRwRules rs do
      LeanProofs.IPRA.RewriteTactics.rewriteSingleStep (← getMainGoal) h rev termStx userLs
    if h.isNone then
      LeanProofs.IPRA.RewriteTactics.tryAutoCloseAfterRw true userLs
  | `(tactic| ipra_rw* [$rs,*] $[at $h:ident]? $[using [$ls,*]]?) => do
    let userLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma) := match ls with
      | some ls => ls.getElems
      | none => #[]
    LeanProofs.IPRA.RewriteTactics.runRewriteFixpoint false h (← parseRwRules rs) userLs
  | `(tactic| ipra_rw!* [$rs,*] $[at $h:ident]? $[using [$ls,*]]?) => do
    let userLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma) := match ls with
      | some ls => ls.getElems
      | none => #[]
    LeanProofs.IPRA.RewriteTactics.runRewriteFixpoint true h (← parseRwRules rs) userLs

end RewriteTacticsFrontend
