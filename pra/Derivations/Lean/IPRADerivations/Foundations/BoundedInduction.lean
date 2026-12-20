import Lean.Meta.Tactic.Unfold
import IPRADerivations.Foundations.BoundedSyntaxInduction
import IPRADerivations.Core.InductionSubstitution

/-!
# Goal-abstracted bounded induction and bounded decidability tactics

This tactic module automates `Foundations/BoundedSyntax` and
`Foundations/BoundedSyntaxInduction` by synthesizing `BFm` representations and
matching `formula A = P` automatically:

* `ipra_binduct N (A)? (using [l₁, …])?`: abstract `N : PTm n` into `var 0` of a
  formula template `P : Fm PTm (n + 1)` (preserving closed `zero` and shifting `N`-free
  subterms/integer terms/formulas), synthesize (or use supplied) `A : BFm (n + 1)`,
  prove `formula A = P` and `P[N] = goal`, invoke `binduct_of_eq`, and push substitutions
  through base and step subgoals (compatible with `ipra_step [ih]`);
* `ipra_binduct_upto N (A)? (using [l₁, …])?`: bounded counterpart up to `N`, compatible
  with `ipra_step [ih, hlt]`;
* `ipra_binduct_all` uses the body of a universal goal as the bounded invariant,
  leaving its base and step with the substitutions intact.
* `ipra_bounded P (x y) as code spec` derives the bounded syntax and
  its interpretation theorem directly from a named object formula.
* `ipra_bdec (A)? (using [l₁, …])?`: close `Γ ⊢[PRAAx] φ ⋎ neg φ` by synthesizing
  (or using supplied) `A : BFm n`, proving `formula A = φ`, and applying `bdec_of_eq`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs true
set_option linter.unusedVariables true

namespace LeanProofs.IPRA.Foundations.BoundedInductTactic

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.ConciseIPRA.PTm (zero succ)
open LeanProofs.IPRA.Foundations.BoundedSyntax
open LeanProofs.IPRA.Foundations.BoundedSyntaxInduction
open Syn
open scoped Fm

/-! ## Kernel Helper Theorems -/

/-- Prove a universal closure from a bounded code for its body. -/
theorem binduct_all_of_eq {n : ℕ} {Γ : List (Fm PTm n)} (A : BFm (n + 1)) (P : Fm PTm (n + 1))
    (hF : formula A = P)
    (base : Γ ⊢[PRAAx] P.subst (Syn.inst zero))
    (step : P :: Γ.map Fm.shift ⊢[PRAAx] P.subst (Syn.repl (succ (Syn.var 0)))) :
    Γ ⊢[PRAAx] .all P := by
  subst P
  exact BoundedSyntaxInduction.induction A base step

/-- Goal-matched unbounded bounded-formula induction. -/
theorem binduct_of_eq {n : ℕ} {Γ : List (Fm PTm n)} (N : PTm n) (A : BFm (n + 1)) (P : Fm PTm (n + 1))
    (hF : formula A = P) {target : Fm PTm n} (heq : P.subst (Syn.inst N) = target)
    (base : Γ ⊢[PRAAx] P.subst (Syn.inst zero))
    (step : P :: Γ.map Fm.shift ⊢[PRAAx] P.subst (Syn.repl (succ (Syn.var 0)))) :
    Γ ⊢[PRAAx] target := by
  subst target
  exact (binduct_all_of_eq A P hF base step).allE N

/-- Goal-matched bounded induction up to `N`. -/
theorem binduct_upto_of_eq {n : ℕ} {Γ : List (Fm PTm n)} (N : PTm n) (A : BFm (n + 1)) (P : Fm PTm (n + 1))
    (hF : formula A = P) {target : Fm PTm n} (heq : P.subst (Syn.inst N) = target)
    (base : Γ ⊢[PRAAx] P.subst (Syn.inst zero))
    (step : lt (Syn.var 0) (Syn.shift N) :: P :: Γ.map Fm.shift ⊢[PRAAx]
      P.subst (Syn.repl (succ (Syn.var 0)))) :
    Γ ⊢[PRAAx] target := by
  subst target
  subst P
  let Q : BFm (n + 1) := .imp (.le (Syn.var 0) (Syn.shift N)) A
  have h0 : Γ ⊢[PRAAx] (formula Q).subst (Syn.inst zero) := by
    simp only [Q, formula, BFm.le, Fm.subst_imp, Fm.subst_eq, PTm.subst_monus, PTm.subst_zero,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
    exact .impI base.wk
  have hs : formula Q :: Γ.map Fm.shift ⊢[PRAAx] (formula Q).subst (Syn.repl (succ (Syn.var 0))) := by
    simp only [Q, formula, BFm.le, Fm.subst_imp, Fm.subst_eq, PTm.subst_monus, PTm.subst_zero,
      Syn.subst_var, Syn.repl_zero, subst_repl_shift]
    refine .impI ?_
    have hlt : le (succ (Syn.var 0)) (Syn.shift N) :: formula Q :: Γ.map Fm.shift ⊢[PRAAx]
        lt (Syn.var 0) (Syn.shift N) := Prf.hyp0
    have hA : le (succ (Syn.var 0)) (Syn.shift N) :: formula Q :: Γ.map Fm.shift ⊢[PRAAx] formula A :=
      (Prf.hyp1 : le (succ (Syn.var 0)) (Syn.shift N) ::
        (le (Syn.var 0) (Syn.shift N) ⟶ formula A) :: Γ.map Fm.shift ⊢[PRAAx]
        le (Syn.var 0) (Syn.shift N) ⟶ formula A).impE (le_of_lt hlt)
    exact ((Prf.impI (Prf.impI step)).wk.wk.impE hA).impE hlt
  have atN := (BoundedSyntaxInduction.induction Q h0 hs).allE N
  simp only [Q, formula, BFm.le, Fm.subst_imp, Fm.subst_eq, PTm.subst_monus, PTm.subst_zero,
    Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at atN
  exact atN.impE (le_refl N)

/-- Goal-matched bounded decidability via `BoundedSyntax.bounded_decidable`. -/
theorem bdec_of_eq {n : ℕ} {Γ : List (Fm PTm n)} (A : BFm n) (φ : Fm PTm n) (hF : formula A = φ) :
    Γ ⊢[PRAAx] φ ⋎ neg φ := by
  subst φ
  simpa only [Fm.subst_id] using BoundedSyntax.bounded_decidable (Γ := Γ) A var

/-! ## MetaM Auto-Abstraction and `BFm` Synthesis Engine -/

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
  -- Unfolding a formula definition can expose a let directly in the expression.
  if let .letE _ _ val body _ := e then
    return some (body.instantiate1 val)
  if e.isFVar then
    if let some ldecl := (← getLCtx).find? e.fvarId! then
      return ldecl.value?
  return none

private partial def abstractVec (n n1 : Expr)
    (onTm : Expr → MetaM (Expr × Bool)) (v : Expr) : MetaM (Option (Expr × Bool)) := do
  if v.isAppOfArity ``Matrix.vecEmpty 1 then
    let ptmN1 := mkApp (mkConst ``LeanProofs.ConciseIPRA.PTm) n1
    let res ← mkAppOptM ``Matrix.vecEmpty #[some ptmN1]
    return some (res, false)
  else if v.isAppOfArity ``Matrix.vecCons 4 then
    let args := v.getAppArgs
    let (hd', fHd) ← onTm args[2]!
    let some (tl', fTl) ← abstractVec n n1 onTm args[3]! | return none
    let res ← mkAppM ``Matrix.vecCons #[hd', tl']
    return some (res, fHd || fTl)
  else
    return none

private def mkShiftAtDepth (n : Expr) : Nat → MetaM Expr
  | 0 =>
    withLocalDeclD `_i (mkApp (mkConst ``Fin) n) fun i => do
      let n1 ← mkAdd1 n
      let finSucc ← mkAppOptM ``Fin.succ #[some n, some i]
      let v ← mkAppOptM ``LeanProofs.ConciseIPRA.Syn.var
        #[some (mkConst ``LeanProofs.ConciseIPRA.PTm), none, some n1, some finSucc]
      mkLambdaFVars #[i] v
  | d + 1 => do
    let inner ← mkShiftAtDepth n d
    mkAppM ``LeanProofs.ConciseIPRA.Syn.up #[inner]

private def abstractApp (depth : Nat) (n n1 : Expr) (e : Expr)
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
        -- the telescope can capture a temporary local instance.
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
            let some (vec', f) ← abstractVec n n1 onTm arg | return none
            anyFound := anyFound || f
            optArgs := optArgs.push (some vec')
          else
            if hasAnyFVar depVars pDecl.type then return none
            if n.isFVar && (arg.containsFVar n.fvarId! || argTy.containsFVar n.fvarId!) then
              return none
            optArgs := optArgs.push (some arg)
    if depth == 0 && !anyFound then
      return some (e, false)
    let built ← try
      mkAppOptM fnName optArgs
    catch _ =>
      return none
    return some (built, anyFound)

mutual

private partial def abstractTm (baseN : Expr) (frames : Array (Expr × Expr × Expr × Expr))
    (d : Nat) (e : Expr) : MetaM (Expr × Bool) := do
  let (k, k1, targetD, repD) := frames[d]!
  if ← withNewMCtxDepth (isDefEq e targetD) then
    return (repD, true)
  if d > 0 && e.isAppOfArity ``LeanProofs.ConciseIPRA.Syn.shift 4 then
    let x := e.getAppArgs[3]!
    let (prevK, _, _, _) := frames[d - 1]!
    if (← classifyExprType prevK (← inferType x)) == .tm then
      let (x', f) ← abstractTm baseN frames (d - 1) x
      return (← shiftTm x', f)
  if d > 0 && e.getAppFn.constName? == some ``LeanProofs.ConciseIPRA.Syn.var then
    let args := e.getAppArgs
    if args.size >= 1 then
      let idx := args.back!
      let finK := mkApp (mkConst ``Fin) k
      let finK1 := mkApp (mkConst ``Fin) k1
      for j in [:d] do
        let jK? ← try
          pure (some (← mkAppOptM ``OfNat.ofNat #[some finK, some (mkRawNatLit j), none]))
        catch _ => pure none
        if let some jK := jK? then
          if ← withNewMCtxDepth (isDefEq idx jK) then
            let jK1 ← mkAppOptM ``OfNat.ofNat #[some finK1, some (mkRawNatLit j), none]
            let v ← mkAppOptM ``LeanProofs.ConciseIPRA.Syn.var
              #[some (mkConst ``LeanProofs.ConciseIPRA.PTm), none, some k1, some jK1]
            return (v, false)
      let succIdx ← mkAppOptM ``Fin.succ #[some k, some idx]
      let v ← mkAppOptM ``LeanProofs.ConciseIPRA.Syn.var
        #[some (mkConst ``LeanProofs.ConciseIPRA.PTm), none, some k1, some succIdx]
      return (v, false)
  if let some (built, found) ← abstractApp d k k1 e
      (abstractTm baseN frames d)
      (abstractZt baseN frames d)
      (abstractFm baseN frames d) then
    if d > 0 || found then
      return (built, found)
    else
      return (← shiftTm e, false)
  if let some val ← unfoldLocalLet? e then
    let (built, found) ← abstractTm baseN frames d val
    if d > 0 || found then
      return (built, found)
  if d == 0 then
    return (← shiftTm e, false)
  else
    let σ ← mkShiftAtDepth baseN d
    return (← mkAppM ``LeanProofs.ConciseIPRA.Syn.subst #[σ, e], false)

private partial def abstractZt (baseN : Expr) (frames : Array (Expr × Expr × Expr × Expr))
    (d : Nat) (e : Expr) : MetaM (Expr × Bool) := do
  let (k, k1, _, _) := frames[d]!
  if let some (built, found) ← abstractApp d k k1 e
      (abstractTm baseN frames d)
      (abstractZt baseN frames d)
      (abstractFm baseN frames d) then
    if d > 0 || found then
      return (built, found)
    else
      return (← shiftZt e, false)
  if let some val ← unfoldLocalLet? e then
    let (built, found) ← abstractZt baseN frames d val
    if d > 0 || found then
      return (built, found)
  if d == 0 then
    return (← shiftZt e, false)
  else
    let σ ← mkShiftAtDepth baseN d
    return (← mkAppM ``LeanProofs.IPRA.ZT.subst #[σ, e], false)

private partial def abstractFm (baseN : Expr) (frames : Array (Expr × Expr × Expr × Expr))
    (d : Nat) (e : Expr) : MetaM (Expr × Bool) := do
  let (k, k1, targetD, repD) := frames[d]!
  if d > 0 && e.getAppFn.constName? == some ``LeanProofs.ConciseIPRA.Fm.shift then
    let args := e.getAppArgs
    if args.size >= 1 then
      let phi := args.back!
      let (prevK, _, _, _) := frames[d - 1]!
      if (← classifyExprType prevK (← inferType phi)) == .fm then
        let (phi', f) ← abstractFm baseN frames (d - 1) phi
        return (← shiftFm phi', f)
  let fnName? := e.getAppFn.constName?
  let args := e.getAppArgs
  if (fnName? == some ``LeanProofs.ConciseIPRA.Fm.all ||
      fnName? == some ``LeanProofs.ConciseIPRA.Fm.ex) && args.size >= 1 then
    let body := args.back!
    let nextK := k1
    let nextK1 ← mkAdd1 k1
    let nextTarget ← shiftTm targetD
    let nextRep ← shiftTm repD
    let frames' := frames.push (nextK, nextK1, nextTarget, nextRep)
    let (body', f) ← abstractFm baseN frames' (d + 1) body
    if d == 0 && !f then
      return (← shiftFm e, false)
    let ctor := fnName?.get!
    let built ← mkAppOptM ctor #[some (mkConst ``LeanProofs.ConciseIPRA.PTm), some k1, some body']
    return (built, f)
  if let some (built, found) ← abstractApp d k k1 e
      (abstractTm baseN frames d)
      (abstractZt baseN frames d)
      (abstractFm baseN frames d) then
    if d > 0 || found then
      return (built, found)
    else
      return (← shiftFm e, false)
  if let some val ← unfoldLocalLet? e then
    let (built, found) ← abstractFm baseN frames d val
    if d > 0 || found then
      return (built, found)
  if d == 0 then
    return (← shiftFm e, false)
  else
    let σ ← mkShiftAtDepth baseN d
    return (← mkAppM ``LeanProofs.ConciseIPRA.Fm.subst #[e, σ], false)

end

/-! ### Unshifting Terms and Synthesizing `BFm` -/

private def mkShiftMap (k k1 : Expr) : MetaM Expr :=
  withLocalDeclD `_i (mkApp (mkConst ``Fin) k) fun i => do
    let finSucc ← mkAppOptM ``Fin.succ #[some k, some i]
    let v ← mkAppOptM ``LeanProofs.ConciseIPRA.Syn.var
      #[some (mkConst ``LeanProofs.ConciseIPRA.PTm), none, some k1, some finSucc]
    mkLambdaFVars #[i] v

private partial def unshiftVec? (k : Expr) (onTm : Expr → MetaM (Option Expr)) (v : Expr) :
    MetaM (Option Expr) := do
  if v.isAppOfArity ``Matrix.vecEmpty 1 then
    let ptmK := mkApp (mkConst ``LeanProofs.ConciseIPRA.PTm) k
    return some (← mkAppOptM ``Matrix.vecEmpty #[some ptmK])
  else if v.isAppOfArity ``Matrix.vecCons 4 then
    let args := v.getAppArgs
    let some hd' ← onTm args[2]! | return none
    let some tl' ← unshiftVec? k onTm args[3]! | return none
    return some (← mkAppM ``Matrix.vecCons #[hd', tl'])
  else
    return none

private def getPTmArity? (e : Expr) : MetaM (Option Expr) := do
  let ty ← whnfR (← inferType e)
  match ty.getAppFn.constName?, ty.getAppArgs with
  | some ``LeanProofs.ConciseIPRA.PTm, #[k] => return some k
  | _, _ => return none

private def getFmArity? (e : Expr) : MetaM (Option Expr) := do
  let ty ← whnfR (← inferType e)
  match ty.getAppFn.constName?, ty.getAppArgs with
  | some ``LeanProofs.ConciseIPRA.Fm, args => return args.back?
  | _, _ => return none

private def getFinArity? (e : Expr) : MetaM (Option Expr) := do
  let ty ← whnfR (← inferType e)
  match ty.getAppFn.constName?, ty.getAppArgs with
  | some ``Fin, #[k] => return some k
  | _, _ => return none

mutual

private partial def unshiftTm? (k k1 : Expr) (e : Expr) : MetaM (Option Expr) := do
  let e := (← instantiateMVars e).headBeta
  if e.isAppOfArity ``LeanProofs.ConciseIPRA.Syn.shift 4 then
    let x := e.getAppArgs[3]!
    if let some kx ← getPTmArity? x then
      if ← withNewMCtxDepth (isDefEq kx k) then
        return some x
    return none
  if e.getAppFn.constName? == some ``LeanProofs.ConciseIPRA.Syn.subst then
    let args := e.getAppArgs
    if args.size >= 2 then
      let σ := args[args.size - 2]!
      let x := args[args.size - 1]!
      if let some kx ← getPTmArity? x then
        if ← withNewMCtxDepth (isDefEq kx k) then
          let shiftMap ← mkShiftMap k k1
          if ← withNewMCtxDepth (isDefEq σ shiftMap) then
            return some x
    return none
  if e.isAppOfArity ``LeanProofs.ConciseIPRA.PTm.zero 1 then
    if ← withNewMCtxDepth (isDefEq e.getAppArgs[0]! k1) then
      return some (← mkAppOptM ``LeanProofs.ConciseIPRA.PTm.zero #[some k])
    return none
  if e.isAppOfArity ``LeanProofs.IPRA.PTm.num 2 then
    let args := e.getAppArgs
    if ← withNewMCtxDepth (isDefEq args[0]! k1) then
      return some (← mkAppOptM ``LeanProofs.IPRA.PTm.num #[some k, some args[1]!])
    return none
  if e.getAppFn.constName? == some ``LeanProofs.ConciseIPRA.Syn.var then
    let args := e.getAppArgs
    if args.size >= 1 then
      let idx := args.back!
      if idx.isAppOfArity ``Fin.succ 2 then
        let j := idx.getAppArgs[1]!
        if let some kj ← getFinArity? j then
          if ← withNewMCtxDepth (isDefEq kj k) then
            return some (← mkAppOptM ``LeanProofs.ConciseIPRA.Syn.var
              #[some (mkConst ``LeanProofs.ConciseIPRA.PTm), none, some k, some j])
      if idx.isAppOfArity ``OfNat.ofNat 3 then
        if let some v := idx.getAppArgs[1]!.rawNatLit? then
          if v > 0 then
            let finK := mkApp (mkConst ``Fin) k
            let j? ← try
              let j ← mkAppOptM ``OfNat.ofNat #[some finK, some (mkRawNatLit (v - 1)), none]
              let jSucc ← mkAppOptM ``Fin.succ #[some k, some j]
              if ← withNewMCtxDepth (isDefEq jSucc idx) then pure (some j) else pure none
            catch _ => pure none
            if let some j := j? then
              return some (← mkAppOptM ``LeanProofs.ConciseIPRA.Syn.var
                #[some (mkConst ``LeanProofs.ConciseIPRA.PTm), none, some k, some j])
    return none
  if let some res ← unshiftApp? k k1 e (unshiftTm? k k1) (unshiftZt? k k1) then
    return some res
  if let some val ← unfoldLocalLet? e then
    return ← unshiftTm? k k1 val
  return none

private partial def unshiftZt? (k k1 : Expr) (e : Expr) : MetaM (Option Expr) := do
  let e ← instantiateMVars e
  if e.getAppFn.constName? == some ``LeanProofs.IPRA.InductTactics.ztShift then
    let args := e.getAppArgs
    if args.size >= 1 then
      let z := args.back!
      let ty ← whnfR (← inferType z)
      if ty.isAppOfArity ``LeanProofs.IPRA.ZT 1 then
        if ← withNewMCtxDepth (isDefEq ty.getAppArgs[0]! k) then
          return some z
    return none
  if let some res ← unshiftApp? k k1 e (unshiftTm? k k1) (unshiftZt? k k1) then
    return some res
  if let some val ← unfoldLocalLet? e then
    return ← unshiftZt? k k1 val
  return none

private partial def unshiftApp? (k k1 : Expr) (e : Expr)
    (onTm : Expr → MetaM (Option Expr))
    (onZt : Expr → MetaM (Option Expr)) : MetaM (Option Expr) := do
  let fn := e.getAppFn
  let some fnName := fn.constName? | return none
  if isOpaqueBinderOrShiftHead fnName || fnName == ``LeanProofs.ConciseIPRA.Syn.subst then
    return none
  let args := e.getAppArgs
  if fnName == ``LeanProofs.IPRA.ZT.pos || fnName == ``LeanProofs.IPRA.ZT.neg then
    if let some last := args.back? then
      if last.getAppFn.constName?.isNone && !last.isFVar then
        return none
  let ptmK := mkApp (mkConst ``LeanProofs.ConciseIPRA.PTm) k
  let ztK := mkApp (mkConst ``LeanProofs.IPRA.ZT) k
  let fmK := mkApp2 (mkConst ``LeanProofs.ConciseIPRA.Fm)
    (mkConst ``LeanProofs.ConciseIPRA.PTm) k
  let fnConst ← getConstInfo fnName
  let fnTy := fnConst.instantiateTypeLevelParams fn.constLevels!
  forallBoundedTelescope fnTy (some args.size) fun params body => do
    if params.size != args.size then return none
    let arityParam? ← findArityParam? params args body
    let mut depVars : FVarIdSet := {}
    if let some ap := arityParam? then
      depVars := depVars.insert ap
    let mut optArgs : Array (Option Expr) := #[]
    for i in [:args.size] do
      let param := params[i]!
      let arg := args[i]!
      let pDecl ← param.fvarId!.getDecl
      if some param.fvarId! == arityParam? then
        optArgs := optArgs.push (some k)
      else if arityParam?.isSome && !hasAnyFVar depVars pDecl.type then
        optArgs := optArgs.push (some arg)
      else if pDecl.binderInfo.isInstImplicit then
        depVars := depVars.insert param.fvarId!
        optArgs := optArgs.push none
      else if let some tyKind ← classifyTypeArg k1 arg then
        depVars := depVars.insert param.fvarId!
        match tyKind with
        | .tm => optArgs := optArgs.push (some ptmK)
        | .zt => optArgs := optArgs.push (some ztK)
        | .fm => optArgs := optArgs.push (some fmK)
        | .other => return none
      else
        let argTy ← inferType arg
        let argKind ← classifyExprType k1 argTy
        match argKind with
        | .tm =>
          depVars := depVars.insert param.fvarId!
          let some sub' ← onTm arg | return none
          optArgs := optArgs.push (some sub')
        | .zt =>
          depVars := depVars.insert param.fvarId!
          let some sub' ← onZt arg | return none
          optArgs := optArgs.push (some sub')
        | .fm =>
          return none
        | .other =>
          if ← isPTmVecLiteral k1 arg then
            depVars := depVars.insert param.fvarId!
            let some vec' ← unshiftVec? k onTm arg | return none
            optArgs := optArgs.push (some vec')
          else
            if hasAnyFVar depVars pDecl.type then return none
            if k1.isFVar && (arg.containsFVar k1.fvarId! || argTy.containsFVar k1.fvarId!) then
              return none
            optArgs := optArgs.push (some arg)
    try
      return some (← mkAppOptM fnName optArgs)
    catch _ =>
      return none

end

private def recordUnfolded (nm : Name) : StateT (Array Name) MetaM Unit := do
  modify fun arr => if arr.contains nm then arr else arr.push nm

private def isVar0 (k1 : Expr) (v : Expr) : MetaM Bool := do
  let v0 ← mkVar0 k1
  withNewMCtxDepth (isDefEq v v0)

private partial def extractBound? (k k1 : Expr) (g : Expr) :
    StateT (Array Name) MetaM (Option Expr) := do
  let g ← instantiateMVars g
  if let some val ← unfoldLocalLet? g then
    return ← extractBound? k k1 val
  let args := g.getAppArgs
  match g.getAppFn.constName? with
  | some ``LeanProofs.IPRA.lt =>
    if args.size >= 2 then
      let v := args[args.size - 2]!
      let bShifted := args[args.size - 1]!
      if ← isVar0 k1 v then
        return ← unshiftTm? k k1 bShifted
    return none
  | some ``LeanProofs.IPRA.le =>
    if args.size >= 2 then
      let sv ← whnfR args[args.size - 2]!
      let bShifted := args[args.size - 1]!
      if sv.isAppOfArity ``LeanProofs.ConciseIPRA.PTm.succ 2 then
        if ← isVar0 k1 sv.getAppArgs[1]! then
          return ← unshiftTm? k k1 bShifted
    return none
  | some ``LeanProofs.ConciseIPRA.Fm.eq =>
    if args.size >= 2 then
      let lhs := args[args.size - 2]!
      let z ← whnfR args[args.size - 1]!
      if z.isAppOfArity ``LeanProofs.ConciseIPRA.PTm.zero 1 then
        let lhsW ← whnfR lhs
        if lhsW.getAppFn.constName? == some ``LeanProofs.IPRA.PTm.monus then
          let mArgs := lhsW.getAppArgs
          if mArgs.size >= 2 then
            let sv ← whnfR mArgs[mArgs.size - 2]!
            let bShifted := mArgs[mArgs.size - 1]!
            if sv.isAppOfArity ``LeanProofs.ConciseIPRA.PTm.succ 2 then
              if ← isVar0 k1 sv.getAppArgs[1]! then
                return ← unshiftTm? k k1 bShifted
    return none
  | some fnName =>
    recordUnfolded fnName
    if let some g' ← Meta.unfoldDefinition? g then
      if g' != g then
        return ← extractBound? k k1 g'
    return none
  | none => return none

private partial def synthBoundedBody (isAll : Bool) (k k1 : Expr) (body : Expr) :
    StateT (Array Name) MetaM (Expr × Expr) := do
  let body ← instantiateMVars body
  if let some val ← unfoldLocalLet? body then
    return ← synthBoundedBody isAll k k1 val
  let args := body.getAppArgs
  let targetConn := if isAll then ``LeanProofs.ConciseIPRA.Fm.imp else ``LeanProofs.ConciseIPRA.Fm.and
  if body.getAppFn.constName? == some targetConn && args.size >= 2 then
    let guard := args[args.size - 2]!
    let inner := args[args.size - 1]!
    if let some b ← extractBound? k k1 guard then
      return (b, inner)
    let qName := if isAll then ".all" else ".ex"
    throwError "cannot match bounded guard `{guard}` under `{qName}` (expected `lt (var 0) b'` with unshiftable bound)"
  if let some fnName := body.getAppFn.constName? then
    recordUnfolded fnName
    if let some body' ← Meta.unfoldDefinition? body then
      if body' != body then
        return ← synthBoundedBody isAll k k1 body'
  let qName := if isAll then ".all" else ".ex"
  throwError "expected bounded `{qName}` body, got `{body}`"

private partial def synthBFm (k : Expr) (P : Expr) (codes : NameMap Name := {}) :
    StateT (Array Name) MetaM Expr := do
  let recurse := fun k P => synthBFm k P codes
  let P ← instantiateMVars P
  if let some val ← unfoldLocalLet? P then
    return ← recurse k val
  let args := P.getAppArgs
  if let some head := P.getAppFn.constName? then
    if let some code := codes.find? head then
      return ← mkAppOptM code (args.map some)
  match P.getAppFn.constName? with
  | some ``LeanProofs.ConciseIPRA.Fm.eq =>
    if args.size < 2 then throwError "unexpected `Fm.eq` arity in `{P}`"
    let s := args[args.size - 2]!
    let t := args[args.size - 1]!
    mkAppOptM ``LeanProofs.IPRA.Foundations.BoundedSyntax.BFm.eq #[some k, some s, some t]
  | some ``LeanProofs.IPRA.le =>
    if args.size < 2 then throwError "unexpected `le` arity in `{P}`"
    let s := args[args.size - 2]!
    let t := args[args.size - 1]!
    mkAppOptM ``LeanProofs.IPRA.Foundations.BoundedSyntax.BFm.le #[some k, some s, some t]
  | some ``LeanProofs.IPRA.lt =>
    if args.size < 2 then throwError "unexpected `lt` arity in `{P}`"
    let s := args[args.size - 2]!
    let t := args[args.size - 1]!
    mkAppOptM ``LeanProofs.IPRA.Foundations.BoundedSyntax.BFm.lt #[some k, some s, some t]
  | some ``LeanProofs.IPRA.neg =>
    if args.size < 1 then throwError "unexpected `neg` arity in `{P}`"
    let φ := args.back!
    let A ← recurse k φ
    mkAppOptM ``LeanProofs.IPRA.Foundations.BoundedSyntax.BFm.not #[some k, some A]
  | some ``LeanProofs.ConciseIPRA.Fm.and =>
    if args.size < 2 then throwError "unexpected `Fm.and` arity in `{P}`"
    let A ← recurse k args[args.size - 2]!
    let B ← recurse k args[args.size - 1]!
    mkAppOptM ``LeanProofs.IPRA.Foundations.BoundedSyntax.BFm.and #[some k, some A, some B]
  | some ``LeanProofs.ConciseIPRA.Fm.or =>
    if args.size < 2 then throwError "unexpected `Fm.or` arity in `{P}`"
    let A ← recurse k args[args.size - 2]!
    let B ← recurse k args[args.size - 1]!
    mkAppOptM ``LeanProofs.IPRA.Foundations.BoundedSyntax.BFm.or #[some k, some A, some B]
  | some ``LeanProofs.ConciseIPRA.Fm.imp =>
    if args.size < 2 then throwError "unexpected `Fm.imp` arity in `{P}`"
    let φ := args[args.size - 2]!
    let ψ := args[args.size - 1]!
    let ψW ← whnfR ψ
    if ψW.getAppFn.constName? == some ``LeanProofs.ConciseIPRA.Fm.bot then
      let A ← recurse k φ
      mkAppOptM ``LeanProofs.IPRA.Foundations.BoundedSyntax.BFm.not #[some k, some A]
    else
      let A ← recurse k φ
      let B ← recurse k ψ
      mkAppOptM ``LeanProofs.IPRA.Foundations.BoundedSyntax.BFm.imp #[some k, some A, some B]
  | some ``LeanProofs.ConciseIPRA.Fm.shift =>
    if args.size < 1 then throwError "unexpected `Fm.shift` arity in `{P}`"
    let φ := args.back!
    let some kPrev ← getFmArity? φ | throwError "expected `Fm PTm _`, got `{φ}`"
    let B ← recurse kPrev φ
    let σ ← mkShiftMap kPrev k
    mkAppOptM ``LeanProofs.IPRA.Foundations.BoundedSyntax.BFm.subst #[some kPrev, some k, some B, some σ]
  | some ``LeanProofs.ConciseIPRA.Fm.subst =>
    if args.size < 2 then throwError "unexpected `Fm.subst` arity in `{P}`"
    let φ := args[args.size - 2]!
    let σ := args[args.size - 1]!
    let some kPrev ← getFmArity? φ | throwError "expected `Fm PTm _`, got `{φ}`"
    let B ← recurse kPrev φ
    mkAppOptM ``LeanProofs.IPRA.Foundations.BoundedSyntax.BFm.subst #[some kPrev, some k, some B, some σ]
  | some ``LeanProofs.ConciseIPRA.Fm.all =>
    if args.size < 1 then throwError "unexpected `Fm.all` arity in `{P}`"
    let body := args.back!
    let k1 ← mkAdd1 k
    let (b, inner) ← synthBoundedBody true k k1 body
    let A ← recurse k1 inner
    mkAppOptM ``LeanProofs.IPRA.Foundations.BoundedSyntax.BFm.all #[some k, some b, some A]
  | some ``LeanProofs.ConciseIPRA.Fm.ex =>
    if args.size < 1 then throwError "unexpected `Fm.ex` arity in `{P}`"
    let body := args.back!
    let k1 ← mkAdd1 k
    let (b, inner) ← synthBoundedBody false k k1 body
    let A ← recurse k1 inner
    mkAppOptM ``LeanProofs.IPRA.Foundations.BoundedSyntax.BFm.ex #[some k, some b, some A]
  | some fnName =>
    recordUnfolded fnName
    if let some P' ← Meta.unfoldDefinition? P then
      if P' != P then
        return ← recurse k P'
    throwError "cannot synthesize bounded syntax `BFm` for formula `{P}`"
  | none =>
    throwError "cannot synthesize bounded syntax `BFm` for non-constant formula `{P}`"

/-! ### Proof Discharge for `formula A = P` and `P[N] = target` -/

private def proveFormulaEqMVar (goal : MVarId) (eqTy : Expr) (unfoldedDefs : Array Name)
    (userLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) (tacticName : String) : TacticM Expr :=
  goal.withContext do
    let st ← saveState
    let m ← mkFreshExprMVar eqTy
    let origGoals ← getGoals
    try
      let rflOk ← try
        m.mvarId!.refl
        pure true
      catch _ => pure false
      if rflOk then
        return ← instantiateMVars m
      let mut curG := m.mvarId!
      for d in unfoldedDefs do
        let tgt ← instantiateMVars (← curG.getType)
        let res ← Lean.Meta.unfold tgt d
        if res.expr != tgt then
          curG ← match res.proof? with
            | some pf => curG.replaceTargetEq res.expr pf
            | none => curG.replaceTargetDefEq res.expr
      setGoals [curG]
      let closed ← try
        withOptions (fun o => o.setBool `linter.unusedSimpArgs false) do
          try
            evalTactic (← `(tactic| simp (config := { failIfUnchanged := false }) [
              LeanProofs.IPRA.Foundations.BoundedSyntax.formula,
              LeanProofs.IPRA.Foundations.BoundedSyntax.BFm.le,
              LeanProofs.IPRA.Foundations.BoundedSyntax.BFm.lt,
              LeanProofs.IPRA.Foundations.BoundedSyntax.formula_subst,
              LeanProofs.IPRA.le,
              LeanProofs.IPRA.lt,
              LeanProofs.IPRA.neg,
              LeanProofs.ConciseIPRA.Fm.shift,
              LeanProofs.ConciseIPRA.Syn.shift,
              LeanProofs.ConciseIPRA.Fm.subst_subst,
              LeanProofs.ConciseIPRA.Syn.subst_subst,
              LeanProofs.IPRA.Foundations.BoundedFormulas.subst_up_shift',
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
      throwError "{tacticName}: could not discharge formula equality `{← instantiateMVars eqTy}` (try adding helper definition or `subst_*` lemmas to `using [...]`)"
    catch e =>
      restoreState st
      throw e

private def proveInstEqMVar (goal : MVarId) (eqTy : Expr)
    (userLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) (tacticName : String) : TacticM Expr :=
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
              LeanProofs.ConciseIPRA.Syn.up_zero,
              LeanProofs.ConciseIPRA.Syn.up_succ,
              LeanProofs.IPRA.Foundations.BoundedFormulas.subst_up_shift',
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
      throwError "{tacticName}: could not discharge instantiation equality `{← instantiateMVars eqTy}` (try adding `subst_*` lemmas to `using [...]`)"
    catch e =>
      restoreState st
      throw e

/-! ### Tactic Runners -/

private def boundedCode (goal : MVarId) (n phi : Expr) (bfmTerm? : Option Term)
    (userLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) (tacticName : String) :
    TacticM (Expr × Expr) := do
  let (bfmExpr, unfoldedDefs) ← match bfmTerm? with
    | some t =>
      let bfmTy := mkApp (mkConst ``LeanProofs.IPRA.Foundations.BoundedSyntax.BFm) n
      let e ← goal.withContext (elabTermEnsuringType t bfmTy)
      pure (e, (#[] : Array Name))
    | none =>
      goal.withContext ((synthBFm n phi).run #[])
  let hFEqExpr ← goal.withContext do
    let formulaA ← mkAppOptM ``LeanProofs.IPRA.Foundations.BoundedSyntax.formula #[some n, some bfmExpr]
    let eqTy ← mkEq formulaA phi
    proveFormulaEqMVar goal eqTy unfoldedDefs userLs tacticName
  return (bfmExpr, hFEqExpr)

/-- Prove a goal `Γ ⊢[PRAAx] .all P` by induction on the bound variable.
The body `P` must be bounded. Both subgoals retain the original body and substitutions. -/
elab "ipra_binduct_all" : tactic => withMainContext do
  let goal ← getMainGoal
  let (n, Γ, target) ← parsePrfGoal goal
  unless target.isAppOf ``LeanProofs.ConciseIPRA.Fm.all do
    throwError "ipra_binduct_all: expected a universal goal, got `{target}`"
  let P := target.appArg!
  let (A, hF) ← boundedCode goal (← mkAdd1 n) P none #[] "ipra_binduct_all"
  let rule ← mkAppOptM ``binduct_all_of_eq #[some n, some Γ, some A, some P, some hF]
  replaceMainGoal (← goal.apply rule)

def runAutoBInduct (bounded : Bool) (nTerm : Term) (bfmTerm? : Option Term)
    (userLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) : TacticM Unit := do
  let tacticName := if bounded then "ipra_binduct_upto" else "ipra_binduct"
  let goal ← getMainGoal
  let (n, Γ, goalFm) ← parsePrfGoal goal
  let ptmN := mkApp (mkConst ``LeanProofs.ConciseIPRA.PTm) n
  let targetN ← goal.withContext (elabTermEnsuringType nTerm ptmN)
  let (P, found) ← goal.withContext do
    let n1 ← mkAdd1 n
    let var0 ← mkVar0 n1
    abstractFm n #[(n, n1, targetN, var0)] 0 goalFm
  if !found then
    throwError "{tacticName}: target term `{targetN}` does not occur in goal `{goalFm}`"
  let n1 ← goal.withContext (mkAdd1 n)
  let (bfmExpr, hFEqExpr) ← boundedCode goal n1 P bfmTerm? userLs tacticName
  let heqExpr ← goal.withContext do
    let instN ← mkAppOptM ``LeanProofs.ConciseIPRA.Syn.inst
      #[some (mkConst ``LeanProofs.ConciseIPRA.PTm), none, some n, some targetN]
    let pInstN ← mkAppM ``LeanProofs.ConciseIPRA.Fm.subst #[P, instN]
    let heqTy ← mkEq pInstN goalFm
    proveInstEqMVar goal heqTy userLs tacticName
  let indThm := if bounded then ``binduct_upto_of_eq else ``binduct_of_eq
  let rest ← getGoals
  let newGoals ← goal.withContext do
    let refineTerm ← mkAppOptM indThm
      #[some n, some Γ, some targetN, some bfmExpr, some P, some hFEqExpr, some goalFm, some heqExpr]
    goal.apply refineTerm
  if newGoals.length != 2 then
    throwError "{tacticName}: unexpected number of induction subgoals ({newGoals.length})"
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
        LeanProofs.ConciseIPRA.Syn.up_zero,
        LeanProofs.ConciseIPRA.Syn.up_succ,
        LeanProofs.IPRA.Foundations.BoundedFormulas.subst_up_shift',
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

def runBDec (bfmTerm? : Option Term)
    (userLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) : TacticM Unit := do
  let goal ← getMainGoal
  let (n, Γ, goalFm) ← parsePrfGoal goal
  let goalFmW ← goal.withContext (instantiateMVars goalFm)
  let args := goalFmW.getAppArgs
  unless goalFmW.getAppFn.constName? == some ``LeanProofs.ConciseIPRA.Fm.or && args.size >= 2 do
    throwError "ipra_bdec: expected goal `Γ ⊢[PRAAx] φ ⋎ neg φ`, got `{goalFmW}`"
  let phi := args[args.size - 2]!
  let negPhi := args[args.size - 1]!
  let expectedNeg ← goal.withContext (mkAppOptM ``LeanProofs.IPRA.neg #[some n, some phi])
  unless ← goal.withContext (withNewMCtxDepth (isDefEq negPhi expectedNeg)) do
    throwError "ipra_bdec: right disjunct `{negPhi}` is not definitionally `neg {phi}`"
  let (bfmExpr, hFEqExpr) ← boundedCode goal n phi bfmTerm? userLs "ipra_bdec"
  let rest ← getGoals
  let newGoals ← goal.withContext do
    let refineTerm ← mkAppOptM ``bdec_of_eq #[some n, some Γ, some bfmExpr, some phi, some hFEqExpr]
    goal.apply refineTerm
  setGoals (newGoals ++ rest.drop 1)

/-- A hint has the form `formula (code xs) = P xs`. The two applications
must take the same parameters, in the same order, including the arity. -/
private def codeHint (id : Ident) : MetaM (Name × Name) := do
  let th ← Lean.resolveGlobalConstNoOverloadCore id.getId
  let err := m!"ipra_bounded expects `formula (code xs) = P xs` at {id}"
  forallTelescope (← getConstInfo th).type fun xs ty => do
    let some (_, lhs, rhs) := ty.eq? | throwError err
    unless lhs.isAppOfArity ``LeanProofs.IPRA.Foundations.BoundedSyntax.formula 2 do throwError err
    let code := lhs.appArg!
    let some predName := rhs.getAppFn.constName? | throwError err
    let some codeName := code.getAppFn.constName? | throwError err
    unless code.getAppArgs == xs && rhs.getAppArgs == xs do throwError err
    return (predName, codeName)

/-- `ipra_reify φ using [spec]` constructs bounded syntax for `φ` or proves its
interpretation, reusing the previously checked code named in `spec`. -/
elab "ipra_reify " p:term " using " "[" hints:ident,* "]" : tactic => withMainContext do
  let goal ← getMainGoal
  let phi ← instantiateMVars (← elabTerm p none)
  let some n ← getFmArity? phi | throwError "ipra_reify expects an object formula"
  let mut codes : NameMap Name := {}
  let mut rules : Array (TSyntax ``Lean.Parser.Tactic.simpLemma) := #[]
  for h in hints.getElems do
    let (predName, codeName) ← codeHint h
    codes := codes.insert predName codeName
    rules := rules.push (← `(Lean.Parser.Tactic.simpLemma| $h:term))
  let (A, defs) ← (synthBFm n phi codes).run #[]
  if (← goal.getType).isEq then
    let lhs ← mkAppM ``LeanProofs.IPRA.Foundations.BoundedSyntax.formula #[A]
    let pf ← proveFormulaEqMVar goal (← mkEq lhs phi) defs rules "ipra_reify"
    closeMainGoal `ipra_reify pf
  else
    closeMainGoal `ipra_reify A

/-- `ipra_bounded P (x y) as code spec` generates `code x y : BFm n`
and `spec x y : formula (code x y) = P x y` for parameters in `PTm n`.
`using [spec₁, …]` preserves calls to the corresponding subformulas. -/
syntax "ipra_bounded " ident " (" ident+ ")" &" as " ident ident (" using " "[" ident,* "]")? : command

macro_rules
  | `(ipra_bounded $p ($xs*) as $code $spec $[using [$hs,*]]?) => do
    let binders ← xs.mapM fun x => `(bracketedBinder| ($x : LeanProofs.ConciseIPRA.PTm n))
    let args : Array Term := xs.map fun x => ⟨x.raw⟩
    let hints : Array Ident := match hs with | some ids => ids.getElems | none => #[]
    `(
      def $code {n : ℕ} $binders* : LeanProofs.IPRA.Foundations.BoundedSyntax.BFm n := by
        ipra_reify ($p $args*) using [$hints,*]
      theorem $spec {n : ℕ} $binders* :
          LeanProofs.IPRA.Foundations.BoundedSyntax.formula ($code $args*) = $p $args* := by
        ipra_reify ($p $args*) using [$hints,*])

end LeanProofs.IPRA.Foundations.BoundedInductTactic

/-! ## User-Facing Tactics -/

/-- `ipra_binduct N (A)? (using [l₁, …])?`: automatically abstract `N` into `var 0` of a
bounded formula template `P : Fm PTm (n + 1)`, synthesize (or use supplied) `A : BFm (n + 1)`,
and apply bounded-syntax induction (`binduct_of_eq`), leaving simplified base and step subgoals. -/
syntax "ipra_binduct " term:max (" (" term ")")? (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

/-- `ipra_binduct_upto N (A)? (using [l₁, …])?`: bounded counterpart to `ipra_binduct`
for `0 .. N` (`binduct_upto_of_eq`), compatible with `ipra_step [ih, hlt]`. -/
syntax "ipra_binduct_upto " term:max (" (" term ")")? (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

/-- `ipra_bdec (A)? (using [l₁, …])?`: close `Γ ⊢[PRAAx] φ ⋎ neg φ` by synthesizing
(or using supplied) `A : BFm n` and applying `BoundedSyntax.bounded_decidable`. -/
syntax "ipra_bdec" (" (" term ")")? (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

open Lean Elab Tactic in
elab_rules : tactic
  | `(tactic| ipra_binduct $n $[($a)]? $[using [$ls,*]]?) =>
    let extra := match ls with | some ls => ls.getElems | none => #[]
    LeanProofs.IPRA.Foundations.BoundedInductTactic.runAutoBInduct false n a extra
  | `(tactic| ipra_binduct_upto $n $[($a)]? $[using [$ls,*]]?) =>
    let extra := match ls with | some ls => ls.getElems | none => #[]
    LeanProofs.IPRA.Foundations.BoundedInductTactic.runAutoBInduct true n a extra
  | `(tactic| ipra_bdec $[($a)]? $[using [$ls,*]]?) =>
    let extra := match ls with | some ls => ls.getElems | none => #[]
    LeanProofs.IPRA.Foundations.BoundedInductTactic.runBDec a extra
