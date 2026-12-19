import IPRADerivations.Core.MultiSums

/-! # Shared metaprogramming support for iPRA derivation tactics

Sequent recognition and matching keep primitive recursive definitions opaque.
The caller supplies any constants to unfold, the hint budget and the policy for
weakening derivations from other contexts.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.SequentMeta

open Lean Elab Tactic Meta

/-! ## Matching terms without unfolding their arithmetic -/

def isDefEqFast (a b : Expr) : MetaM Bool := do
  let a ← instantiateMVars a
  let b ← instantiateMVars b
  if a == b then return true
  withTransparency .reducible (withNewMCtxDepth (isDefEq a b))

partial def zetaReduceFast (e : Expr) : MetaM Expr := do
  let e ← instantiateMVars e
  match e with
  | .fvar fv =>
    if let some val ← fv.getValue? then
      zetaReduceFast val
    else
      return e
  | .app f a => return mkApp (← zetaReduceFast f) (← zetaReduceFast a)
  | .proj nm idx s => return .proj nm idx (← zetaReduceFast s)
  | .letE _ _ val body _ => zetaReduceFast (body.instantiate1 val)
  | _ => return e

def matchTermFast (a b : Expr) : MetaM Bool := do
  if ← isDefEqFast a b then return true
  let a' ← zetaReduceFast a
  let b' ← zetaReduceFast b
  if a' == b' then return true
  withTransparency .reducible (withNewMCtxDepth (isDefEq a' b'))

partial def peelLetE : Expr → Expr
  | .letE _ _ val body _ => peelLetE (body.instantiate1 val)
  | e => e

def userLsToSet (ls : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) : MetaM NameSet := do
  let mut s : NameSet := {}
  for stx in ls do
    match stx with
    | `(Lean.Parser.Tactic.simpLemma| $id:ident) =>
      try
        let c ← resolveGlobalConstNoOverload id
        s := s.insert c
      catch _ =>
        s := s.insert id.getId
    | _ => pure ()
  return s

partial def unfoldStepUser? (e : Expr) (userSet : NameSet) : MetaM (Option Expr) := do
  let e ← instantiateMVars e
  match e with
  | .letE _ _ val body _ => return some (peelLetE (body.instantiate1 val))
  | .fvar fv => return ← fv.getValue?
  | .proj nm idx st =>
    let rw1 ← Meta.whnfCore (.proj nm idx st)
    if rw1 != e then return some rw1
    if let some st' ← unfoldStepUser? st userSet then
      return some (← Meta.whnfCore (.proj nm idx st'))
    if let some st' ← Meta.unfoldDefinition? st then
      return some (← Meta.whnfCore (.proj nm idx st'))
    return none
  | .app .. =>
    if e.isAppOfArity ``Prod.fst 3 || e.isAppOfArity ``Prod.snd 3 then
      let s := e.getAppArgs[2]!
      let rw1 ← Meta.whnfCore e
      if rw1 != e then return some rw1
      if let some s' ← Meta.unfoldDefinition? s then
        return some (← Meta.whnfCore (mkAppN e.getAppFn (e.getAppArgs.set! 2 s')))
    if let some c := e.getAppFn.constName? then
      if userSet.contains c then
        return (← Meta.unfoldDefinition? e).map peelLetE
    return none
  | _ => return none

/-! ## Reading sequents and elaborating hints -/

def parsePrfExpr? (ty : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  let tyW ← instantiateMVars (← withTransparency .reducible (whnf ty))
  match tyW.getAppFn.constName?, tyW.getAppArgs with
  | some ``LeanProofs.ConciseIPRA.Prf, #[_, _, ax, n, Γ, φ] =>
    if ← withNewMCtxDepth (isDefEq ax (mkConst ``LeanProofs.ConciseIPRA.PRAAx)) then
      return some (n, Γ, ← instantiateMVars φ)
    return none
  | _, _ => return none

def parsePrfGoal (goal : MVarId) : MetaM (Expr × Expr × Expr) :=
  goal.withContext do
    let ty ← instantiateMVars (← withTransparency .reducible (whnf (← goal.getType)))
    match ty.getAppFn.constName?, ty.getAppArgs with
    | some ``LeanProofs.ConciseIPRA.Prf, #[_, _, ax, n, Γ, φ] =>
      unless ← withNewMCtxDepth (isDefEq ax (mkConst ``LeanProofs.ConciseIPRA.PRAAx)) do
        throwError "expected a `PRAAx` derivation goal, got theory `{ax}`"
      return (n, Γ, ← instantiateMVars φ)
    | _, _ => throwError "expected a `Prf` goal, got `{ty}`"

def mkPrfTy (n Γ φ : Expr) : MetaM Expr :=
  mkAppOptM ``LeanProofs.ConciseIPRA.Prf
    #[some (mkConst ``LeanProofs.ConciseIPRA.PTm), none, some (mkConst ``LeanProofs.ConciseIPRA.PRAAx),
      some n, some Γ, some φ]

def checkPrfExpr? (e n Γ : Expr) : MetaM (Option Expr) := do
  let ty ← inferType e
  let some (n', Γ', φ) ← parsePrfExpr? ty | return none
  if !(← isDefEqFast n' n) then return none
  if !(← isDefEqFast Γ' Γ) then return none
  return some φ

def checkPrfExprStrict (label : MessageData) (e n Γ : Expr) : MetaM Expr := do
  let ty ← inferType e
  let some (n', Γ', φ) ← parsePrfExpr? ty
    | throwError "{label} is not a `PRAAx` derivation (`Prf`), got `{ty}`"
  unless ← withTransparency .reducible (isDefEq n' n) do
    throwError "{label} has variable context `{n'}`, expected `{n}`"
  unless ← withTransparency .reducible (isDefEq Γ' Γ) do
    throwError "{label} has sequent context `{Γ'}`, expected `{Γ}`"
  instantiateMVars φ

/-- Elaborate against a fresh conclusion for the requested context, falling back to
unconstrained elaboration. Callers then check the context or supply weakening. -/
def elabPrfHint (stx : Term) (n Γ : Expr) : TacticM Expr := do
  let fmTy ← mkAppOptM ``LeanProofs.ConciseIPRA.Fm #[some (mkConst ``LeanProofs.ConciseIPRA.PTm), some n]
  let φM ← mkFreshExprMVar fmTy
  let expected ← mkPrfTy n Γ φM
  let st ← saveState
  let h ← try
      (Term.withoutErrToSorry do
        let e ← Term.elabTerm stx (some expected)
        Term.synthesizeSyntheticMVarsNoPostponing
        return e : TermElabM Expr)
    catch _ =>
      restoreState st
      elabTerm stx none
  instantiateMVars h

/-- Elaborate a hint that must already have the requested variable and sequent contexts. -/
def elabPrfTerm (label : MessageData) (stx : Term) (n Γ : Expr) : TacticM (Expr × Expr) := do
  let h ← elabPrfHint stx n Γ
  let hφ ← checkPrfExprStrict label h n Γ
  return (h, hφ)

/-! ## Recognizing formulas and applications -/

def matchFmEq? (φ : Expr) : Option (Expr × Expr) :=
  if φ.isAppOfArity ``LeanProofs.ConciseIPRA.Fm.eq 4 then
    let a := φ.getAppArgs; some (a[2]!, a[3]!)
  else none

def matchLe? (φ : Expr) : Option (Expr × Expr) :=
  if φ.isAppOfArity ``LeanProofs.IPRA.le 3 then
    let a := φ.getAppArgs; some (a[1]!, a[2]!)
  else none

def matchLt? (φ : Expr) : Option (Expr × Expr) :=
  if φ.isAppOfArity ``LeanProofs.IPRA.lt 3 then
    let a := φ.getAppArgs; some (a[1]!, a[2]!)
  else none

def isFormulaConnective (φ : Expr) : Bool :=
  φ.isAppOfArity ``LeanProofs.ConciseIPRA.Fm.and 4 ||
  φ.isAppOfArity ``LeanProofs.ConciseIPRA.Fm.imp 4 ||
  φ.isAppOfArity ``LeanProofs.ConciseIPRA.Fm.or 4 ||
  φ.isAppOfArity ``LeanProofs.ConciseIPRA.Fm.all 3 ||
  φ.isAppOfArity ``LeanProofs.ConciseIPRA.Fm.ex 3 ||
  φ.isAppOfArity ``LeanProofs.ConciseIPRA.Fm.bot 2 ||
  φ.isAppOfArity ``LeanProofs.IPRA.neg 3

def matchAp1? (e : Expr) : Option (Expr × Expr) :=
  if e.isAppOfArity ``LeanProofs.IPRA.ap1 3 then
    let a := e.getAppArgs; some (a[1]!, a[2]!)
  else none

def matchAp2? (e : Expr) : Option (Expr × Expr × Expr) :=
  if e.isAppOfArity ``LeanProofs.IPRA.ap2 4 then
    let a := e.getAppArgs; some (a[1]!, a[2]!, a[3]!)
  else none

def matchAp3? (e : Expr) : Option (Expr × Expr × Expr × Expr) :=
  if e.isAppOfArity ``LeanProofs.IPRA.ap3 5 then
    let a := e.getAppArgs; some (a[1]!, a[2]!, a[3]!, a[4]!)
  else none

/-! ## Building terms and subgoals -/

def mkPAdd (a b : Expr) : MetaM Expr := mkAppM ``HAdd.hAdd #[a, b]

def mkPMul (a b : Expr) : MetaM Expr := mkAppM ``HMul.hMul #[a, b]

def mkFmEq (n a b : Expr) : MetaM Expr :=
  mkAppOptM ``LeanProofs.ConciseIPRA.Fm.eq #[some (mkConst ``LeanProofs.ConciseIPRA.PTm), some n, some a, some b]

def mkEqMVar (n Γ a b : Expr) : MetaM Expr := do
  mkFreshExprMVar (← mkPrfTy n Γ (← mkFmEq n a b))

def mkLeMVar (n Γ L R : Expr) : MetaM Expr := do
  mkFreshExprMVar (← mkPrfTy n Γ (← mkAppOptM ``LeanProofs.IPRA.le #[some n, some L, some R]))

/-- Split conjunctions in the Lean goal. Object-language conjunctions need `Prf.andI`. -/
partial def splitMetaAndGoals (goal : MVarId) : MetaM (Array MVarId) := do
  let ty ← goal.withContext do
    instantiateMVars (← withTransparency .reducible (whnf (← goal.getType)))
  if ty.isAppOfArity ``And 2 then
    let args := ty.getAppArgs
    let (g1, g2) ← goal.withContext do
      let g1 ← mkFreshExprMVar args[0]!
      let g2 ← mkFreshExprMVar args[1]!
      goal.assign (← mkAppOptM ``And.intro #[some args[0]!, some args[1]!, some g1, some g2])
      pure (g1, g2)
    return (← splitMetaAndGoals g1.mvarId!) ++ (← splitMetaAndGoals g2.mvarId!)
  return #[goal]

/-! ## Collecting hints and trying tactics on a subgoal -/

/-- Retain a derivation and collect its object-language conjuncts up to the chosen limits. -/
partial def unpackAndHints (h hφ : Expr) (depth : Nat := 6) (budget : Nat := 24)
    (acc : Array (Expr × Expr) := #[]) : MetaM (Array (Expr × Expr)) := do
  let cur := acc.push (h, hφ)
  if depth == 0 || cur.size >= budget then return cur
  let w ← withTransparency .reducible (whnfCore hφ)
  if w.isAppOfArity ``LeanProofs.ConciseIPRA.Fm.and 4 then
    let args := w.getAppArgs
    let h1 ← mkAppM ``LeanProofs.ConciseIPRA.Prf.andE₁ #[h]
    let h2 ← mkAppM ``LeanProofs.ConciseIPRA.Prf.andE₂ #[h]
    let cur1 ← unpackAndHints h1 args[2]! (depth - 1) budget cur
    if cur1.size >= budget then return cur1
    return ← unpackAndHints h2 args[3]! (depth - 1) budget cur1
  return cur

def extractEqHints (allHints : Array (Expr × Expr)) : MetaM (Array (Expr × Expr × Expr)) := do
  let mut eqs : Array (Expr × Expr × Expr) := #[]
  for (h, hφ) in allHints do
    if let some (u, v) := matchFmEq? hφ then
      eqs := eqs.push (u, v, h)
  return eqs

/-- Make extra proofs available as local hypotheses for a single attempt. -/
def withExtraHints (hintName : Name) (extraHints : Array Expr) (tac : TacticM Bool) : TacticM Bool := do
  if extraHints.isEmpty then return ← tac
  let goal ← getMainGoal
  let st ← saveState
  let mut curG := goal
  for h in extraHints do
    let ty ← curG.withContext (instantiateMVars (← inferType h))
    let nm ← mkFreshUserName hintName
    let g1 ← curG.assert nm ty h
    let (_, g2) ← g1.intro1P
    curG := g2
  setGoals [curG]
  let ok ← tac
  unless ok do restoreState st
  return ok

def tryCloseWithHints (hintName : Name) (extras : Array Expr) (tac : TacticM Unit) : TacticM Bool :=
  withExtraHints hintName extras do
    try
      tac
      return (← getGoals).isEmpty
    catch _ => return false

/-- Isolate one subgoal and roll back any partial progress on failure. -/
def runSubgoalTactic (m : MVarId) (tac : TacticM Unit) : TacticM Bool := do
  let origGoals ← getGoals
  let st ← saveState
  try
    setGoals [m]
    tac
    if (← getGoals).isEmpty then
      setGoals origGoals
      return true
    restoreState st
    return false
  catch _ =>
    restoreState st
    return false

end LeanProofs.IPRA.SequentMeta
