import Std.Data.HashMap
import Lean.Meta.Tactic.Unfold
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Core.Pairing
import IPRADerivations.Core.MultiSums

/-!
# Single-shot pair projection collapse and evaluator normalization tactics

This leaf module introduces two zero-fan-out tactics for eliminating boilerplate
pair-projection (`fstT`/`sndT`), explicit substitution (`inst2`/`inst3`), and
primitive-recursion/projection-composition (`toPR_eq`, `rec1_*`, `rec2_*`,
`rec_*`, `sim₁_*`, `sim₂_*`) unwinding proofs:

* `ipra_pair_simp (with [h₁, …])? (at h)? (using [d₁, …])?`: memoized O(AST)
  single-pass pair projection simplifier that synthesizes `fst_pair`/`snd_pair`,
  `Prf.fstE`/`Prf.sndE`, and `Prf.eqTrans` chains while keeping tuple-valued
  definitions folded, emitting a single `eqCongrPairs_of_eq` (or
  `eqSubstPairs_of_eq`) step;
* `ipra_eval ([d₁, …])? (with [h₁, …])?`: closes or reduces both meta-level
  equalities (`Syn.subst_subst` + `inst2`/`inst3` + vector collapse) and
  object-level equalities (`Γ ⊢[PRAAx] lhs ≐ rhs`) by unwrapping LHS head
  applications, pushing substitutions along LHS without unfolding tuple defs or
  modifying RHS, and collapsing pair projections via `ipra_pair_simp`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs true
set_option linter.unusedVariables true

namespace LeanProofs.IPRA.EvalTactics

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.RewriteTactics
open Lean Elab Tactic Meta

/-! ## Helpers for Definition / Rule Classification -/

private def resolveBareDefIdent? (stx : TSyntax ``Lean.Parser.Tactic.simpLemma) :
    MetaM (Option Name) := do
  match stx with
  | `(Lean.Parser.Tactic.simpLemma| $t:term) =>
    if t.raw.isIdent then
      try
        let nm ← Lean.resolveGlobalConstNoOverloadCore t.raw.getId
        let env ← getEnv
        if let some (.defnInfo _) := env.find? nm then
          if !(← Meta.isInstance nm) then
            return some nm
        return none
      catch _ =>
        return none
    else
      return none
  | _ => return none

private def splitEvalUserArgs (userLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) :
    MetaM (NameSet × Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) := do
  let mut defs : NameSet := {}
  let mut nonDefs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma) := #[]
  for s in userLs do
    if let some d ← resolveBareDefIdent? s then
      defs := defs.insert d
    else
      nonDefs := nonDefs.push s
  return (defs, nonDefs)

private partial def instSlotsRHS (n : Expr) (vals : Array Expr) (t : Tmpl) (depth : Nat := 0) :
    MetaM Expr := do
  let effN ← mkAddN n depth
  let ptmN := mkApp (mkConst ``LeanProofs.ConciseIPRA.PTm) effN
  let ztN := mkApp (mkConst ``LeanProofs.IPRA.ZT) effN
  let fmN := mkApp2 (mkConst ``LeanProofs.ConciseIPRA.Fm) (mkConst ``LeanProofs.ConciseIPRA.PTm) effN
  match t with
  | .slot idx => pure vals[idx]!
  | .bvar idx =>
    let jFin ← mkBVarFin n depth idx
    mkAppOptM ``LeanProofs.ConciseIPRA.Syn.var
      #[some (mkConst ``LeanProofs.ConciseIPRA.PTm), none, some effN, some jFin]
  | .all body =>
    let bE ← instSlotsRHS n vals body (depth + 1)
    mkAppOptM ``LeanProofs.ConciseIPRA.Fm.all
      #[some (mkConst ``LeanProofs.ConciseIPRA.PTm), some effN, some bE]
  | .ex body =>
    let bE ← instSlotsRHS n vals body (depth + 1)
    mkAppOptM ``LeanProofs.ConciseIPRA.Fm.ex
      #[some (mkConst ``LeanProofs.ConciseIPRA.PTm), some effN, some bE]
  | .vecEmpty => mkAppOptM ``Matrix.vecEmpty #[some ptmN]
  | .vecCons h tl =>
    let hE ← instSlotsRHS n vals h depth
    let tlE ← instSlotsRHS n vals tl depth
    mkAppM ``Matrix.vecCons #[hE, tlE]
  | .app fn specs =>
    let optArgs ← specs.mapM fun
      | .infer => pure none
      | .arity => pure (some effN)
      | .tyTm => pure (some ptmN)
      | .tyZt => pure (some ztN)
      | .tyFm => pure (some fmN)
      | .fixed e => pure (some e)
      | .sub s => do pure (some (← instSlotsRHS n vals s depth))
    mkAppOptM fn optArgs

private def isDefEqSlot (a b : Expr) : MetaM Bool := do
  if a == b then return true
  let a ← if a.hasExprMVar then instantiateMVars a else pure a
  let b ← if b.hasExprMVar then instantiateMVars b else pure b
  if a == b then return true
  withTransparency .reducible (isDefEq a b)

/-! ## `ipra_pair_simp`: Memoized Single-Pass Pair Projection Collapser -/

private structure PairState where
  cache        : Std.HashMap Expr (Option (Expr × Expr)) := {}
  unfoldDefs   : NameSet := {}
  withPairs    : Array (Expr × Expr × Expr × Expr) := #[]
  slots        : Array (Expr × Expr × Expr) := #[]
  changedCount : Nat := 0
  n            : Expr
  Γ            : Expr

private abbrev PairM := StateRefT PairState MetaM

private partial def peelFinIdx? (e : Expr) : MetaM (Option Nat) := do
  let e ← instantiateMVars e
  if e.isAppOfArity ``OfNat.ofNat 3 then
    return (← whnf e.getAppArgs[1]!).rawNatLit?
  else if e.isAppOfArity ``Fin.mk 3 then
    return (← whnf e.getAppArgs[1]!).rawNatLit?
  else if e.isAppOfArity ``Fin.succ 2 then
    return (← peelFinIdx? e.getAppArgs[1]!).map (· + 1)
  else if e.isAppOfArity ``Fin.castSucc 2 then
    peelFinIdx? e.getAppArgs[1]!
  else
    let eW ← whnf e
    if eW.isAppOfArity ``Fin.mk 3 then
      return (← whnf eW.getAppArgs[1]!).rawNatLit?
    return none

private partial def lookupVecCons? (vec : Expr) (idx : Nat) : Option Expr :=
  if vec.isAppOfArity ``Matrix.vecCons 4 then
    let args := vec.getAppArgs
    match idx with
    | 0 => some args[2]!
    | k + 1 => lookupVecCons? args[3]! k
  else
    none

private partial def reduceVecEntry (e : Expr) : MetaM Expr := do
  match e with
  | .app fn idxExpr =>
    let some idx ← peelFinIdx? idxExpr | return e
    let mut curFn := fn
    let mut curIdx := idx
    for _ in [:16] do
      if let .lam _ _ (.app innerFn (.app (.const ``Fin.succ _) (.bvar 0))) _ := curFn then
        curFn := innerFn
        curIdx := curIdx + 1
      else
        break
    if let some v := lookupVecCons? curFn curIdx then
      return v
    return e
  | _ => return e

private partial def exposePair? (unfoldDefs : NameSet) (e : Expr) (fuel : Nat := 8) :
    MetaM (Option (Expr × Expr)) := do
  if fuel == 0 then return none
  if e.isAppOfArity ``LeanProofs.IPRA.pairT 3 then
    let args := e.getAppArgs
    return some (args[1]!, args[2]!)
  let eW ← whnfR e
  if eW.isAppOfArity ``LeanProofs.IPRA.pairT 3 then
    let args := eW.getAppArgs
    return some (args[1]!, args[2]!)
  if let some val ← unfoldLocalLetOnce? e then
    return ← exposePair? unfoldDefs val (fuel - 1)
  if let some fnName := e.getAppFn.constName? then
    if unfoldDefs.contains fnName then
      if let some e' ← Meta.unfoldDefinition? e then
        return ← exposePair? unfoldDefs e' (fuel - 1)
    else if e.isAppOfArity ``LeanProofs.IPRA.pairVector 3 then
      let kW ← whnf e.getAppArgs[1]!
      let kNat? := kW.rawNatLit? <|> kW.nat?
      if let some kNat := kNat? then
        if kNat > 0 then
          if let some e' ← Meta.unfoldDefinition? e then
            if e'.isAppOfArity ``LeanProofs.IPRA.pairT 3 then
              let headClean ← reduceVecEntry e'.getAppArgs[1]!
              let tailRaw := e'.getAppArgs[2]!
              let tailClean ← do
                if tailRaw.isAppOfArity ``LeanProofs.IPRA.pairVector 3 then
                  let ktW ← whnf tailRaw.getAppArgs[1]!
                  if (ktW.rawNatLit? <|> ktW.nat?) == some 0 then
                    if let some tU ← Meta.unfoldDefinition? tailRaw then
                      reduceVecEntry tU
                    else
                      pure tailRaw
                  else
                    pure tailRaw
                else
                  pure tailRaw
              return some (headClean, tailClean)
            return ← exposePair? unfoldDefs e' (fuel - 1)
  return none

private def findWithPair? (withPairs : Array (Expr × Expr × Expr × Expr)) (inner : Expr) :
    MetaM (Option (Expr × Expr × Expr)) := do
  for (z, a, b, hz) in withPairs do
    if ← withNewMCtxDepth (isDefEqSafe inner z) then
      return some (a, b, hz)
  return none

private partial def reduceProj? (e : Expr) : PairM (Option (Expr × Expr)) := do
  let st ← get
  if let some cached := st.cache[e]? then
    return cached
  let checkTarget := do
    if e.isAppOfArity ``LeanProofs.IPRA.fstT 2 || e.isAppOfArity ``LeanProofs.IPRA.sndT 2 then
      return e
    let eW ← whnfR e
    if eW != e && (eW.isAppOfArity ``LeanProofs.IPRA.fstT 2 || eW.isAppOfArity ``LeanProofs.IPRA.sndT 2) then
      return eW
    return e
  let target ← checkTarget
  let isFst := target.isAppOfArity ``LeanProofs.IPRA.fstT 2
  let isSnd := !isFst && target.isAppOfArity ``LeanProofs.IPRA.sndT 2
  unless isFst || isSnd do
    modify fun s => { s with cache := s.cache.insert e none }
    return none
  let inner := target.getAppArgs[1]!
  let res0 : Option (Expr × Expr) ← do
    let stNow ← get
    if let some (a, b) ← exposePair? stNow.unfoldDefs inner then
      let projVal := if isFst then a else b
      let thmName := if isFst then ``LeanProofs.IPRA.fst_pair else ``LeanProofs.IPRA.snd_pair
      let pf0 ← mkAppOptM thmName #[some stNow.n, some stNow.Γ, some a, some b]
      pure (some (projVal, pf0))
    else if let some (val, pfInner) ← reduceProj? inner then
      let st2 ← get
      if let some (a, b) ← exposePair? st2.unfoldDefs val then
        let projVal := if isFst then a else b
        let elimName := if isFst then ``LeanProofs.ConciseIPRA.Prf.fstE else ``LeanProofs.ConciseIPRA.Prf.sndE
        let pf0 ← mkAppOptM elimName #[some st2.n, some st2.Γ, some inner, some a, some b, some pfInner]
        pure (some (projVal, pf0))
      else if let some (a, b, hz) ← findWithPair? st2.withPairs val then
        let projVal := if isFst then a else b
        let pfChain ← mkAppM ``LeanProofs.ConciseIPRA.Prf.eqTrans #[pfInner, hz]
        let elimName := if isFst then ``LeanProofs.ConciseIPRA.Prf.fstE else ``LeanProofs.ConciseIPRA.Prf.sndE
        let pf0 ← mkAppOptM elimName #[some st2.n, some st2.Γ, some inner, some a, some b, some pfChain]
        pure (some (projVal, pf0))
      else
        pure none
    else if let some (a, b, hz) ← findWithPair? stNow.withPairs inner then
      let projVal := if isFst then a else b
      let elimName := if isFst then ``LeanProofs.ConciseIPRA.Prf.fstE else ``LeanProofs.ConciseIPRA.Prf.sndE
      let pf0 ← mkAppOptM elimName #[some stNow.n, some stNow.Γ, some inner, some a, some b, some hz]
      pure (some (projVal, pf0))
    else
      pure none
  let finalRes ← match res0 with
    | none => pure none
    | some (val0, pf0) =>
      if let some (val1, pf1) ← reduceProj? val0 then
        let pfTrans ← mkAppM ``LeanProofs.ConciseIPRA.Prf.eqTrans #[pf0, pf1]
        pure (some (val1, pfTrans))
      else
        pure (some (val0, pf0))
  modify fun s => { s with cache := s.cache.insert e finalRes }
  return finalRes

private def findOrAddPairSlot (lhs rhs pf : Expr) (isChange : Bool) : PairM Nat := do
  let st ← get
  if isChange then
    set { st with changedCount := st.changedCount + 1 }
  let st ← get
  for i in [:st.slots.size] do
    let (sl, sr, _) := st.slots[i]!
    if (← withNewMCtxDepth (isDefEqSlot lhs sl)) && (← withNewMCtxDepth (isDefEqSlot rhs sr)) then
      return i
  let idx := st.slots.size
  set { st with slots := st.slots.push (lhs, rhs, pf) }
  return idx

private def allocPairRefl (e : Expr) : PairM Nat := do
  let st ← get
  let refl ← mkAppOptM ``LeanProofs.ConciseIPRA.Prf.eqRefl
    #[some (mkConst ``LeanProofs.ConciseIPRA.PTm), none, some (mkConst ``LeanProofs.ConciseIPRA.PRAAx),
      some st.n, some st.Γ, some e]
  findOrAddPairSlot e e refl false

private partial def collectVecLiteral (onTm : Expr → PairM Tmpl) (v : Expr) : PairM (Option Tmpl) := do
  if v.isAppOfArity ``Matrix.vecEmpty 1 then
    return some .vecEmpty
  else if v.isAppOfArity ``Matrix.vecCons 4 then
    let a := v.getAppArgs
    let ht ← onTm a[2]!
    let some tt ← collectVecLiteral onTm a[3]! | return none
    return some (.vecCons ht tt)
  else
    return none

private def collectClassifyApp (e : Expr)
    (onTm : Expr → PairM Tmpl)
    (onZt : Expr → PairM Tmpl)
    (onFm : Expr → PairM Tmpl) : PairM (Option Tmpl) := do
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
            let some vt ← collectVecLiteral onTm arg | return none
            specs := specs.push (.sub vt)
          else
            if hasAnyFVar depVars pDecl.type then return none
            specs := specs.push (.fixed arg)
    unless hasArityDep do return none
    return some (.app fnName specs)

private def tmLeafSlot (e : Expr) : PairM Tmpl := do
  if let some (val, pf) ← reduceProj? e then
    return .slot (← findOrAddPairSlot e val pf true)
  return .slot (← allocPairRefl e)

mutual

private partial def collectTm (e : Expr) : PairM Tmpl := do
  if let some (val, pf) ← reduceProj? e then
    return .slot (← findOrAddPairSlot e val pf true)
  let ck ← get
  if let some res ← collectClassifyApp e collectTm collectZt collectFm then
    if (← get).changedCount > ck.changedCount then
      return res
  modify fun s => { s with slots := ck.slots, changedCount := ck.changedCount }
  return .slot (← allocPairRefl e)

private partial def collectZt (e : Expr) : PairM Tmpl := do
  let ck ← get
  if let some res ← collectClassifyApp e collectTm collectZt collectFm then
    if (← get).changedCount > ck.changedCount then
      return res
  modify fun s => { s with slots := ck.slots, changedCount := ck.changedCount }
  let eW ← whnfR e
  if let some res ← collectClassifyApp eW collectTm collectZt collectFm then
    if (← get).changedCount > ck.changedCount then
      return res
  modify fun s => { s with slots := ck.slots, changedCount := ck.changedCount }
  let ePos ← mkAppM ``LeanProofs.IPRA.ZT.pos #[e]
  let eNeg ← mkAppM ``LeanProofs.IPRA.ZT.neg #[e]
  let posT ← tmLeafSlot ePos
  let negT ← tmLeafSlot eNeg
  return .app ``LeanProofs.IPRA.ZT.mk #[.arity, .sub posT, .sub negT]

private partial def collectFm (e : Expr) : PairM Tmpl := do
  let ck ← get
  if let some res ← collectClassifyApp e collectTm collectZt collectFm then
    return res
  modify fun s => { s with slots := ck.slots, changedCount := ck.changedCount }
  if e.isAppOfArity ``LeanProofs.ConciseIPRA.Fm.all 3 ||
     e.isAppOfArity ``LeanProofs.ConciseIPRA.Fm.ex 3 then
    if let some tmpl ← liftM (rearityClosedFm' ck.n ck.n 0 e) then
      return tmpl
  if let some e' ← unfoldLocalLetOnce? e then
    if let some res ← collectClassifyApp e' collectTm collectZt collectFm then
      return res
    modify fun s => { s with slots := ck.slots, changedCount := ck.changedCount }
    if e'.isAppOfArity ``LeanProofs.ConciseIPRA.Fm.all 3 ||
       e'.isAppOfArity ``LeanProofs.ConciseIPRA.Fm.ex 3 then
      if let some tmpl ← liftM (rearityClosedFm' ck.n ck.n 0 e') then
        return tmpl
  throwError "ipra_pair_simp: cannot traverse formula `{e}`"
where
  rearityClosedFm' (nBase nEff : Expr) (depth : Nat) (f : Expr) : MetaM (Option Tmpl) := do
    if f.isAppOfArity ``LeanProofs.ConciseIPRA.Fm.all 3 then
      let body := f.getAppArgs[2]!
      let nNext ← mkAddN nEff 1
      let some bt ← rearityClosedFm' nBase nNext (depth + 1) body | return none
      return some (.all bt)
    if f.isAppOfArity ``LeanProofs.ConciseIPRA.Fm.ex 3 then
      let body := f.getAppArgs[2]!
      let nNext ← mkAddN nEff 1
      let some bt ← rearityClosedFm' nBase nNext (depth + 1) body | return none
      return some (.ex bt)
    let fn := f.getAppFn
    let some fnName := fn.constName? | return none
    if isOpaqueSyntaxHead fnName then return none
    let args := f.getAppArgs
    if fnName == ``LeanProofs.IPRA.ZT.pos || fnName == ``LeanProofs.IPRA.ZT.neg then
      if let some last := args.back? then
        if last.getAppFn.constName?.isNone then return none
    let fnConst ← getConstInfo fnName
    let fnTy := fnConst.instantiateTypeLevelParams fn.constLevels!
    forallBoundedTelescope fnTy (some args.size) fun params body => do
      if params.size != args.size then return none
      let arityParam? ← findArityParam? params body
      let mut depVars : FVarIdSet := {}
      if let some ap := arityParam? then depVars := depVars.insert ap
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
          | .tm | .zt | .fm => return none
          | .other =>
            if ← isPTmVecLiteral nEff arg then return none
            if hasAnyFVar depVars pDecl.type then return none
            if nBase.isFVar && (arg.containsFVar nBase.fvarId! || argTy.containsFVar nBase.fvarId!) then
              return none
            specs := specs.push (.fixed arg)
      return some (.app fnName specs)

end

private def harvestWithPairs (n Γ : Expr) (unfoldDefs : NameSet)
    (withStx? : Option (Syntax.TSepArray `term ",")) :
    TacticM (Array (Expr × Expr × Expr × Expr)) := do
  let some es := withStx? | return #[]
  es.getElems.mapM fun eStx => do
    let e0 ← elabTerm eStx none
    let (eExpr, instMVars) ← instantiatePrfRule m!"`with` derivation `{eStx}`" e0
    let eqFm ← checkPrfExpr m!"`with` derivation `{eStx}`" eExpr n Γ
    let (l, r) ← parseEqFormula m!"`with` derivation `{eStx}`" eqFm
    synthDeferredInsts instMVars
    let l ← instantiateMVars l
    let r ← instantiateMVars r
    let eExpr ← instantiateMVars eExpr
    if eExpr.hasExprMVar then
      throwError "ipra_pair_simp: `with` derivation `{eStx}` has unassigned metavariables"
    if let some (a, b) ← exposePair? unfoldDefs r then
      return (l, a, b, eExpr)
    else if let some (a, b) ← exposePair? unfoldDefs l then
      let symmPf ← mkAppM ``LeanProofs.ConciseIPRA.Prf.eqSymm #[eExpr]
      return (r, a, b, symmPf)
    else
      throwError "ipra_pair_simp: `with` derivation `{eStx}` must equate a term with a `pairT a b`, got `{eqFm}`"

private def reduceTermPairs (goal : MVarId) (n Γ term : Expr)
    (unfoldDefs : NameSet) (withPairs : Array (Expr × Expr × Expr × Expr))
    (userLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) :
    TacticM (Option (Expr × Expr)) := do
  let initSt : PairState := { unfoldDefs, withPairs, n, Γ }
  let (tmpl, finalSt) ← goal.withContext ((collectTm term).run initSt)
  if finalSt.changedCount == 0 then
    return none
  let k := finalSt.slots.size
  let (tTmpl, reduced, vecExpr, hlTy, hrTy) ← goal.withContext do
    let tTmpl ← materialize k tmpl
    let rhsVals := finalSt.slots.map (·.2.1)
    let reduced ← instSlotsRHS n rhsVals tmpl
    let vecExpr ← mkEqPairVec n Γ finalSt.slots
    let (lhsFn, rhsFn) ← mkLhsRhsFns k vecExpr
    let hlTy ← mkEq (← mkAppM ``LeanProofs.ConciseIPRA.Syn.subst #[lhsFn, tTmpl]) term
    let hrTy ← mkEq (← mkAppM ``LeanProofs.ConciseIPRA.Syn.subst #[rhsFn, tTmpl]) reduced
    return (tTmpl, reduced, vecExpr, hlTy, hrTy)
  let hlPf ← proveSubstEq goal hlTy m!"ipra_pair_simp (lhs)" userLs
  let hrPf ← proveSubstEq goal hrTy m!"ipra_pair_simp (rhs)" userLs
  let pf ← goal.withContext do
    mkAppM ``LeanProofs.IPRA.RewriteTactics.eqCongrPairs_of_eq #[tTmpl, vecExpr, hlPf, hrPf]
  return some (reduced, pf)

private def reduceFmPairsAt (goal : MVarId) (hypId : Ident) (n Γ : Expr)
    (unfoldDefs : NameSet) (withPairs : Array (Expr × Expr × Expr × Expr))
    (userLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) : TacticM Bool := do
  let targetFm ← goal.withContext do
    let ldecl ← getLocalDeclFromUserName hypId.getId
    checkPrfExpr m!"hypothesis `{hypId.getId}`" ldecl.toExpr n Γ
  let initSt : PairState := { unfoldDefs, withPairs, n, Γ }
  let (tmpl, finalSt) ← goal.withContext ((collectFm targetFm).run initSt)
  if finalSt.changedCount == 0 then
    return false
  let k := finalSt.slots.size
  let (φTmpl, newFm, vecExpr, hsTy, hdTy) ← goal.withContext do
    let φTmpl ← materialize k tmpl
    let rhsVals := finalSt.slots.map (·.2.1)
    let newFm ← instSlotsRHS n rhsVals tmpl
    let vecExpr ← mkEqPairVec n Γ finalSt.slots
    let (lhsFn, rhsFn) ← mkLhsRhsFns k vecExpr
    let hsTy ← mkEq (← mkAppM ``LeanProofs.ConciseIPRA.Fm.subst #[φTmpl, lhsFn]) targetFm
    let hdTy ← mkEq (← mkAppM ``LeanProofs.ConciseIPRA.Fm.subst #[φTmpl, rhsFn]) newFm
    return (φTmpl, newFm, vecExpr, hsTy, hdTy)
  let hsPf ← proveSubstEq goal hsTy m!"ipra_pair_simp (source)" userLs
  let hdPf ← proveSubstEq goal hdTy m!"ipra_pair_simp (target)" userLs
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
  return true

def tryPairSimpCore (goal : MVarId) (atHyp? : Option Ident)
    (withStx? : Option (Syntax.TSepArray `term ","))
    (unfoldDefs : NameSet) (userLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) :
    TacticM Bool := do
  let (_, n, Γ, phi) ← parsePrfGoal goal
  let withPairs ← goal.withContext (harvestWithPairs n Γ unfoldDefs withStx?)
  if let some hypId := atHyp? then
    return ← reduceFmPairsAt goal hypId n Γ unfoldDefs withPairs userLs
  let (lhs, rhs) ← goal.withContext (parseEqFormula m!"goal" phi)
  if ← goal.withContext (withNewMCtxDepth (isDefEqSafe lhs rhs)) then
    let pf ← goal.withContext do
      mkAppOptM ``LeanProofs.ConciseIPRA.Prf.eqRefl
        #[some (mkConst ``LeanProofs.ConciseIPRA.PTm), none, some (mkConst ``LeanProofs.ConciseIPRA.PRAAx),
          some n, some Γ, some lhs]
    goal.assign pf
    replaceMainGoal []
    return true
  let lhsRes? ← reduceTermPairs goal n Γ lhs unfoldDefs withPairs userLs
  if let some (lhs', pfLhs) := lhsRes? then
    if ← goal.withContext (withNewMCtxDepth (isDefEqSafe lhs' rhs)) then
      goal.assign pfLhs
      replaceMainGoal []
      return true
  let rhsRes? ← reduceTermPairs goal n Γ rhs unfoldDefs withPairs userLs
  match lhsRes?, rhsRes? with
  | none, none => return false
  | some (lhs', pfLhs), none =>
    let newGoalTy ← goal.withContext do
      let eqFm ← mkAppM ``LeanProofs.ConciseIPRA.Fm.eq #[lhs', rhs]
      mkAppOptM ``LeanProofs.ConciseIPRA.Prf
        #[some (mkConst ``LeanProofs.ConciseIPRA.PTm), none, some (mkConst ``LeanProofs.ConciseIPRA.PRAAx),
          some n, some Γ, some eqFm]
    let newGoal ← goal.withContext (mkFreshExprMVar newGoalTy)
    let proof ← goal.withContext (mkAppM ``LeanProofs.ConciseIPRA.Prf.eqTrans #[pfLhs, newGoal])
    goal.assign proof
    replaceMainGoal [newGoal.mvarId!]
    return true
  | none, some (rhs', pfRhs) =>
    if ← goal.withContext (withNewMCtxDepth (isDefEqSafe lhs rhs')) then
      let proof ← goal.withContext (mkAppM ``LeanProofs.ConciseIPRA.Prf.eqSymm #[pfRhs])
      goal.assign proof
      replaceMainGoal []
      return true
    let newGoalTy ← goal.withContext do
      let eqFm ← mkAppM ``LeanProofs.ConciseIPRA.Fm.eq #[lhs, rhs']
      mkAppOptM ``LeanProofs.ConciseIPRA.Prf
        #[some (mkConst ``LeanProofs.ConciseIPRA.PTm), none, some (mkConst ``LeanProofs.ConciseIPRA.PRAAx),
          some n, some Γ, some eqFm]
    let newGoal ← goal.withContext (mkFreshExprMVar newGoalTy)
    let proof ← goal.withContext do
      let symmRhs ← mkAppM ``LeanProofs.ConciseIPRA.Prf.eqSymm #[pfRhs]
      mkAppM ``LeanProofs.ConciseIPRA.Prf.eqTrans #[newGoal, symmRhs]
    goal.assign proof
    replaceMainGoal [newGoal.mvarId!]
    return true
  | some (lhs', pfLhs), some (rhs', pfRhs) =>
    if ← goal.withContext (withNewMCtxDepth (isDefEqSafe lhs' rhs')) then
      let proof ← goal.withContext do
        let symmRhs ← mkAppM ``LeanProofs.ConciseIPRA.Prf.eqSymm #[pfRhs]
        mkAppM ``LeanProofs.ConciseIPRA.Prf.eqTrans #[pfLhs, symmRhs]
      goal.assign proof
      replaceMainGoal []
      return true
    let newGoalTy ← goal.withContext do
      let eqFm ← mkAppM ``LeanProofs.ConciseIPRA.Fm.eq #[lhs', rhs']
      mkAppOptM ``LeanProofs.ConciseIPRA.Prf
        #[some (mkConst ``LeanProofs.ConciseIPRA.PTm), none, some (mkConst ``LeanProofs.ConciseIPRA.PRAAx),
          some n, some Γ, some eqFm]
    let newGoal ← goal.withContext (mkFreshExprMVar newGoalTy)
    let proof ← goal.withContext do
      let symmRhs ← mkAppM ``LeanProofs.ConciseIPRA.Prf.eqSymm #[pfRhs]
      let tail ← mkAppM ``LeanProofs.ConciseIPRA.Prf.eqTrans #[newGoal, symmRhs]
      mkAppM ``LeanProofs.ConciseIPRA.Prf.eqTrans #[pfLhs, tail]
    goal.assign proof
    replaceMainGoal [newGoal.mvarId!]
    return true

def runPairSimp (goal : MVarId) (atHyp? : Option Ident)
    (withStx? : Option (Syntax.TSepArray `term ","))
    (userLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) : TacticM Unit := do
  let (unfoldDefs, _) ← goal.withContext (splitEvalUserArgs userLs)
  let changed ← tryPairSimpCore goal atHyp? withStx? unfoldDefs userLs
  unless changed do
    throwError "ipra_pair_simp: no pair projections to simplify"

/-! ## `ipra_eval`: Head Unwrap + LHS Substitution Push + Pair Collapse -/

private def mkPTmVec (n : Expr) (elems : Array Expr) : MetaM Expr := do
  let ptmN := mkApp (mkConst ``LeanProofs.ConciseIPRA.PTm) n
  let mut acc ← mkAppOptM ``Matrix.vecEmpty #[some ptmN]
  for elem in elems.reverse do
    acc ← mkAppM ``Matrix.vecCons #[elem, acc]
  return acc

private def checkZeroOrSucc? (arg : Expr) : MetaM (Option (Option Expr)) := do
  if arg.isAppOfArity ``LeanProofs.ConciseIPRA.PTm.zero 1 then
    return some none
  if arg.isAppOfArity ``LeanProofs.ConciseIPRA.PTm.succ 2 then
    return some (some arg.getAppArgs[1]!)
  let argW ← whnfR arg
  if argW.isAppOfArity ``LeanProofs.ConciseIPRA.PTm.zero 1 then
    return some none
  if argW.isAppOfArity ``LeanProofs.ConciseIPRA.PTm.succ 2 then
    return some (some argW.getAppArgs[1]!)
  return none

private def matchHeadTheorem? (unfoldDefs : NameSet) (n Γ curLhs : Expr) :
    MetaM (Option Expr) := do
  let unfoldSym? (f : Expr) : MetaM Expr := do
    if let some fn := f.getAppFn.constName? then
      if unfoldDefs.contains fn then
        if let some f' ← Meta.unfoldDefinition? f then
          return f'
    return f
  if curLhs.isAppOfArity ``LeanProofs.IPRA.ap1 3 then
    let a := curLhs.getAppArgs[2]!
    let f ← unfoldSym? curLhs.getAppArgs[1]!
    if f.isAppOfArity ``LeanProofs.IPRA.PTm.toPR 2 then
      let fArgs := f.getAppArgs
      let ts ← mkPTmVec n #[a]
      return some (← mkAppOptM ``LeanProofs.IPRA.toPR_eq #[some n, some Γ, some fArgs[0]!, some fArgs[1]!, some ts])
    if f.isAppOfArity ``LeanProofs.IPRA.rec1 2 then
      let c := f.getAppArgs[0]!
      let step := f.getAppArgs[1]!
      if let some succArg? ← checkZeroOrSucc? a then
        match succArg? with
        | none => return some (← mkAppOptM ``LeanProofs.IPRA.rec1_zero #[some n, some Γ, some c, some step])
        | some y => return some (← mkAppOptM ``LeanProofs.IPRA.rec1_succ #[some n, some Γ, some c, some step, some y])
  else if curLhs.isAppOfArity ``LeanProofs.IPRA.ap2 4 then
    let a := curLhs.getAppArgs[2]!
    let b := curLhs.getAppArgs[3]!
    let f ← unfoldSym? curLhs.getAppArgs[1]!
    if f.isAppOfArity ``LeanProofs.IPRA.PTm.toPR 2 then
      let fArgs := f.getAppArgs
      let ts ← mkPTmVec n #[a, b]
      return some (← mkAppOptM ``LeanProofs.IPRA.toPR_eq #[some n, some Γ, some fArgs[0]!, some fArgs[1]!, some ts])
    if f.isAppOfArity ``LeanProofs.IPRA.rec2 2 then
      let base := f.getAppArgs[0]!
      let step := f.getAppArgs[1]!
      if let some succArg? ← checkZeroOrSucc? a then
        match succArg? with
        | none => return some (← mkAppOptM ``LeanProofs.IPRA.rec2_zero #[some n, some Γ, some base, some step, some b])
        | some y => return some (← mkAppOptM ``LeanProofs.IPRA.rec2_succ #[some n, some Γ, some base, some step, some y, some b])
  else if curLhs.isAppOfArity ``LeanProofs.IPRA.ap3 5 then
    let a := curLhs.getAppArgs[2]!
    let b := curLhs.getAppArgs[3]!
    let c := curLhs.getAppArgs[4]!
    let f ← unfoldSym? curLhs.getAppArgs[1]!
    if f.isAppOfArity ``LeanProofs.IPRA.PTm.toPR 2 then
      let fArgs := f.getAppArgs
      let ts ← mkPTmVec n #[a, b, c]
      return some (← mkAppOptM ``LeanProofs.IPRA.toPR_eq #[some n, some Γ, some fArgs[0]!, some fArgs[1]!, some ts])
  else if curLhs.isAppOfArity ``LeanProofs.ConciseIPRA.PTm.app 4 then
    let k := curLhs.getAppArgs[1]!
    let ts := curLhs.getAppArgs[3]!
    let f ← unfoldSym? curLhs.getAppArgs[2]!
    if f.isAppOfArity ``LeanProofs.IPRA.PTm.toPR 2 then
      let fArgs := f.getAppArgs
      return some (← mkAppOptM ``LeanProofs.IPRA.toPR_eq #[some n, some Γ, some fArgs[0]!, some fArgs[1]!, some ts])
    if f.isAppOfArity ``LeanProofs.IPRA.recDef 3 then
      let fArgs := f.getAppArgs
      let base := fArgs[1]!
      let step := fArgs[2]!
      let _ := k
      let hdAndTl? := match ts with
        | .lam _ _ (.app (.app (.app (.app (.app (.const ``Fin.cases _) _) _) z) s) (.bvar 0)) _ =>
          some (false, z, s)
        | _ =>
          if ts.isAppOfArity ``Fin.cases 4 then
            let a := ts.getAppArgs; some (false, a[2]!, a[3]!)
          else if ts.isAppOfArity ``Matrix.vecCons 4 then
            let a := ts.getAppArgs; some (true, a[2]!, a[3]!)
          else
            none
      if let some (isVec, hd, tl) := hdAndTl? then
        if let some succArg? ← checkZeroOrSucc? hd then
          let kPred := fArgs[0]!
          match isVec, succArg? with
          | true, none =>
            return some (← mkAppOptM ``LeanProofs.IPRA.rec_zero_vecCons #[some n, some Γ, some kPred, some base, some step, some tl])
          | true, some y =>
            return some (← mkAppOptM ``LeanProofs.IPRA.rec_succ_vecCons #[some n, some Γ, some kPred, some base, some step, some y, some tl])
          | false, none =>
            return some (← mkAppOptM ``LeanProofs.IPRA.rec_zero #[some n, some Γ, some kPred, some base, some step, some tl])
          | false, some y =>
            return some (← mkAppOptM ``LeanProofs.IPRA.rec_succ #[some n, some Γ, some kPred, some base, some step, some y, some tl])
  else if curLhs.isAppOfArity ``LeanProofs.IPRA.sim₁ 8 || curLhs.isAppOfArity ``LeanProofs.IPRA.sim₂ 8 then
    let isOne := curLhs.isAppOfArity ``LeanProofs.IPRA.sim₁ 8
    let args := curLhs.getAppArgs
    let k := args[1]!
    let b₁ := args[2]!
    let b₂ := args[3]!
    let s₁ := args[4]!
    let s₂ := args[5]!
    let y := args[6]!
    let xs := args[7]!
    if let some succArg? ← checkZeroOrSucc? y then
      match isOne, succArg? with
      | true, none =>
        return some (← mkAppOptM ``LeanProofs.IPRA.sim₁_zero #[some n, some Γ, some k, some b₁, some b₂, some s₁, some s₂, some xs])
      | true, some y' =>
        return some (← mkAppOptM ``LeanProofs.IPRA.sim₁_succ #[some n, some Γ, some k, some b₁, some b₂, some s₁, some s₂, some xs, some y'])
      | false, none =>
        return some (← mkAppOptM ``LeanProofs.IPRA.sim₂_zero #[some n, some Γ, some k, some b₁, some b₂, some s₁, some s₂, some xs])
      | false, some y' =>
        return some (← mkAppOptM ``LeanProofs.IPRA.sim₂_succ #[some n, some Γ, some k, some b₁, some b₂, some s₁, some s₂, some xs, some y'])
  return none

private def isHeadStopName (fn : Name) : Bool :=
  fn == ``LeanProofs.IPRA.pairT || fn == ``LeanProofs.IPRA.fstT || fn == ``LeanProofs.IPRA.sndT ||
  fn == ``LeanProofs.IPRA.ap1 || fn == ``LeanProofs.IPRA.ap2 || fn == ``LeanProofs.IPRA.ap3 ||
  fn == ``LeanProofs.ConciseIPRA.PTm.app || fn == ``LeanProofs.IPRA.inst2 || fn == ``LeanProofs.IPRA.inst3 ||
  fn == ``LeanProofs.IPRA.sim₁ || fn == ``LeanProofs.IPRA.sim₂

private def runLhsHeadUnwrap (goal : MVarId) (n Γ : Expr) (unfoldDefs : NameSet) :
    TacticM Bool := do
  let mut curGoal := goal
  let mut changed := false
  for _ in [:6] do
    let (_, _, _, phi) ← parsePrfGoal curGoal
    let (curLhs, curRhs) ← curGoal.withContext (parseEqFormula m!"goal" phi)
    let headRes? ← curGoal.withContext (matchHeadTheorem? unfoldDefs n Γ curLhs)
    if let some hHead := headRes? then
      let headFm ← curGoal.withContext (checkPrfExpr m!"head equation" hHead n Γ)
      let (_, mid) ← curGoal.withContext (parseEqFormula m!"head equation" headFm)
      let newGoalTy ← curGoal.withContext do
        let eqFm ← mkAppM ``LeanProofs.ConciseIPRA.Fm.eq #[mid, curRhs]
        mkAppOptM ``LeanProofs.ConciseIPRA.Prf
          #[some (mkConst ``LeanProofs.ConciseIPRA.PTm), none, some (mkConst ``LeanProofs.ConciseIPRA.PRAAx),
            some n, some Γ, some eqFm]
      let newGoal ← curGoal.withContext (mkFreshExprMVar newGoalTy)
      let proof ← curGoal.withContext (mkAppM ``LeanProofs.ConciseIPRA.Prf.eqTrans #[hHead, newGoal])
      curGoal.assign proof
      replaceMainGoal [newGoal.mvarId!]
      return true
    let unfolded? ← curGoal.withContext do
      let some fn := curLhs.getAppFn.constName? | return none
      if unfoldDefs.contains fn && !isHeadStopName fn then
        return ← Meta.unfoldDefinition? curLhs
      if curLhs.isAppOfArity ``LeanProofs.IPRA.ap1 3 ||
         curLhs.isAppOfArity ``LeanProofs.IPRA.ap2 4 ||
         curLhs.isAppOfArity ``LeanProofs.IPRA.ap3 5 then
        let args := curLhs.getAppArgs
        if let some symFn := args[1]!.getAppFn.constName? then
          if unfoldDefs.contains symFn then
            if let some f' ← Meta.unfoldDefinition? args[1]! then
              return some (mkAppN curLhs.getAppFn (args.set! 1 f'))
      if curLhs.isAppOfArity ``LeanProofs.ConciseIPRA.PTm.app 4 then
        let args := curLhs.getAppArgs
        if let some symFn := args[2]!.getAppFn.constName? then
          if unfoldDefs.contains symFn then
            if let some f' ← Meta.unfoldDefinition? args[2]! then
              return some (mkAppN curLhs.getAppFn (args.set! 2 f'))
      return none
    match unfolded? with
    | none => break
    | some curLhs' =>
      if curLhs' == curLhs then break
      let newGoalTy ← curGoal.withContext do
        let eqFm ← mkAppM ``LeanProofs.ConciseIPRA.Fm.eq #[curLhs', curRhs]
        mkAppOptM ``LeanProofs.ConciseIPRA.Prf
          #[some (mkConst ``LeanProofs.ConciseIPRA.PTm), none, some (mkConst ``LeanProofs.ConciseIPRA.PRAAx),
            some n, some Γ, some eqFm]
      curGoal ← curGoal.replaceTargetDefEq newGoalTy
      replaceMainGoal [curGoal]
      changed := true
  return changed

private def simplifyLhsSubstOnly (goal : MVarId) (n Γ curLhs curRhs : Expr)
    (nonDefLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) : TacticM (Expr × Bool) := do
  let runSimp (ls : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) : TacticM Unit := do
    try
      if ls.isEmpty then
        evalTactic (← `(tactic| simp only [
          LeanProofs.IPRA.inst2,
          LeanProofs.IPRA.inst3,
          LeanProofs.IPRA.pairVectorField,
          LeanProofs.ConciseIPRA.Syn.subst_subst,
          LeanProofs.IPRA.RewriteTactics.subst_vecCons,
          LeanProofs.IPRA.RewriteTactics.subst_vecEmpty,
          LeanProofs.IPRA.RewriteTactics.vecFun_singleton,
          Matrix.cons_val,
          Matrix.cons_val_zero,
          Matrix.cons_val_one,
          Matrix.cons_val_two,
          Matrix.head_cons,
          Matrix.tail_cons,
          Fin.isValue,
          Fin.cases_zero,
          Fin.cases_succ,
          LeanProofs.IPRA.finCases_two,
          LeanProofs.IPRA.finCases_three,
          LeanProofs.IPRA.finCases_four,
          LeanProofs.IPRA.finCases_five,
          LeanProofs.ConciseIPRA.Syn.subst_var,
          LeanProofs.ConciseIPRA.PTm.subst_zero,
          LeanProofs.ConciseIPRA.PTm.subst_succ,
          LeanProofs.ConciseIPRA.PTm.subst_app,
          LeanProofs.IPRA.PTm.subst_num,
          LeanProofs.IPRA.PTm.subst_pred,
          LeanProofs.IPRA.PTm.subst_monus,
          LeanProofs.IPRA.PTm.subst_add,
          LeanProofs.IPRA.PTm.subst_mul,
          LeanProofs.IPRA.subst_ap1,
          LeanProofs.IPRA.subst_ap2,
          LeanProofs.IPRA.subst_ap3,
          LeanProofs.IPRA.subst_pairT,
          LeanProofs.IPRA.subst_fstT,
          LeanProofs.IPRA.subst_sndT,
          LeanProofs.IPRA.subst_eqb,
          LeanProofs.IPRA.subst_sim₁,
          LeanProofs.IPRA.subst_sim₂,
          LeanProofs.IPRA.subst_pairVectorField]))
      else
        evalTactic (← `(tactic| simp only [
          LeanProofs.IPRA.inst2,
          LeanProofs.IPRA.inst3,
          LeanProofs.IPRA.pairVectorField,
          LeanProofs.ConciseIPRA.Syn.subst_subst,
          LeanProofs.IPRA.RewriteTactics.subst_vecCons,
          LeanProofs.IPRA.RewriteTactics.subst_vecEmpty,
          LeanProofs.IPRA.RewriteTactics.vecFun_singleton,
          Matrix.cons_val,
          Matrix.cons_val_zero,
          Matrix.cons_val_one,
          Matrix.cons_val_two,
          Matrix.head_cons,
          Matrix.tail_cons,
          Fin.isValue,
          Fin.cases_zero,
          Fin.cases_succ,
          LeanProofs.IPRA.finCases_two,
          LeanProofs.IPRA.finCases_three,
          LeanProofs.IPRA.finCases_four,
          LeanProofs.IPRA.finCases_five,
          LeanProofs.ConciseIPRA.Syn.subst_var,
          LeanProofs.ConciseIPRA.PTm.subst_zero,
          LeanProofs.ConciseIPRA.PTm.subst_succ,
          LeanProofs.ConciseIPRA.PTm.subst_app,
          LeanProofs.IPRA.PTm.subst_num,
          LeanProofs.IPRA.PTm.subst_pred,
          LeanProofs.IPRA.PTm.subst_monus,
          LeanProofs.IPRA.PTm.subst_add,
          LeanProofs.IPRA.PTm.subst_mul,
          LeanProofs.IPRA.subst_ap1,
          LeanProofs.IPRA.subst_ap2,
          LeanProofs.IPRA.subst_ap3,
          LeanProofs.IPRA.subst_pairT,
          LeanProofs.IPRA.subst_fstT,
          LeanProofs.IPRA.subst_sndT,
          LeanProofs.IPRA.subst_eqb,
          LeanProofs.IPRA.subst_sim₁,
          LeanProofs.IPRA.subst_sim₂,
          LeanProofs.IPRA.subst_pairVectorField,
          $ls,*]))
    catch _ =>
      pure ()
    if !(← getGoals).isEmpty then
      try
        if ls.isEmpty then
          evalTactic (← `(tactic| simp [
            LeanProofs.IPRA.inst2,
            LeanProofs.IPRA.inst3,
            LeanProofs.IPRA.pairVectorField,
            LeanProofs.ConciseIPRA.Syn.subst_subst,
            LeanProofs.IPRA.RewriteTactics.subst_vecCons,
            LeanProofs.IPRA.RewriteTactics.subst_vecEmpty,
            LeanProofs.IPRA.RewriteTactics.vecFun_singleton,
            Matrix.cons_val,
            LeanProofs.IPRA.RewriteTactics.subst_ztMk]))
        else
          evalTactic (← `(tactic| simp [
            LeanProofs.IPRA.inst2,
            LeanProofs.IPRA.inst3,
            LeanProofs.IPRA.pairVectorField,
            LeanProofs.ConciseIPRA.Syn.subst_subst,
            LeanProofs.IPRA.RewriteTactics.subst_vecCons,
            LeanProofs.IPRA.RewriteTactics.subst_vecEmpty,
            LeanProofs.IPRA.RewriteTactics.vecFun_singleton,
            Matrix.cons_val,
            LeanProofs.IPRA.RewriteTactics.subst_ztMk,
            $ls,*]))
      catch _ =>
        pure ()
  let eqPf? ← goal.withContext do
    let ptmN ← inferType curLhs
    withLocalDeclD `_evalAnchor ptmN fun anchor => do
      let eqTy ← mkEq curLhs anchor
      let st ← saveState
      let origGoals ← getGoals
      let m0 ← mkFreshExprMVar eqTy
      try
        setGoals [m0.mvarId!]
        withOptions (fun o => o.setBool `linter.unusedSimpArgs false) do
          runSimp nonDefLs
          for _ in [:4] do
            if (← getGoals).isEmpty then break
            let g :: _ := ← getGoals | break
            let gTy ← instantiateMVars (← g.getType)
            let some (_, lhsPart, _) := gTy.eq? | break
            let defs ← g.withContext (collectStuckSubstDefs lhsPart)
            if defs.isEmpty then break
            let mut curG := g
            let mut unfolded := false
            for d in defs do
              let (changed, curG') ← curG.withContext do
                let tgt ← instantiateMVars (← curG.getType)
                let some (_, curLhsPart, _) := tgt.eq? | return (false, curG)
                let res ← Lean.Meta.unfold curLhsPart d
                if res.expr != curLhsPart then
                  let newEq ← mkEq res.expr anchor
                  let rPf ← match res.proof? with
                    | some pf => mkAppM ``Eq.symm #[pf]
                    | none => mkEqRefl res.expr
                  let targetFn ← withLocalDeclD `_u ptmN fun u => do
                    mkLambdaFVars #[u] (← mkEq u anchor)
                  let eqTargets ← mkAppM ``congrArg #[targetFn, rPf]
                  let gNext ← mkFreshExprMVar newEq
                  curG.assign (← mkEqMP eqTargets gNext)
                  return (true, gNext.mvarId!)
                else
                  return (false, curG)
              if changed then
                curG := curG'
                unfolded := true
            setGoals [curG]
            if !unfolded then break
            runSimp nonDefLs
        let [gEnd] ← getGoals | do
          restoreState st
          return none
        let gEndTy ← instantiateMVars (← gEnd.getType)
        let some (_, midCur, _) := gEndTy.eq? | do
          restoreState st
          return none
        if midCur == curLhs then
          restoreState st
          return none
        let pfLam ← withLocalDeclD `_evalEnd gEndTy fun hEnd => do
          gEnd.assign hEnd
          let pf0 ← instantiateMVars m0
          mkLambdaFVars #[anchor, hEnd] pf0
        let hEq := mkApp2 pfLam midCur (← mkEqRefl midCur)
        setGoals origGoals
        return some (midCur, hEq)
      catch err =>
        restoreState st
        throw err
  match eqPf? with
  | none => return (curLhs, false)
  | some (mid', hEq) =>
    let (newGoalTy, eqTargets) ← goal.withContext do
      let ptmN ← inferType curLhs
      let eqFn ← withLocalDeclD `_t ptmN fun t => do
        let eqFm ← mkAppM ``LeanProofs.ConciseIPRA.Fm.eq #[t, curRhs]
        let prfTy ← mkAppOptM ``LeanProofs.ConciseIPRA.Prf
          #[some (mkConst ``LeanProofs.ConciseIPRA.PTm), none, some (mkConst ``LeanProofs.ConciseIPRA.PRAAx),
            some n, some Γ, some eqFm]
        mkLambdaFVars #[t] prfTy
      let eqTargets ← mkAppM ``congrArg #[eqFn, hEq]
      let newFm ← mkAppM ``LeanProofs.ConciseIPRA.Fm.eq #[mid', curRhs]
      let newGoalTy ← mkAppOptM ``LeanProofs.ConciseIPRA.Prf
        #[some (mkConst ``LeanProofs.ConciseIPRA.PTm), none, some (mkConst ``LeanProofs.ConciseIPRA.PRAAx),
          some n, some Γ, some newFm]
      return (newGoalTy, eqTargets)
    let newGoal ← goal.withContext (mkFreshExprMVar newGoalTy)
    goal.assign (← goal.withContext (mkEqMPR eqTargets newGoal))
    replaceMainGoal [newGoal.mvarId!]
    return (mid', true)

def runEval (goal : MVarId) (withStx? : Option (Syntax.TSepArray `term ","))
    (userLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) : TacticM Unit := do
  let goalTy ← goal.withContext do instantiateMVars (← whnfR (← goal.getType))
  if goalTy.isEq then
    let runMetaSimp (ls : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) : TacticM Unit := do
      withOptions (fun o => o.setBool `linter.unusedSimpArgs false) do
        try
          if ls.isEmpty then
            evalTactic (← `(tactic| simp only [
              LeanProofs.IPRA.inst2,
              LeanProofs.IPRA.inst3,
              LeanProofs.IPRA.pairVector,
              LeanProofs.IPRA.pairVectorField,
              LeanProofs.ConciseIPRA.Syn.subst_subst,
              LeanProofs.IPRA.RewriteTactics.subst_vecCons,
              LeanProofs.IPRA.RewriteTactics.subst_vecEmpty,
              LeanProofs.IPRA.RewriteTactics.vecFun_singleton,
              Matrix.cons_val,
              Matrix.cons_val_zero,
              Matrix.cons_val_one,
              Matrix.cons_val_two,
              Matrix.head_cons,
              Matrix.tail_cons,
              Fin.isValue,
              Fin.cases_zero,
              Fin.cases_succ,
              LeanProofs.IPRA.finCases_two,
              LeanProofs.IPRA.finCases_three,
              LeanProofs.IPRA.finCases_four,
              LeanProofs.IPRA.finCases_five,
              LeanProofs.ConciseIPRA.Syn.subst_var,
              LeanProofs.ConciseIPRA.PTm.subst_zero,
              LeanProofs.ConciseIPRA.PTm.subst_succ,
              LeanProofs.ConciseIPRA.PTm.subst_app,
              LeanProofs.IPRA.PTm.subst_num,
              LeanProofs.IPRA.PTm.subst_pred,
              LeanProofs.IPRA.PTm.subst_monus,
              LeanProofs.IPRA.PTm.subst_add,
              LeanProofs.IPRA.PTm.subst_mul,
              LeanProofs.IPRA.subst_ap1,
              LeanProofs.IPRA.subst_ap2,
              LeanProofs.IPRA.subst_ap3,
              LeanProofs.IPRA.subst_pairT,
              LeanProofs.IPRA.subst_fstT,
              LeanProofs.IPRA.subst_sndT,
              LeanProofs.IPRA.subst_eqb,
              LeanProofs.IPRA.subst_sim₁,
              LeanProofs.IPRA.subst_sim₂,
              LeanProofs.IPRA.subst_pairVectorField]))
          else
            evalTactic (← `(tactic| simp only [
              LeanProofs.IPRA.inst2,
              LeanProofs.IPRA.inst3,
              LeanProofs.IPRA.pairVector,
              LeanProofs.IPRA.pairVectorField,
              LeanProofs.ConciseIPRA.Syn.subst_subst,
              LeanProofs.IPRA.RewriteTactics.subst_vecCons,
              LeanProofs.IPRA.RewriteTactics.subst_vecEmpty,
              LeanProofs.IPRA.RewriteTactics.vecFun_singleton,
              Matrix.cons_val,
              Matrix.cons_val_zero,
              Matrix.cons_val_one,
              Matrix.cons_val_two,
              Matrix.head_cons,
              Matrix.tail_cons,
              Fin.isValue,
              Fin.cases_zero,
              Fin.cases_succ,
              LeanProofs.IPRA.finCases_two,
              LeanProofs.IPRA.finCases_three,
              LeanProofs.IPRA.finCases_four,
              LeanProofs.IPRA.finCases_five,
              LeanProofs.ConciseIPRA.Syn.subst_var,
              LeanProofs.ConciseIPRA.PTm.subst_zero,
              LeanProofs.ConciseIPRA.PTm.subst_succ,
              LeanProofs.ConciseIPRA.PTm.subst_app,
              LeanProofs.IPRA.PTm.subst_num,
              LeanProofs.IPRA.PTm.subst_pred,
              LeanProofs.IPRA.PTm.subst_monus,
              LeanProofs.IPRA.PTm.subst_add,
              LeanProofs.IPRA.PTm.subst_mul,
              LeanProofs.IPRA.subst_ap1,
              LeanProofs.IPRA.subst_ap2,
              LeanProofs.IPRA.subst_ap3,
              LeanProofs.IPRA.subst_pairT,
              LeanProofs.IPRA.subst_fstT,
              LeanProofs.IPRA.subst_sndT,
              LeanProofs.IPRA.subst_eqb,
              LeanProofs.IPRA.subst_sim₁,
              LeanProofs.IPRA.subst_sim₂,
              LeanProofs.IPRA.subst_pairVectorField,
              $ls,*]))
        catch _ =>
          pure ()
        if !(← getGoals).isEmpty then
          try
            if ls.isEmpty then
              evalTactic (← `(tactic| simp [
                LeanProofs.IPRA.inst2,
                LeanProofs.IPRA.inst3,
                LeanProofs.IPRA.pairVector,
                LeanProofs.IPRA.pairVectorField,
                LeanProofs.ConciseIPRA.Syn.subst_subst,
                LeanProofs.IPRA.RewriteTactics.subst_vecCons,
                LeanProofs.IPRA.RewriteTactics.subst_vecEmpty,
                LeanProofs.IPRA.RewriteTactics.vecFun_singleton,
                Matrix.cons_val]))
            else
              evalTactic (← `(tactic| simp [
                LeanProofs.IPRA.inst2,
                LeanProofs.IPRA.inst3,
                LeanProofs.IPRA.pairVector,
                LeanProofs.IPRA.pairVectorField,
                LeanProofs.ConciseIPRA.Syn.subst_subst,
                LeanProofs.IPRA.RewriteTactics.subst_vecCons,
                LeanProofs.IPRA.RewriteTactics.subst_vecEmpty,
                LeanProofs.IPRA.RewriteTactics.vecFun_singleton,
                Matrix.cons_val,
                $ls,*]))
          catch _ =>
            pure ()
        if !(← getGoals).isEmpty then
          try evalTactic (← `(tactic| rfl)) catch _ => pure ()
    runMetaSimp userLs
    return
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
  let (unfoldDefs, nonDefLs) ← goal.withContext (splitEvalUserArgs userLs)
  let headChanged ← runLhsHeadUnwrap goal n Γ unfoldDefs
  let curGoal ← getMainGoal
  let (_, _, _, phi1) ← parsePrfGoal curGoal
  let (curLhs, curRhs) ← curGoal.withContext (parseEqFormula m!"goal" phi1)
  if ← curGoal.withContext (withNewMCtxDepth (isDefEqSafe curLhs curRhs)) then
    let pf ← curGoal.withContext do
      mkAppOptM ``LeanProofs.ConciseIPRA.Prf.eqRefl
        #[some (mkConst ``LeanProofs.ConciseIPRA.PTm), none, some (mkConst ``LeanProofs.ConciseIPRA.PRAAx),
          some n, some Γ, some curLhs]
    curGoal.assign pf
    replaceMainGoal []
    return
  let (mid', simpChanged) ← simplifyLhsSubstOnly curGoal n Γ curLhs curRhs nonDefLs
  let curGoal2 ← getMainGoal
  if ← curGoal2.withContext (withNewMCtxDepth (isDefEqSafe mid' curRhs)) then
    let pf ← curGoal2.withContext do
      mkAppOptM ``LeanProofs.ConciseIPRA.Prf.eqRefl
        #[some (mkConst ``LeanProofs.ConciseIPRA.PTm), none, some (mkConst ``LeanProofs.ConciseIPRA.PRAAx),
          some n, some Γ, some mid']
    curGoal2.assign pf
    replaceMainGoal []
    return
  let pairChanged ← tryPairSimpCore curGoal2 none withStx? unfoldDefs userLs
  unless headChanged || simpChanged || pairChanged do
    throwError "ipra_eval: no reduction applied"

end LeanProofs.IPRA.EvalTactics

/-! ## Public Tactic Frontend -/

/-- `ipra_pair_simp (with [h₁, …])? (at h)? (using [d₁, …])?`: collapse nested `fstT`/`sndT`
pair projections in a single memoized pass while keeping tuple definitions folded. -/
syntax "ipra_pair_simp" (" with " "[" term,* "]")? (" at " ident)?
  (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

/-- `ipra_eval ([d₁, …])? (with [h₁, …])?`: reduce meta-equalities (`Syn.subst_subst`, `inst2`/`inst3`)
or object-language evaluation equalities (LHS head unwrap + LHS substitution push + `ipra_pair_simp`). -/
syntax "ipra_eval" (" [" Lean.Parser.Tactic.simpLemma,* "]")? (" with " "[" term,* "]")? : tactic

section EvalTacticsFrontend

open Lean Elab Tactic

elab_rules : tactic
  | `(tactic| ipra_pair_simp $[with [$es,*]]? $[at $h:ident]? $[using [$ls,*]]?) => do
    let userLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma) := match ls with
      | some ls => ls.getElems
      | none => #[]
    LeanProofs.IPRA.EvalTactics.runPairSimp (← getMainGoal) h es userLs
  | `(tactic| ipra_eval $[[$ls,*]]? $[with [$es,*]]?) => do
    let userLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma) := match ls with
      | some ls => ls.getElems
      | none => #[]
    LeanProofs.IPRA.EvalTactics.runEval (← getMainGoal) es userLs

end EvalTacticsFrontend
