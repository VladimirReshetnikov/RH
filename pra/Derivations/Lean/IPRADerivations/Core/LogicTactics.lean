import IPRADerivations.Core.BinderTactics

/-!
# Propositional, Weakening, Case-Splitting, and Binder-Scope Tactics

This zero-fan-out leaf tactic module extends `Core/BinderTactics` with seven
automation tactics targeting propositional sequent manipulation, structural
context weakening, case/existential destructuring, goal-preserving binder entry,
scoped shift-variable setup, and quantifier-free classical reasoning:

* `ipra_tauto (with [h₁, …])? (using [d₁, …])?`:
  intuitionistic propositional and equality-congruence sequent prover over object-
  language `Prf` derivations (`⋏`, `⋎`, `⟶`, `neg`, `⊥`, `≐`, plus outer meta `∧`),
  harvesting leading sequent hypotheses (`Prf.hyp0`/`Prf.wk`), local derivations
  (with suffix, `[]`, and 1–2 `Fm.shift` auto-weakening), and `[h₁, …]`, with
  transitivity/symmetry BFS on `≐` equations;
* `ipra_wk (* | [h₁, h₂ := e, …])? (using [l₁, …])?`:
  weakens and shifts `Prf` hypotheses into the current goal's context via
  `Prf.wk`, `Prf.weaken`, and `Order.shift_*`/`Prf.shift`, simplifying shifts on
  weakened hypotheses only while leaving the goal `⊢` untouched;
* `ipra_rcases term as pat (with * | with [h₁, …])? (using [l₁, …])?`:
  unified pattern destructuring over `⋎` (`|`), `⋏` (`⟨…⟩`), `Fm.ex`, and `_`,
  auto-weakening scrutinees and optionally running `ipra_wk` at every branch/binder;
* `ipra_split` / `ipra_split!`:
  splits one or all nested `⋏` (`Prf.andI`) and `∧` (`And.intro`) heads;
* `ipra_enter_only ([p₁, …])? (with * | with [c₁, …])? (using [l₁, …])?`:
  peels `.all`/`.imp` binders and shifts/weakens carried hypotheses without
  simplifying the goal conclusion `⊢`;
* `ipra_scope i sh Δ (shifting [x, y₁ := y, …])?` and
  `ipra_scope [r, i] sh Δ (shifting [x, y₁ := y, …])?`:
  introduces standard `let`-bindings for shifted index variables, `sh := Syn.shift`,
  the current sequent context `Δ`, and shifted terms;
* `ipra_by_contra h (hqf)? (with *)?` and
  `ipra_by_cases h : φ (hqf)? (with *)?`:
  quantifier-free double-negation elimination (`qf_dne`) and excluded middle
  (`qf_em`) in `PRAAx`, proved constructively for `φ.QF` in `KernelHelpers`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs true
set_option linter.unusedVariables true

namespace LeanProofs.IPRA.LogicTactics

/-! ## Kernel Helpers: Quantifier-Free Excluded Middle, DNE, and Existentials -/

section KernelHelpers

open LeanProofs.ConciseIPRA
open Syn
open scoped Fm

/-- Constructive excluded middle for every quantifier-free iPRA formula `φ.QF`. -/
theorem qf_em {n : ℕ} {Γ : List (Fm PTm n)} (φ : Fm PTm n) (h : φ.QF) :
    Γ ⊢[PRAAx] φ ⋎ neg φ := by
  induction φ with
  | bot => exact .orI₂ (.impI Prf.hyp0)
  | eq a b => exact LeanProofs.IPRA.eq_or_ne a b
  | and a b iha ihb =>
    refine .orE (iha h.1) ?_ (.orI₂ (.impI (.impE Prf.hyp1 (Prf.andE₁ Prf.hyp0))))
    refine .orE (ihb h.2).wk ?_ (.orI₂ (.impI (.impE Prf.hyp1 (Prf.andE₂ Prf.hyp0))))
    exact .orI₁ (.andI Prf.hyp1 Prf.hyp0)
  | or a b iha ihb =>
    refine .orE (iha h.1) (.orI₁ (.orI₁ Prf.hyp0)) ?_
    refine .orE (ihb h.2).wk (.orI₁ (.orI₂ Prf.hyp0)) ?_
    exact .orI₂ (.impI (.orE Prf.hyp0 (.impE Prf.hyp2.wk Prf.hyp0) (.impE Prf.hyp1.wk Prf.hyp0)))
  | imp a b iha ihb =>
    refine .orE (iha h.1) ?_ (.orI₁ (.impI (.botE _ (.impE Prf.hyp1 Prf.hyp0))))
    refine .orE (ihb h.2).wk (.orI₁ (.impI Prf.hyp1)) ?_
    exact .orI₂ (.impI (.impE Prf.hyp1 (.impE Prf.hyp0 Prf.hyp2)))
  | all _ _ => exact False.elim h
  | ex _ _ => exact False.elim h

/-- Proof by contradiction for any quantifier-free iPRA formula `φ.QF`. -/
theorem qf_dne {n : ℕ} {Γ : List (Fm PTm n)} {φ : Fm PTm n} (h : φ.QF)
    (hbot : (neg φ :: Γ) ⊢[PRAAx] Fm.bot) : Γ ⊢[PRAAx] φ :=
  .orE (qf_em φ h) Prf.hyp0 (.botE _ hbot)

/-- Existential elimination adapter routed through `Fm.all` so binder entry tools
can unpack `φ.ex` and weaken outer derivations in one step. -/
theorem exE_of_all {T : ℕ → Type} [Syn T] {Ax : Theory T} {n : ℕ} {Γ : List (Fm T n)}
    {φ : Fm T (n + 1)} {ψ : Fm T n}
    (hex : Γ ⊢[Ax] φ.ex) (h : Γ ⊢[Ax] Fm.all (φ ⟶ ψ.shift)) : Γ ⊢[Ax] ψ :=
  .exE hex ((Prf.allOpen h).wk.impE Prf.hyp0)

/-- Intuitionistic double-negation introduction in arbitrary `Prf`. -/
theorem not_not_intro {T : ℕ → Type} [Syn T] {Ax : Theory T} {n : ℕ} {Γ : List (Fm T n)}
    {φ : Fm T n} (h : Γ ⊢[Ax] φ) : Γ ⊢[Ax] (φ ⟶ Fm.bot) ⟶ Fm.bot :=
  .impI (.impE Prf.hyp0 h.wk)

end KernelHelpers

/-! ## Shared MetaM Sequent, AST Matching, and Weakening Engine -/

open Lean Elab Tactic Meta

private def parsePrfExpr? (ty : Expr) :
    MetaM (Option (Expr × Expr × Expr × Expr × Expr × Expr)) := do
  let tyW ← instantiateMVars (← whnfR ty)
  match tyW.getAppFn.constName?, tyW.getAppArgs with
  | some ``LeanProofs.ConciseIPRA.Prf, #[t, instSyn, ax, n, Γ, φ] =>
    return some (t, instSyn, ax, n, Γ, φ)
  | _, _ => return none

private def matchFmAnd? (φ : Expr) : Option (Expr × Expr) :=
  if φ.isAppOfArity ``LeanProofs.ConciseIPRA.Fm.and 4 then
    let a := φ.getAppArgs
    some (a[2]!, a[3]!)
  else
    none

private def matchFmOr? (φ : Expr) : Option (Expr × Expr) :=
  if φ.isAppOfArity ``LeanProofs.ConciseIPRA.Fm.or 4 then
    let a := φ.getAppArgs
    some (a[2]!, a[3]!)
  else
    none

private def matchFmBot? (φ : Expr) : Option (Expr × Expr) :=
  if φ.isAppOfArity ``LeanProofs.ConciseIPRA.Fm.bot 2 then
    let a := φ.getAppArgs
    some (a[0]!, a[1]!)
  else
    none

private def matchFmEq? (φ : Expr) : Option (Expr × Expr) :=
  if φ.isAppOfArity ``LeanProofs.ConciseIPRA.Fm.eq 4 then
    let a := φ.getAppArgs
    some (a[2]!, a[3]!)
  else
    none

private def matchFmEx? (φ : Expr) : Option Expr :=
  if φ.isAppOfArity ``LeanProofs.ConciseIPRA.Fm.ex 3 then
    some φ.getAppArgs[2]!
  else
    none

private def matchLe? (φ : Expr) : Option (Expr × Expr) :=
  if φ.isAppOfArity ``LeanProofs.IPRA.le 3 then
    let a := φ.getAppArgs
    some (a[1]!, a[2]!)
  else
    none

private def matchLt? (φ : Expr) : Option (Expr × Expr) :=
  if φ.isAppOfArity ``LeanProofs.IPRA.lt 3 then
    let a := φ.getAppArgs
    some (a[1]!, a[2]!)
  else
    none

private def matchFmImp? (φ : Expr) : MetaM (Option (Expr × Expr)) := do
  if φ.isAppOfArity ``LeanProofs.ConciseIPRA.Fm.imp 4 then
    let a := φ.getAppArgs
    return some (a[2]!, a[3]!)
  if φ.isAppOfArity ``LeanProofs.IPRA.neg 2 then
    let a := φ.getAppArgs
    let bot ← mkAppOptM ``LeanProofs.ConciseIPRA.Fm.bot
      #[some (mkConst ``LeanProofs.ConciseIPRA.PTm), some a[0]!]
    return some (a[1]!, bot)
  return none

private def tmDefEq (a b : Expr) : MetaM Bool :=
  withTransparency .reducible (withNewMCtxDepth (isDefEq a b))

private partial def fmDefEq (a b : Expr) : MetaM Bool := do
  if ← withTransparency .reducible (withNewMCtxDepth (isDefEq a b)) then
    return true
  let aW ← instantiateMVars (← whnfR a)
  let bW ← instantiateMVars (← whnfR b)
  if let (some (a1, a2), some (b1, b2)) := (← matchFmImp? aW, ← matchFmImp? bW) then
    return (← fmDefEq a1 b1) && (← fmDefEq a2 b2)
  if let (some (a1, a2), some (b1, b2)) := (matchFmAnd? aW, matchFmAnd? bW) then
    return (← fmDefEq a1 b1) && (← fmDefEq a2 b2)
  if let (some (a1, a2), some (b1, b2)) := (matchFmOr? aW, matchFmOr? bW) then
    return (← fmDefEq a1 b1) && (← fmDefEq a2 b2)
  if let (some _, some _) := (matchFmBot? aW, matchFmBot? bW) then
    return true
  return false

private def peelListCons? (Γ : Expr) : MetaM (Option (Expr × Expr)) := do
  let ΓW ← instantiateMVars (← whnfR Γ)
  if ΓW.isAppOfArity ``List.cons 3 then
    let a := ΓW.getAppArgs
    return some (a[1]!, a[2]!)
  return none

private partial def natLitOf? : Expr → Option Nat
  | .lit (.natVal k) => some k
  | .const ``Nat.zero _ => some 0
  | .app (.const ``Nat.succ _) k => (natLitOf? k).map (· + 1)
  | e =>
    if e.isAppOfArity ``OfNat.ofNat 3 then
      natLitOf? e.getAppArgs[1]!
    else
      none

private def extractFormulaFromPrf (prfH : Expr) : MetaM Expr := do
  let prfTy ← instantiateMVars (← whnfR (← inferType prfH))
  let φS := prfTy.getAppArgs[5]!
  let φSW ← instantiateMVars (← whnfR φS)
  if φSW.getAppFn.constName? == some ``LeanProofs.ConciseIPRA.Fm.shift then
    if let some u ← Meta.unfoldDefinition? φSW then
      return ← instantiateMVars (← whnfR u)
  return φSW

/-- Harvest leading hypotheses `(pfᵢ : Γ ⊢[ax] ψᵢ, whnfR ψᵢ)` from a concrete sequent
context `Γ = ψ₀ :: ψ₁ :: ...` using `Prf.hyp0` and `Prf.wk`. -/
private def harvestSeqHyps (T instSyn ax n Γ : Expr) (maxDepth : Nat := 16) :
    MetaM (Array (Expr × Expr)) := do
  let mut out : Array (Expr × Expr) := #[]
  let mut curΓ := Γ
  let mut wrappers : Array Expr := #[]
  for _ in [:maxDepth] do
    let some (psi, tail) ← peelListCons? curΓ | break
    let mut pf ← mkAppOptM ``LeanProofs.ConciseIPRA.Prf.hyp0
      #[some T, some instSyn, some ax, some n, some tail, some psi]
    for w in wrappers.reverse do
      pf ← mkAppOptM ``LeanProofs.ConciseIPRA.Prf.wk
        #[some T, some instSyn, some ax, some n, none, none, some w, some pf]
    out := out.push (pf, ← instantiateMVars (← whnfR psi))
    wrappers := wrappers.push psi
    curΓ := tail
  return out

private def shiftPrfClean (ax h φ : Expr) : MetaM Expr := do
  let isPRA ← withNewMCtxDepth (isDefEq ax (mkConst ``LeanProofs.ConciseIPRA.PRAAx))
  if isPRA then
    let φW ← instantiateMVars (← whnfR φ)
    if (matchFmEq? φW).isSome then
      try return ← mkAppM ``LeanProofs.IPRA.Order.shift_eq #[h] catch _ => pure ()
    if let some (a, _) := matchLe? φW then
      let aW ← instantiateMVars (← whnfR a)
      let isSuccZero :=
        aW.isAppOfArity ``LeanProofs.IPRA.one 1 ||
        (aW.isAppOfArity ``LeanProofs.ConciseIPRA.PTm.succ 2 &&
         aW.getAppArgs[1]!.isAppOfArity ``LeanProofs.ConciseIPRA.PTm.zero 1)
      if isSuccZero then
        try return ← mkAppM ``LeanProofs.IPRA.Order.shift_one_le #[h] catch _ => pure ()
      try return ← mkAppM ``LeanProofs.IPRA.Order.shift_le #[h] catch _ => pure ()
    if (matchLt? φW).isSome then
      try return ← mkAppM ``LeanProofs.IPRA.Order.shift_lt #[h] catch _ => pure ()
  mkAppM ``LeanProofs.ConciseIPRA.Prf.shift #[h]

/-- Weaken `h : Γ' ⊢[ax'] φ` to `(axTarget, nTarget, ΓTarget)` via `0..maxDepth` prefix
`.wk` steps, `[]` subset weakening (`Prf.weaken`), or 1–2 `Fm.shift` mappings followed by
`.wk`/`Prf.weaken`. Returns `(weakenedH, whnfR resultingFormula, numShifts)`. -/
private def weakenPrfTo? (h axTarget nTarget ΓTarget : Expr) (allowAssign : Bool := false)
    (maxDepth : Nat := 16) (allowNilAndShift : Bool := true) :
    MetaM (Option (Expr × Expr × Nat)) := do
  let some (T', instSyn', ax', n', Γ', φ) ← parsePrfExpr? (← inferType h) | return none
  let checkEq (a b : Expr) : MetaM Bool := do
    if allowAssign then
      let mctx ← getMCtx
      if ← isDefEq a b then return true
      setMCtx mctx
      return false
    else
      withNewMCtxDepth (isDefEq a b)
  let peelShiftMap? (e nBase : Expr) : MetaM (Option Expr) := do
    let eInst ← instantiateMVars e
    let eMap ← if eInst.isAppOfArity ``List.map 4 then pure eInst else whnfR eInst
    if eMap.isAppOfArity ``List.map 4 then
      let args := eMap.getAppArgs
      let shiftFn ← mkAppOptM ``LeanProofs.ConciseIPRA.Fm.shift
        #[some T', some instSyn', some nBase]
      if ← withNewMCtxDepth (isDefEq args[2]! shiftFn) then
        return some args[3]!
    return none
  let mctxSame ← getMCtx
  try
    if (← checkEq ax' axTarget) && (← checkEq n' nTarget) then
      let mut curΓ := ΓTarget
      let mut psis? : Option (Array Expr) := none
      let mut peeled : Array Expr := #[]
      for _ in [:maxDepth + 1] do
        if ← checkEq Γ' curΓ then
          psis? := some peeled
          break
        let some (psi, tail) ← peelListCons? curΓ | break
        peeled := peeled.push psi
        curΓ := tail
      if let some psis := psis? then
        let mut curH := h
        for psi in psis.reverse do
          curH ← mkAppOptM ``LeanProofs.ConciseIPRA.Prf.wk
            #[none, none, none, none, none, none, some psi, some curH]
        return some (curH, ← instantiateMVars (← whnfR φ), 0)
      if allowNilAndShift then
        let Γ'W ← instantiateMVars (← whnfR Γ')
        if Γ'W.isAppOfArity ``List.nil 1 then
          let sub ← mkAppM ``List.nil_subset #[ΓTarget]
          let curH ← mkAppM ``LeanProofs.ConciseIPRA.Prf.weaken #[h, sub]
          return some (curH, ← instantiateMVars (← whnfR φ), 0)
  catch _ => pure ()
  setMCtx mctxSame
  if allowNilAndShift then
    -- 1-shift weakening
    let mctxShift1 ← getMCtx
    try
      let n1 ← mkAppM ``Nat.succ #[n']
      if (← checkEq ax' axTarget) && (← checkEq n1 nTarget) then
        let mut curΓ := ΓTarget
        let mut psis? : Option (Array Expr) := none
        let mut peeled : Array Expr := #[]
        for _ in [:maxDepth + 1] do
          if let some ΓBase ← peelShiftMap? curΓ n' then
            if ← checkEq Γ' ΓBase then
              psis? := some peeled
              break
          let some (psi, tail) ← peelListCons? curΓ | break
          peeled := peeled.push psi
          curΓ := tail
        if let some psis := psis? then
          let mut curH ← shiftPrfClean axTarget h φ
          for psi in psis.reverse do
            curH ← mkAppOptM ``LeanProofs.ConciseIPRA.Prf.wk
              #[none, none, none, none, none, none, some psi, some curH]
          return some (curH, ← extractFormulaFromPrf curH, 1)
        let Γ'W ← instantiateMVars (← whnfR Γ')
        if Γ'W.isAppOfArity ``List.nil 1 then
          let hShift ← shiftPrfClean axTarget h φ
          let sub ← mkAppM ``List.nil_subset #[ΓTarget]
          let curH ← mkAppM ``LeanProofs.ConciseIPRA.Prf.weaken #[hShift, sub]
          return some (curH, ← extractFormulaFromPrf curH, 1)
    catch _ => pure ()
    setMCtx mctxShift1
    -- 2-shift weakening
    let mctxShift2 ← getMCtx
    try
      let n1 ← mkAppM ``Nat.succ #[n']
      let n2 ← mkAppM ``Nat.succ #[n1]
      if (← checkEq ax' axTarget) && (← checkEq n2 nTarget) then
        let mut curΓ := ΓTarget
        let mut psis? : Option (Array Expr) := none
        let mut peeled : Array Expr := #[]
        for _ in [:maxDepth + 1] do
          if let some midΓ ← peelShiftMap? curΓ n1 then
            if let some baseΓ ← peelShiftMap? midΓ n' then
              if ← checkEq Γ' baseΓ then
                psis? := some peeled
                break
          let some (psi, tail) ← peelListCons? curΓ | break
          peeled := peeled.push psi
          curΓ := tail
        if let some psis := psis? then
          let h1 ← shiftPrfClean axTarget h φ
          let φ1 ← extractFormulaFromPrf h1
          let mut curH ← shiftPrfClean axTarget h1 φ1
          for psi in psis.reverse do
            curH ← mkAppOptM ``LeanProofs.ConciseIPRA.Prf.wk
              #[none, none, none, none, none, none, some psi, some curH]
          return some (curH, ← extractFormulaFromPrf curH, 2)
        let Γ'W ← instantiateMVars (← whnfR Γ')
        if Γ'W.isAppOfArity ``List.nil 1 then
          let h1 ← shiftPrfClean axTarget h φ
          let φ1 ← extractFormulaFromPrf h1
          let h2 ← shiftPrfClean axTarget h1 φ1
          let sub ← mkAppM ``List.nil_subset #[ΓTarget]
          let curH ← mkAppM ``LeanProofs.ConciseIPRA.Prf.weaken #[h2, sub]
          return some (curH, ← extractFormulaFromPrf curH, 2)
    catch _ => pure ()
    setMCtx mctxShift2
  return none

private def splitDefSimpLemmas (ls : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) :
    MetaM (Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) := do
  let env ← getEnv
  let mut defs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma) := #[]
  for s in ls do
    match s with
    | `(Lean.Parser.Tactic.simpLemma| $t:term) =>
      if t.raw.isIdent then
        try
          let nm ← Lean.resolveGlobalConstNoOverload t
          if let some (.defnInfo _) := env.find? nm then
            if !(← Meta.isInstance nm) then
              defs := defs.push s
        catch _ => pure ()
    | _ => pure ()
  return defs

private def simpShiftAtHyps (idents : Array Ident) (includeGoal : Bool)
    (userLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) : TacticM Unit := do
  if (← getGoals).isEmpty then return
  let g ← getMainGoal
  let validLocs : Array (TSyntax [`term, ``Lean.Parser.Tactic.locationType]) ← g.withContext do
    let lctx ← getLCtx
    let mut locs : Array (TSyntax [`term, ``Lean.Parser.Tactic.locationType]) := #[]
    for id in idents do
      if (lctx.findFromUserName? id.getId).isSome then
        locs := locs.push ⟨id.raw⟩
    return locs
  if validLocs.isEmpty && !includeGoal then return
  withOptions (fun o => o.setBool `linter.unusedSimpArgs false) do
    if includeGoal then
      if validLocs.isEmpty then
        evalTactic (← `(tactic|
          simp (config := { failIfUnchanged := false }) only [
            LeanProofs.ConciseIPRA.Fm.shift, LeanProofs.ConciseIPRA.Syn.shift,
            LeanProofs.IPRA.PTm.subst_add, LeanProofs.IPRA.PTm.subst_mul,
            LeanProofs.IPRA.PTm.subst_num, LeanProofs.IPRA.PTm.subst_monus,
            LeanProofs.IPRA.PTm.subst_pred, LeanProofs.ConciseIPRA.PTm.subst_succ,
            LeanProofs.ConciseIPRA.PTm.subst_zero, LeanProofs.ConciseIPRA.Fm.subst_eq,
            LeanProofs.IPRA.subst_le, LeanProofs.IPRA.subst_lt,
            LeanProofs.ConciseIPRA.Fm.subst_and, LeanProofs.ConciseIPRA.Fm.subst_or,
            LeanProofs.ConciseIPRA.Fm.subst_imp, LeanProofs.ConciseIPRA.Fm.subst_bot,
            $userLs,*]))
      else
        evalTactic (← `(tactic|
          simp (config := { failIfUnchanged := false }) only [
            LeanProofs.ConciseIPRA.Fm.shift, LeanProofs.ConciseIPRA.Syn.shift,
            LeanProofs.IPRA.PTm.subst_add, LeanProofs.IPRA.PTm.subst_mul,
            LeanProofs.IPRA.PTm.subst_num, LeanProofs.IPRA.PTm.subst_monus,
            LeanProofs.IPRA.PTm.subst_pred, LeanProofs.ConciseIPRA.PTm.subst_succ,
            LeanProofs.ConciseIPRA.PTm.subst_zero, LeanProofs.ConciseIPRA.Fm.subst_eq,
            LeanProofs.IPRA.subst_le, LeanProofs.IPRA.subst_lt,
            LeanProofs.ConciseIPRA.Fm.subst_and, LeanProofs.ConciseIPRA.Fm.subst_or,
            LeanProofs.ConciseIPRA.Fm.subst_imp, LeanProofs.ConciseIPRA.Fm.subst_bot,
            $userLs,*] at $[$validLocs]* ⊢))
    else
      evalTactic (← `(tactic|
        simp (config := { failIfUnchanged := false }) only [
          LeanProofs.ConciseIPRA.Fm.shift, LeanProofs.ConciseIPRA.Syn.shift,
          LeanProofs.IPRA.PTm.subst_add, LeanProofs.IPRA.PTm.subst_mul,
          LeanProofs.IPRA.PTm.subst_num, LeanProofs.IPRA.PTm.subst_monus,
          LeanProofs.IPRA.PTm.subst_pred, LeanProofs.ConciseIPRA.PTm.subst_succ,
          LeanProofs.ConciseIPRA.PTm.subst_zero, LeanProofs.ConciseIPRA.Fm.subst_eq,
          LeanProofs.IPRA.subst_le, LeanProofs.IPRA.subst_lt,
          LeanProofs.ConciseIPRA.Fm.subst_and, LeanProofs.ConciseIPRA.Fm.subst_or,
          LeanProofs.ConciseIPRA.Fm.subst_imp, LeanProofs.ConciseIPRA.Fm.subst_bot,
          $userLs,*] at $[$validLocs]*))

/-! ## Shared Weakening Item Category (`ipraWkItem`) -/

declare_syntax_cat ipraWkItem
syntax ident : ipraWkItem
syntax ident " := " term : ipraWkItem

/-! ## Tactic 1: `ipra_tauto` -/

section TautoTactic

private partial def unpackMetaAndWeakened (h axTarget nTarget ΓTarget : Expr)
    (allowAssign : Bool) (depth : Nat := 4) : MetaM (Array (Expr × Expr)) := do
  if depth == 0 then return #[]
  let ty ← instantiateMVars (← whnfR (← inferType h))
  if ty.isAppOfArity ``And 2 then
    let a1 ← unpackMetaAndWeakened (← mkAppM ``And.left #[h]) axTarget nTarget ΓTarget allowAssign (depth - 1)
    let a2 ← unpackMetaAndWeakened (← mkAppM ``And.right #[h]) axTarget nTarget ΓTarget allowAssign (depth - 1)
    return a1 ++ a2
  if let some (hW, φ, _) ← weakenPrfTo? h axTarget nTarget ΓTarget allowAssign then
    return #[(hW, φ)]
  return #[]

private def eqGraphProve? (T instSyn ax n Γ s t : Expr)
    (eqFacts : Array (Expr × Expr × Expr)) : MetaM (Option Expr) := do
  if ← tmDefEq s t then
    return some (← mkAppOptM ``LeanProofs.ConciseIPRA.Prf.eqRefl
      #[some T, some instSyn, some ax, some n, some Γ, some s])
  if eqFacts.isEmpty then return none
  let mut visited : Array Expr := #[s]
  let mut queue : Array (Expr × Option Expr × Nat) := #[(s, none, 0)]
  let mut head : Nat := 0
  while head < queue.size do
    let (u, pfSU?, d) := queue[head]!
    head := head + 1
    if d < 8 then
      for (pf, l, r) in eqFacts do
        if ← tmDefEq u l then
          let nextPf ← match pfSU? with
            | none => pure pf
            | some p0 => mkAppM ``LeanProofs.ConciseIPRA.Prf.eqTrans #[p0, pf]
          if ← tmDefEq r t then
            return some nextPf
          if !(← visited.anyM (tmDefEq · r)) && visited.size < 64 then
            visited := visited.push r
            queue := queue.push (r, some nextPf, d + 1)
        if ← tmDefEq u r then
          let symPf ← mkAppM ``LeanProofs.ConciseIPRA.Prf.eqSymm #[pf]
          let nextPf ← match pfSU? with
            | none => pure symPf
            | some p0 => mkAppM ``LeanProofs.ConciseIPRA.Prf.eqTrans #[p0, symPf]
          if ← tmDefEq l t then
            return some nextPf
          if !(← visited.anyM (tmDefEq · l)) && visited.size < 64 then
            visited := visited.push l
            queue := queue.push (l, some nextPf, d + 1)
  return none

private def collectEqEdges (facts : Array (Expr × Expr)) : Array (Expr × Expr × Expr) :=
  Id.run do
    let mut eqs : Array (Expr × Expr × Expr) := #[]
    for (pf, φ) in facts do
      if let some (l, r) := matchFmEq? φ then
        eqs := eqs.push (pf, l, r)
    return eqs

private def saturateFacts (T instSyn ax n Γ : Expr) (init : Array (Expr × Expr)) :
    MetaM (Array (Expr × Expr)) := do
  let mut cur : Array (Expr × Expr) := #[]
  let pushUnique (arr : Array (Expr × Expr)) (pf φ : Expr) : MetaM (Array (Expr × Expr)) := do
    let φW ← instantiateMVars (← whnfR φ)
    if ← arr.anyM (fun (_, q) => fmDefEq q φW) then
      return arr
    return arr.push (pf, φW)
  for (pf, φ) in init do
    if cur.size < 64 then
      cur ← pushUnique cur pf φ
  -- Eagerly unpack all nested `⋏` conjunctions
  let mut i : Nat := 0
  while i < cur.size && cur.size < 64 do
    let (pf, φ) := cur[i]!
    i := i + 1
    if (matchFmAnd? φ).isSome then
      let e1 ← mkAppM ``LeanProofs.ConciseIPRA.Prf.andE₁ #[pf]
      let e2 ← mkAppM ``LeanProofs.ConciseIPRA.Prf.andE₂ #[pf]
      let ty1 ← instantiateMVars (← whnfR (← inferType e1))
      let ty2 ← instantiateMVars (← whnfR (← inferType e2))
      if let some (_, _, _, _, _, φ1) ← parsePrfExpr? ty1 then
        cur ← pushUnique cur e1 φ1
      if cur.size < 64 then
        if let some (_, _, _, _, _, φ2) ← parsePrfExpr? ty2 then
          cur ← pushUnique cur e2 φ2
  -- Bounded forward chaining on `A ⟶ B`
  for _ in [:16] do
    if cur.size ≥ 64 then break
    let before := cur.size
    let eqEdges := collectEqEdges cur
    let snap := cur
    for (pfImp, φImp) in snap do
      if cur.size ≥ 64 then break
      if let some (a, b) := ← matchFmImp? φImp then
        let bW ← instantiateMVars (← whnfR b)
        if !(← cur.anyM (fun (_, q) => fmDefEq q bW)) then
          let mut pfA? : Option Expr := none
          for (pfX, φX) in cur do
            if ← fmDefEq φX a then
              pfA? := some pfX
              break
          if pfA?.isNone then
            let aW ← instantiateMVars (← whnfR a)
            if let some (s, t) := matchFmEq? aW then
              pfA? ← eqGraphProve? T instSyn ax n Γ s t eqEdges
          if let some pfA := pfA? then
            let newPf ← mkAppM ``LeanProofs.ConciseIPRA.Prf.impE #[pfImp, pfA]
            let prevSz := cur.size
            cur ← pushUnique cur newPf bW
            -- Also unpack `⋏` if `bW` was a conjunction
            let mut j := prevSz
            while j < cur.size && cur.size < 64 do
              let (pfC, φC) := cur[j]!
              j := j + 1
              if (matchFmAnd? φC).isSome then
                let e1 ← mkAppM ``LeanProofs.ConciseIPRA.Prf.andE₁ #[pfC]
                let e2 ← mkAppM ``LeanProofs.ConciseIPRA.Prf.andE₂ #[pfC]
                let ty1 ← instantiateMVars (← whnfR (← inferType e1))
                let ty2 ← instantiateMVars (← whnfR (← inferType e2))
                if let some (_, _, _, _, _, φ1) ← parsePrfExpr? ty1 then
                  cur ← pushUnique cur e1 φ1
                if cur.size < 64 then
                  if let some (_, _, _, _, _, φ2) ← parsePrfExpr? ty2 then
                    cur ← pushUnique cur e2 φ2
    if cur.size == before then break
  return cur

private def weakenFactsWk (T instSyn ax n ψ : Expr) (facts : Array (Expr × Expr)) :
    MetaM (Array (Expr × Expr)) := do
  facts.mapM fun (pf, φ) => do
    let pfW ← mkAppOptM ``LeanProofs.ConciseIPRA.Prf.wk
      #[some T, some instSyn, some ax, some n, none, none, some ψ, some pf]
    return (pfW, φ)

private partial def solveProp (T instSyn ax n Γ tgt : Expr) (facts : Array (Expr × Expr))
    (depth : Nat := 10) (orFuel : Nat := 4) (impFuel : Nat := 3) : MetaM (Option Expr) := do
  let cur ← saturateFacts T instSyn ax n Γ facts
  let tgtW ← instantiateMVars (← whnfR tgt)
  -- Immediate hits
  for (pf, ψ) in cur do
    if (matchFmBot? ψ).isSome then
      return some (← mkAppOptM ``LeanProofs.ConciseIPRA.Prf.botE
        #[some T, some instSyn, some ax, some n, some Γ, some tgt, some pf])
    if ← fmDefEq ψ tgtW then
      return some pf
  if let some (s, t) := matchFmEq? tgtW then
    let eqEdges := collectEqEdges cur
    if let some pfEq ← eqGraphProve? T instSyn ax n Γ s t eqEdges then
      return some pfEq
  if depth == 0 then return none
  -- Invertible right rules: `⋏` and `⟶` / `neg`
  if let some (a, b) := matchFmAnd? tgtW then
    let some pfA ← solveProp T instSyn ax n Γ a cur (depth - 1) orFuel impFuel | return none
    let some pfB ← solveProp T instSyn ax n Γ b cur (depth - 1) orFuel impFuel | return none
    return some (← mkAppM ``LeanProofs.ConciseIPRA.Prf.andI #[pfA, pfB])
  if let some (a, b) := ← matchFmImp? tgtW then
    let aW ← instantiateMVars (← whnfR a)
    let newΓ ← mkAppM ``List.cons #[a, Γ]
    let wkCur ← weakenFactsWk T instSyn ax n a cur
    let hyp0 ← mkAppOptM ``LeanProofs.ConciseIPRA.Prf.hyp0
      #[some T, some instSyn, some ax, some n, some Γ, some a]
    let nextFacts := #[(hyp0, aW)] ++ wkCur
    let some pfB ← solveProp T instSyn ax n newΓ b nextFacts (depth - 1) orFuel impFuel | return none
    return some (← mkAppOptM ``LeanProofs.ConciseIPRA.Prf.impI
      #[some T, some instSyn, some ax, some n, some Γ, some a, some b, some pfB])
  -- Left disjunction splitting (`orE` on first unsplit `⋎`)
  if orFuel > 0 then
    let mut splitIdx? : Option (Nat × Expr × Expr × Expr) := none
    for idx in [:cur.size] do
      let (pfOr, φOr) := cur[idx]!
      if let some (a, b) := matchFmOr? φOr then
        splitIdx? := some (idx, pfOr, a, b)
        break
    if let some (idx, pfOr, a, b) := splitIdx? then
      let mut rem : Array (Expr × Expr) := #[]
      for j in [:cur.size] do
        if j != idx then rem := rem.push cur[j]!
      let aW ← instantiateMVars (← whnfR a)
      let bW ← instantiateMVars (← whnfR b)
      let Γ1 ← mkAppM ``List.cons #[a, Γ]
      let wk1 ← weakenFactsWk T instSyn ax n a rem
      let hyp1 ← mkAppOptM ``LeanProofs.ConciseIPRA.Prf.hyp0
        #[some T, some instSyn, some ax, some n, some Γ, some a]
      if let some pf1 ← solveProp T instSyn ax n Γ1 tgtW (#[(hyp1, aW)] ++ wk1)
          (depth - 1) (orFuel - 1) impFuel then
        let Γ2 ← mkAppM ``List.cons #[b, Γ]
        let wk2 ← weakenFactsWk T instSyn ax n b rem
        let hyp2 ← mkAppOptM ``LeanProofs.ConciseIPRA.Prf.hyp0
          #[some T, some instSyn, some ax, some n, some Γ, some b]
        if let some pf2 ← solveProp T instSyn ax n Γ2 tgtW (#[(hyp2, bW)] ++ wk2)
            (depth - 1) (orFuel - 1) impFuel then
          return some (← mkAppM ``LeanProofs.ConciseIPRA.Prf.orE #[pfOr, pf1, pf2])
      return none
  -- Right disjunction backtracking
  if let some (a, b) := matchFmOr? tgtW then
    if let some pfA ← solveProp T instSyn ax n Γ a cur (depth - 1) orFuel impFuel then
      return some (← mkAppOptM ``LeanProofs.ConciseIPRA.Prf.orI₁
        #[some T, some instSyn, some ax, some n, some Γ, some a, some b, some pfA])
    if let some pfB ← solveProp T instSyn ax n Γ b cur (depth - 1) orFuel impFuel then
      return some (← mkAppOptM ``LeanProofs.ConciseIPRA.Prf.orI₂
        #[some T, some instSyn, some ax, some n, some Γ, some a, some b, some pfB])
    return none
  -- Backward-chaining over remaining implications
  if impFuel > 0 then
    let mut directImps : Array (Nat × Expr × Expr × Expr) := #[]
    let mut otherImps : Array (Nat × Expr × Expr × Expr) := #[]
    for idx in [:cur.size] do
      let (pfImp, φImp) := cur[idx]!
      if let some (a, b) := ← matchFmImp? φImp then
        let bW ← instantiateMVars (← whnfR b)
        if (← fmDefEq bW tgtW) || (matchFmBot? bW).isSome then
          directImps := directImps.push (idx, pfImp, a, bW)
        else if !(← cur.anyM (fun (_, q) => fmDefEq q bW)) then
          otherImps := otherImps.push (idx, pfImp, a, bW)
    for (idx, pfImp, a, bW) in directImps do
      let mut rem : Array (Expr × Expr) := #[]
      for j in [:cur.size] do
        if j != idx then rem := rem.push cur[j]!
      if let some pfA ← solveProp T instSyn ax n Γ a rem (depth - 1) orFuel (impFuel - 1) then
        let res ← mkAppM ``LeanProofs.ConciseIPRA.Prf.impE #[pfImp, pfA]
        if (matchFmBot? bW).isSome && !(← fmDefEq bW tgtW) then
          return some (← mkAppOptM ``LeanProofs.ConciseIPRA.Prf.botE
            #[some T, some instSyn, some ax, some n, some Γ, some tgt, some res])
        return some res
    if impFuel ≥ 2 then
      for (idx, pfImp, a, bW) in otherImps do
        let mut rem : Array (Expr × Expr) := #[]
        for j in [:cur.size] do
          if j != idx then rem := rem.push cur[j]!
        if let some pfA ← solveProp T instSyn ax n Γ a rem (depth - 1) orFuel (impFuel - 1) then
          let res ← mkAppM ``LeanProofs.ConciseIPRA.Prf.impE #[pfImp, pfA]
          if let some pfRest ← solveProp T instSyn ax n Γ tgtW (rem.push (res, bW))
              (depth - 1) orFuel (impFuel - 1) then
            return some pfRest
  return none

private partial def solveTautoGoal (goal : MVarId) (withTerms? : Option (Array Term))
    (depth : Nat := 8) : TacticM Unit := do
  if depth == 0 then
    throwError "ipra_tauto: meta conjunction splitting depth exceeded"
  let ty ← goal.withContext do instantiateMVars (← whnfR (← goal.getType))
  if ty.isAppOfArity ``And 2 then
    let gs ← goal.apply (mkConst ``And.intro)
    match gs with
    | [g1, g2] =>
      solveTautoGoal g1 withTerms? (depth - 1)
      solveTautoGoal g2 withTerms? (depth - 1)
    | _ => throwError "ipra_tauto: unexpected subgoals splitting `∧`"
    return
  let some (T, instSyn, ax, n, Γ, tgt) ← goal.withContext (parsePrfExpr? ty)
    | throwError "ipra_tauto: expected `Prf` goal or conjunction of `Prf` goals, got `{ty}`"
  let pf? ← goal.withContext do
    let mut facts : Array (Expr × Expr) := #[]
    if let some terms := withTerms? then
      for tStx in terms do
        let h ← elabTerm tStx none
        let unpacked ← unpackMetaAndWeakened h ax n Γ true
        if unpacked.isEmpty then
          throwError "ipra_tauto: hypothesis `{tStx}` is not an object-language derivation weakenable to target context"
        facts := facts ++ unpacked
    facts := facts ++ (← harvestSeqHyps T instSyn ax n Γ)
    let lctx ← getLCtx
    for ldecl in lctx do
      if !ldecl.isImplementationDetail && !ldecl.binderInfo.isInstImplicit then
        facts := facts ++ (← unpackMetaAndWeakened ldecl.toExpr ax n Γ false)
    solveProp T instSyn ax n Γ tgt facts
  let some pf := pf?
    | throwError "ipra_tauto: could not close propositional sequent `{ty}`"
  goal.assign pf

end TautoTactic

/-- `ipra_tauto (with [h₁, …])? (using [d₁, …])?`:
derive object-language propositional and equality-congruence sequents (`⋏`, `⋎`, `⟶`, `neg`,
`⊥`, `≐`, plus outer meta `∧`) from context, sequent hypotheses, and optional `[h₁, …]`. -/
syntax "ipra_tauto" (" with " "[" term,* "]")?
  (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

elab_rules : tactic
  | `(tactic| ipra_tauto $[with [$hs,*]]? $[using [$ls,*]]?) => do
    let g0 :: rest ← getGoals | throwNoGoalsToBeSolved
    let simpLs := match ls with | some ls => ls.getElems | none => #[]
    if !simpLs.isEmpty then
      let defs ← g0.withContext (splitDefSimpLemmas simpLs)
      if !defs.isEmpty then
        withOptions (fun o => o.setBool `linter.unusedSimpArgs false) do
          try evalTactic (← `(tactic| dsimp only [$defs,*] at *))
          catch _ => evalTactic (← `(tactic| dsimp only [$defs,*]))
    let g :: rem ← getGoals | return
    let wTerms := hs.map (·.getElems)
    solveTautoGoal g wTerms
    setGoals (if rem.isEmpty then rest else rem)

/-! ## Tactic 2: `ipra_wk` -/

section WkTactic

private def runWk (items? : Option (Array (TSyntax `ipraWkItem)))
    (userLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) : TacticM Unit := do
  let g :: rest ← getGoals | throwNoGoalsToBeSolved
  let (_, _, ax, n, Γ, _) ← g.withContext do
    let some p ← parsePrfExpr? (← g.getType)
      | throwError "ipra_wk: expected a `Prf` goal, got `{← g.getType}`"
    pure p
  let ops ← g.withContext do
    let mut plan : Array (Ident × Option FVarId × Expr × Bool) := #[]
    match items? with
    | none =>
      let lctx ← getLCtx
      for ldecl in lctx do
        if !ldecl.isImplementationDetail && !ldecl.binderInfo.isInstImplicit then
          let exactHere? ← weakenPrfTo? ldecl.toExpr ax n Γ false 0 false
          if exactHere?.isNone then
            if let some (wkE, _, shifts) ← weakenPrfTo? ldecl.toExpr ax n Γ false 16 true then
              plan := plan.push (mkIdent ldecl.userName, some ldecl.fvarId, wkE, shifts > 0)
    | some itemStxs =>
      for item in itemStxs do
        match item with
        | `(ipraWkItem| $id:ident) =>
          let h ← elabTerm id none
          let clearId? := if h.isFVar then some h.fvarId! else none
          let some (wkE, _, shifts) ← weakenPrfTo? h ax n Γ true 16 true
            | throwErrorAt id "ipra_wk: cannot weaken `{id}` to target sequent context"
          plan := plan.push (id, clearId?, wkE, shifts > 0)
        | `(ipraWkItem| $id:ident := $val:term) =>
          let h ← elabTerm val none
          let clearId? ← do
            if h.isFVar then
              let decl ← h.fvarId!.getDecl
              pure (if decl.userName == id.getId then some h.fvarId! else none)
            else pure none
          let some (wkE, _, shifts) ← weakenPrfTo? h ax n Γ true 16 true
            | throwErrorAt val "ipra_wk: cannot weaken `{val}` to target sequent context"
          plan := plan.push (id, clearId?, wkE, shifts > 0)
        | _ => throwUnsupportedSyntax
    return plan
  if ops.isEmpty && userLs.isEmpty then
    return
  let mut curG := g
  let mut newIdents : Array Ident := #[]
  let mut toClear : Array FVarId := #[]
  let mut anyShifted : Bool := false
  for (id, clearId?, wkE, shifted) in ops do
    let ty ← curG.withContext (inferType wkE)
    let g1 ← curG.assert id.getId ty wkE
    let (_, g2) ← g1.intro1P
    curG := g2
    newIdents := newIdents.push id
    if let some fv := clearId? then
      toClear := toClear.push fv
    if shifted then
      anyShifted := true
  if !toClear.isEmpty then
    curG ← curG.tryClearMany toClear
  setGoals (curG :: rest)
  if anyShifted || !userLs.isEmpty then
    simpShiftAtHyps newIdents false userLs

end WkTactic

declare_syntax_cat ipraWkSpec
syntax "*" : ipraWkSpec
syntax "[" ipraWkItem,* "]" : ipraWkSpec

/-- `ipra_wk (* | [h₁, h₂ := e, …])? (using [l₁, …])?`:
weaken and shift `Prf` hypotheses into the current goal's context using `Prf.wk`,
`Prf.weaken`, and `Order.shift_*`/`Prf.shift`, simplifying shifts on the weakened
hypotheses without modifying the goal conclusion `⊢`. -/
syntax "ipra_wk" (ipraWkSpec)? (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

elab_rules : tactic
  | `(tactic| ipra_wk $[$spec?]? $[using [$ls,*]]?) => do
    let items? ← match spec? with
      | none => pure none
      | some spec => match spec with
        | `(ipraWkSpec| *) => pure none
        | `(ipraWkSpec| [$xs,*]) => pure (some xs.getElems)
        | _ => throwUnsupportedSyntax
    let userLs := match ls with | some ls => ls.getElems | none => #[]
    runWk items? userLs

/-! ## Tactic 3: `ipra_rcases` -/

declare_syntax_cat ipraRcasesPat
syntax "_" : ipraRcasesPat
syntax ident : ipraRcasesPat
syntax "⟨" ipraRcasesPat,+ "⟩" : ipraRcasesPat
syntax "(" ipraRcasesPat ")" : ipraRcasesPat
syntax:30 ipraRcasesPat:31 " | " ipraRcasesPat:30 : ipraRcasesPat

declare_syntax_cat ipraRcasesWith
syntax "with " "*" : ipraRcasesWith
syntax "with " "[" ipraWkItem,* "]" : ipraRcasesWith

section RcasesTactic

private inductive RPat where
  | wild
  | ident (stx : Ident)
  | tuple (elems : Array RPat)
  | alts (left right : RPat)

private instance : Inhabited RPat := ⟨.wild⟩

private partial def parseRPat : TSyntax `ipraRcasesPat → TacticM RPat
  | `(ipraRcasesPat| _) => return .wild
  | `(ipraRcasesPat| $id:ident) => return .ident id
  | `(ipraRcasesPat| ⟨$ps,*⟩) => return .tuple (← ps.getElems.mapM parseRPat)
  | `(ipraRcasesPat| ($p)) => parseRPat p
  | `(ipraRcasesPat| $p1 | $p2) => return .alts (← parseRPat p1) (← parseRPat p2)
  | _ => throwUnsupportedSyntax

private inductive RWithSpec where
  | star
  | items (arr : Array (TSyntax `ipraWkItem))

private def parseRWithSpec? : Option (TSyntax `ipraRcasesWith) → TacticM (Option RWithSpec)
  | none => return none
  | some s => match s with
    | `(ipraRcasesWith| with *) => return some .star
    | `(ipraRcasesWith| with [$xs,*]) => return some (.items xs.getElems)
    | _ => throwUnsupportedSyntax

private def applyRWithOnCurrent (withSpec? : Option RWithSpec)
    (userLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) : TacticM Unit := do
  match withSpec? with
  | none => pure ()
  | some .star => runWk none userLs
  | some (.items arr) => runWk (some arr) userLs

private def unpackExOnCurrent (goal : MVarId) (curExpr bodyEx tgtGoal : Expr) (bindId : Ident)
    (withSpec? : Option RWithSpec) (userLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) :
    TacticM MVarId := do
  let savedGoals ← getGoals
  setGoals [goal]
  let gs ← goal.withContext do
    let some (T, instSyn, ax, n, Γ, _) ← parsePrfExpr? (← goal.getType)
      | throwError "ipra_rcases: expected a `Prf` goal"
    let lem ← mkAppOptM ``LeanProofs.IPRA.LogicTactics.exE_of_all
      #[some T, some instSyn, some ax, some n, some Γ, some bodyEx, some tgtGoal, some curExpr]
    goal.apply lem
  let [gAll] := gs
    | throwError "ipra_rcases: unexpected subgoals applying `exE_of_all`"
  let [gImp] ← gAll.applyConst ``LeanProofs.ConciseIPRA.Prf.allI
    | throwError "ipra_rcases: unexpected subgoals applying `Prf.allI`"
  let [gBody] ← gImp.applyConst ``LeanProofs.ConciseIPRA.Prf.impI
    | throwError "ipra_rcases: unexpected subgoals applying `Prf.impI`"
  setGoals [gBody]
  applyRWithOnCurrent withSpec? userLs
  let gAfterWk :: _ ← getGoals | throwNoGoalsToBeSolved
  let (T, instSyn, axB, nB, ΓB, _) ← gAfterWk.withContext do
    let some p ← parsePrfExpr? (← gAfterWk.getType)
      | throwError "ipra_rcases: unexpected goal type after `exE_of_all`"
    pure p
  let hyp0 ← gAfterWk.withContext do
    let some (psi, tail) ← peelListCons? ΓB
      | throwError "ipra_rcases: expected cons context after `Prf.impI`"
    mkAppOptM ``LeanProofs.ConciseIPRA.Prf.hyp0
      #[some T, some instSyn, some axB, some nB, some tail, some psi]
  let hyp0Ty ← gAfterWk.withContext (inferType hyp0)
  let g1 ← gAfterWk.assert bindId.getId hyp0Ty hyp0
  let (_, g2) ← g1.intro1P
  setGoals [g2]
  simpShiftAtHyps #[bindId] true userLs
  let gFin :: _ ← getGoals | throwNoGoalsToBeSolved
  setGoals savedGoals
  return gFin

private partial def rcasesCore (goal : MVarId) (pat : RPat) (curExpr : Expr)
    (withSpec? : Option RWithSpec) (userLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) :
    TacticM (Array MVarId) := do
  let (curW, φ, T, instSyn, ax, n, Γ, tgtGoal) ← goal.withContext do
    let some (T, instSyn, ax, n, Γ, tgtGoal) ← parsePrfExpr? (← goal.getType)
      | throwError "ipra_rcases: expected a `Prf` goal, got `{← goal.getType}`"
    let some (wE, φ0, _) ← weakenPrfTo? curExpr ax n Γ true 16 true
      | throwError "ipra_rcases: scrutinee `{curExpr}` is not a weakenable `Prf` derivation"
    return (wE, φ0, T, instSyn, ax, n, Γ, tgtGoal)
  match pat with
  | .wild => return #[goal]
  | .ident id =>
    if let some bodyEx := matchFmEx? φ then
      let gEx ← unpackExOnCurrent goal curW bodyEx tgtGoal id withSpec? userLs
      return #[gEx]
    else
      let ty ← goal.withContext (inferType curW)
      let g1 ← goal.assert id.getId ty curW
      let (_, g2) ← g1.intro1P
      return #[g2]
  | .tuple elems =>
    if let some bodyEx := matchFmEx? φ then
      let tmpId := mkIdent (← mkFreshUserName `_ipra_rc_ex)
      let gEx ← unpackExOnCurrent goal curW bodyEx tgtGoal tmpId withSpec? userLs
      let tmpExpr ← gEx.withContext do
        let decl ← getLocalDeclFromUserName tmpId.getId
        pure decl.toExpr
      let subGoals ← rcasesCore gEx (.tuple elems) tmpExpr withSpec? userLs
      subGoals.mapM fun sg => do
        sg.withContext do
          if let some d := (← getLCtx).findFromUserName? tmpId.getId then
            sg.tryClear d.fvarId
          else
            pure sg
    else if elems.size == 0 then
      return #[goal]
    else if elems.size == 1 then
      rcasesCore goal elems[0]! curW withSpec? userLs
    else
      unless (matchFmAnd? φ).isSome do
        throwError "ipra_rcases: expected conjunction `⋏` or existential `Fm.ex`, got `{φ}`"
      let (e1, e2) ← goal.withContext do
        let e1 ← mkAppM ``LeanProofs.ConciseIPRA.Prf.andE₁ #[curW]
        let e2 ← mkAppM ``LeanProofs.ConciseIPRA.Prf.andE₂ #[curW]
        pure (e1, e2)
      let leftGoals ← rcasesCore goal elems[0]! e1 withSpec? userLs
      let restPat := if elems.size == 2 then elems[1]! else .tuple (elems.extract 1 elems.size)
      let mut outGoals : Array MVarId := #[]
      for lg in leftGoals do
        let rGoals ← rcasesCore lg restPat e2 withSpec? userLs
        outGoals := outGoals ++ rGoals
      return outGoals
  | .alts pLeft pRight =>
    let some (a, b) := matchFmOr? φ
      | throwError "ipra_rcases: expected disjunction `⋎` for `|`, got `{φ}`"
    let gs ← goal.withContext do
      let lem ← mkAppOptM ``LeanProofs.ConciseIPRA.Prf.orE
        #[some T, some instSyn, some ax, some n, some Γ, some a, some b, some tgtGoal, some curW]
      goal.apply lem
    let [g1, g2] := gs
      | throwError "ipra_rcases: `Prf.orE` produced unexpected subgoals"
    let savedGoals ← getGoals
    let handleBranch (gBr : MVarId) (pBr : RPat) : TacticM (Array MVarId) := do
      setGoals [gBr]
      applyRWithOnCurrent withSpec? userLs
      let gBrAfter :: _ ← getGoals | throwNoGoalsToBeSolved
      let hyp0 ← gBrAfter.withContext do
        let some (TBr, instBr, axBr, nBr, ΓBr, _) ← parsePrfExpr? (← gBrAfter.getType)
          | throwError "ipra_rcases: expected `Prf` goal in branch"
        let some (psi, tail) ← peelListCons? ΓBr
          | throwError "ipra_rcases: expected branch premise in context `{ΓBr}`"
        mkAppOptM ``LeanProofs.ConciseIPRA.Prf.hyp0
          #[some TBr, some instBr, some axBr, some nBr, some tail, some psi]
      rcasesCore gBrAfter pBr hyp0 withSpec? userLs
    let out1 ← handleBranch g1 pLeft
    let out2 ← handleBranch g2 pRight
    setGoals savedGoals
    return out1 ++ out2

end RcasesTactic

/-- `ipra_rcases term as pat (with * | with [h₁, …])? (using [l₁, …])?`:
recursively destructure `⋎` (`p₁ | p₂`), `⋏` (`⟨p₁, p₂, …⟩`), `Fm.ex`, and `_` on an
object-language derivation `term`, auto-weakening as needed and optionally applying
`ipra_wk` inside each entered branch or binder. -/
syntax "ipra_rcases " term " as " ipraRcasesPat (ipraRcasesWith)?
  (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

elab_rules : tactic
  | `(tactic| ipra_rcases $t as $patStx $[$wStx?]? $[using [$ls,*]]?) => do
    let pat ← parseRPat patStx
    let withSpec? ← parseRWithSpec? wStx?
    let userLs := match ls with | some ls => ls.getElems | none => #[]
    let g :: rest ← getGoals | throwNoGoalsToBeSolved
    let curExpr ← g.withContext (elabTerm t none)
    let outGoals ← rcasesCore g pat curExpr withSpec? userLs
    setGoals (outGoals.toList ++ rest)

/-! ## Tactic 4: `ipra_split` and `ipra_split!` -/

private partial def splitHeadAnd (goal : MVarId) (recursive : Bool) (fuel : Nat := 32) :
    TacticM (List MVarId) := do
  if fuel == 0 then return [goal]
  let ty ← goal.withContext do instantiateMVars (← whnfR (← goal.getType))
  if ty.isAppOfArity ``And 2 then
    let gs ← goal.apply (mkConst ``And.intro)
    if !recursive then return gs
    let mut out : List MVarId := []
    for sg in gs do
      out := out ++ (← splitHeadAnd sg true (fuel - 1))
    return out
  if let some (_, _, _, _, _, φ) ← goal.withContext (parsePrfExpr? ty) then
    let φW ← goal.withContext do instantiateMVars (← whnfR φ)
    if (matchFmAnd? φW).isSome then
      let gs ← goal.apply (mkConst ``LeanProofs.ConciseIPRA.Prf.andI)
      if !recursive then return gs
      let mut out : List MVarId := []
      for sg in gs do
        out := out ++ (← splitHeadAnd sg true (fuel - 1))
      return out
  if !recursive then
    throwError "ipra_split: expected `⋏` or `∧` goal, got `{ty}`"
  return [goal]

/-- `ipra_split`: split one top-level `⋏` (`Prf.andI`) or `∧` (`And.intro`) goal. -/
syntax "ipra_split" : tactic

/-- `ipra_split!`: recursively split all nested top-level `⋏` and `∧` goals into leaves. -/
syntax "ipra_split!" : tactic

elab_rules : tactic
  | `(tactic| ipra_split) => do
    let g :: rest ← getGoals | throwNoGoalsToBeSolved
    let gs ← splitHeadAnd g false
    setGoals (gs ++ rest)
  | `(tactic| ipra_split!) => do
    let g :: rest ← getGoals | throwNoGoalsToBeSolved
    let ty ← g.withContext do instantiateMVars (← whnfR (← g.getType))
    let canSplit ← g.withContext do
      if ty.isAppOfArity ``And 2 then return true
      if let some (_, _, _, _, _, φ) ← parsePrfExpr? ty then
        let φW ← instantiateMVars (← whnfR φ)
        return (matchFmAnd? φW).isSome
      return false
    unless canSplit do
      throwError "ipra_split!: expected `⋏` or `∧` goal, got `{ty}`"
    let gs ← splitHeadAnd g true
    setGoals (gs ++ rest)

/-! ## Tactic 5: `ipra_enter_only` -/

declare_syntax_cat ipraEnterWith
syntax "with " "*" : ipraEnterWith
syntax "with " "[" ipraCarry,* "]" : ipraEnterWith

/-- `ipra_enter_only ([p₁, …])? (with * | with [c₁, …])? (using [l₁, …])?`:
peel leading `.all` binders and `.imp` premises and shift/weaken carried derivations
(including `with *` for all matching context derivations), simplifying ONLY the
introduced/carried hypotheses while leaving the goal conclusion `⊢` untouched. -/
syntax "ipra_enter_only" (" [" ident,* "]")? (ipraEnterWith)?
  (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

elab_rules : tactic
  | `(tactic| ipra_enter_only $[[$ps,*]]? $[$wStx?]? $[using [$ls,*]]?) => do
      let pIdents : Array Ident := match ps with | some ps => ps.getElems | none => #[]
      let userLs := match ls with | some ls => ls.getElems | none => #[]
      let origMVar :: restGoals ← getGoals | throwNoGoalsToBeSolved
      let (origT, origInst, origAx, origN, origCtx) ← origMVar.withContext do
        let some (t, iS, ax, n, Γ, _) ← parsePrfExpr? (← origMVar.getType)
          | throwError "ipra_enter_only: expected a `Prf` goal, got `{← origMVar.getType}`"
        pure (t, iS, ax, n, Γ)
      let mut seen : NameSet := {}
      for id in pIdents do
        let nm := id.getId
        if seen.contains nm then
          throwErrorAt id "ipra_enter_only: duplicate introduced premise name `{nm}`"
        seen := seen.insert nm
      let (carried, clearIds) ← origMVar.withContext do
        let mut seen := seen
        let mut carriedArr : Array (Ident × Expr × Expr) := #[]
        let mut toClear : Array FVarId := #[]
        match wStx? with
        | none => pure ()
        | some wStx => match wStx with
          | `(ipraEnterWith| with *) =>
            let lctx ← getLCtx
            for ldecl in lctx do
              if !ldecl.isImplementationDetail && !ldecl.binderInfo.isInstImplicit then
                if !seen.contains ldecl.userName then
                  if let some (_, _, ax', n', ctx', φ') ← parsePrfExpr? ldecl.type then
                    if (← withNewMCtxDepth (isDefEq ax' origAx)) &&
                       (← withNewMCtxDepth (isDefEq n' origN)) &&
                       (← withNewMCtxDepth (isDefEq ctx' origCtx)) then
                      carriedArr := carriedArr.push (mkIdent ldecl.userName, ldecl.toExpr, φ')
                      toClear := toClear.push ldecl.fvarId
                      seen := seen.insert ldecl.userName
          | `(ipraEnterWith| with [$cs,*]) =>
            for c in cs.getElems do
              let (id, valStx) ← match c with
                | `(ipraCarry| $id:ident) => pure (id, ← `(term| $id:ident))
                | `(ipraCarry| $id:ident := $val:term) => pure (id, val)
                | _ => throwUnsupportedSyntax
              if seen.contains id.getId then
                throwErrorAt id "ipra_enter_only: duplicate introduced name `{id.getId}`"
              seen := seen.insert id.getId
              let valExpr ← elabTerm valStx none
              let some (_, _, ax', n', ctx', φ') ← parsePrfExpr? (← inferType valExpr)
                | throwErrorAt id "ipra_enter_only: `{id.getId}` is not a `Prf` derivation"
              unless ← isDefEq ax' origAx do
                throwErrorAt id "ipra_enter_only: `{id.getId}` has theory `{ax'}`, expected `{origAx}`"
              unless ← isDefEq n' origN do
                throwErrorAt id "ipra_enter_only: `{id.getId}` has arity `{n'}`, expected `{origN}`"
              unless ← isDefEq ctx' origCtx do
                throwErrorAt id "ipra_enter_only: `{id.getId}` has context `{ctx'}`, expected `{origCtx}`"
              carriedArr := carriedArr.push (id, valExpr, φ')
          | _ => throwUnsupportedSyntax
        return (carriedArr, toClear)
      let mut curMVar := origMVar
      let mut numAlls : Nat := 0
      let mut numImps : Nat := 0
      while (if pIdents.isEmpty then true else numImps < pIdents.size) do
        let step? ← curMVar.withContext do
          let ty ← whnfR (← curMVar.getType)
          let some phi := ty.getAppArgs[5]? | return none
          let phiW ← whnf phi
          if phiW.isAppOf ``LeanProofs.ConciseIPRA.Fm.all then return some true
          else if !pIdents.isEmpty && phiW.isAppOf ``LeanProofs.ConciseIPRA.Fm.imp then return some false
          else return none
        match step? with
        | some true =>
          let [next] ← curMVar.applyConst ``LeanProofs.ConciseIPRA.Prf.allI
            | throwError "ipra_enter_only: `Prf.allI` produced unexpected subgoals"
          curMVar := next
          numAlls := numAlls + 1
        | some false =>
          let [next] ← curMVar.applyConst ``LeanProofs.ConciseIPRA.Prf.impI
            | throwError "ipra_enter_only: `Prf.impI` produced unexpected subgoals"
          curMVar := next
          numImps := numImps + 1
        | none => break
      if !pIdents.isEmpty && numImps < pIdents.size then
        throwError "ipra_enter_only: expected {pIdents.size} implication(s), found only {numImps}"
      let assertItems ← curMVar.withContext do
        let curTy ← whnfR (← curMVar.getType)
        let some (tExpr, iExpr, axExpr, nExpr, ctxExpr, _) ← parsePrfExpr? curTy
          | throwError "ipra_enter_only: unexpected inner goal type `{curTy}`"
        let _ := (origT, origInst, tExpr, iExpr, nExpr)
        let mut cur := ctxExpr
        let mut premises : Array Expr := #[]
        let mut tails : Array Expr := #[]
        for _ in [:numImps] do
          -- An intervening quantifier wraps earlier premises in `List.map Fm.shift`.
          -- Expose the cons just as `ipra_enter` does, keeping the goal untouched.
          let some (hd, tl) ← peelListCons? (← whnf cur)
            | throwError "ipra_enter_only: expected `{numImps}` pushed premises in `{cur}`"
          premises := premises.push hd
          tails := tails.push tl
          cur := tl
        let mut items : Array (Name × Expr × Expr) := #[]
        for i in [:numImps] do
          let idx := numImps - 1 - i
          let mut acc ← mkAppM ``LeanProofs.IPRA.BinderTactics.hyp0With #[axExpr, tails[idx]!, premises[idx]!]
          for step in [:idx] do
            let jIdx := idx - 1 - step
            acc ← mkAppM ``LeanProofs.IPRA.BinderTactics.wkWith #[premises[jIdx]!, acc]
          items := items.push (pIdents[i]!.getId, ← inferType acc, acc)
        for (id, valExpr, initφ) in carried do
          let mut acc := valExpr
          if numAlls == 1 then
            acc ← shiftPrfClean origAx acc initφ
          else
            for _ in [:numAlls] do
              acc ← mkAppM ``LeanProofs.ConciseIPRA.Prf.shift #[acc]
          for step in [:numImps] do
            let jIdx := numImps - 1 - step
            acc ← mkAppM ``LeanProofs.IPRA.BinderTactics.wkWith #[premises[jIdx]!, acc]
          items := items.push (id.getId, ← inferType acc, acc)
        return items
      for (nm, ty, pf) in assertItems do
        curMVar ← curMVar.assert nm ty pf
        let (_, next) ← curMVar.intro1P
        curMVar := next
      if !clearIds.isEmpty then
        curMVar ← curMVar.tryClearMany clearIds
      setGoals (curMVar :: restGoals)
      let allIdents := pIdents ++ carried.map (·.1)
      if (numAlls > 0 || !userLs.isEmpty) && !allIdents.isEmpty then
        simpShiftAtHyps allIdents false userLs

/-! ## Tactic 6: `ipra_scope` -/

declare_syntax_cat ipraOptIdent
syntax ident : ipraOptIdent
syntax "_" : ipraOptIdent

declare_syntax_cat ipraShiftItem
syntax ident : ipraShiftItem
syntax ident " := " term : ipraShiftItem

section ScopeTactic

private def parseOptIdent : TSyntax `ipraOptIdent → TacticM (Option Ident)
  | `(ipraOptIdent| $id:ident) => return some id
  | `(ipraOptIdent| _) => return none
  | _ => throwUnsupportedSyntax

private def peelOneSucc? (e : Expr) : MetaM (Option Expr) := do
  let eW ← instantiateMVars (← whnfR e)
  if eW.isAppOfArity ``Nat.succ 1 then
    return some eW.getAppArgs[0]!
  -- A closed arity can reduce to a literal even when it arose by shifting.
  if let some k := natLitOf? eW then
    return if k == 0 then none else some (mkNatLit (k - 1))
  if eW.isAppOfArity ``HAdd.hAdd 6 then
    let a := eW.getAppArgs
    if let some k := natLitOf? a[5]! then
      if k == 1 then return some a[4]!
      if k ≥ 2 then return some (← mkAppM ``HAdd.hAdd #[a[4]!, mkNatLit (k - 1)])
  if eW.isAppOfArity ``Nat.add 2 then
    let a := eW.getAppArgs
    if let some k := natLitOf? a[1]! then
      if k == 1 then return some a[0]!
      if k ≥ 2 then return some (← mkAppM ``HAdd.hAdd #[a[0]!, mkNatLit (k - 1)])
  return none

private def runScope (idx1? idx2? : Option Ident) (twoBinders : Bool)
    (sh? delta? : Option Ident) (shiftItems : Array (TSyntax `ipraShiftItem)) : TacticM Unit := do
  let g :: rest ← getGoals | throwNoGoalsToBeSolved
  let (T, instSyn, nGoal, ΓGoal) ← g.withContext do
    let some (T, instSyn, _, nGoal, ΓGoal, _) ← parsePrfExpr? (← g.getType)
      | throwError "ipra_scope: expected a `Prf` goal, got `{← g.getType}`"
    pure (T, instSyn, nGoal, ΓGoal)
  let (nBase, nMid?) ← g.withContext do
    let some m1 ← peelOneSucc? nGoal
      | throwError "ipra_scope: goal arity `{nGoal}` does not have shape `n + 1`"
    if twoBinders then
      let some m0 ← peelOneSucc? m1
        | throwError "ipra_scope: goal arity `{nGoal}` does not have shape `n + 2`"
      pure (m0, some m1)
    else
      pure (m1, none)
  let mut defs : Array (Name × Expr × Expr) := #[]
  let (tyBase, tyMid?) ← g.withContext do
    let b ← mkAppM' T #[nBase]
    let m? ← nMid?.mapM (fun m => mkAppM' T #[m])
    pure (b, m?)
  let applyShift (x : Expr) : MetaM Expr := do
    let x1 ← mkAppOptM ``LeanProofs.ConciseIPRA.Syn.shift #[some T, some instSyn, some nBase, some x]
    if let some nMid := nMid? then
      mkAppOptM ``LeanProofs.ConciseIPRA.Syn.shift #[some T, some instSyn, some nMid, some x1]
    else
      pure x1
  -- `sh`
  if let some shId := sh? then
    let (shTy, shVal) ← g.withContext do
      withLocalDeclD `u tyBase fun u => do
        let body ← applyShift u
        let fn ← mkLambdaFVars #[u] body
        pure (← inferType fn, fn)
    defs := defs.push (shId.getId, shTy, shVal)
  -- index binder vars (`i` or `[r, i]`)
  if twoBinders then
    let nMid := nMid?.get!
    if let some rId := idx1? then
      let (rTy, rVal) ← g.withContext do
        let finMid ← mkAppM ``Fin #[nMid]
        let z0Mid ← mkAppOptM ``OfNat.ofNat #[some finMid, some (mkNatLit 0), none]
        let rIdx ← mkAppM ``Fin.succ #[z0Mid]
        let rVar ← mkAppOptM ``LeanProofs.ConciseIPRA.Syn.var
          #[some T, some instSyn, some nGoal, some rIdx]
        pure (← inferType rVar, rVar)
      defs := defs.push (rId.getId, rTy, rVal)
    if let some iId := idx2? then
      let (iTy, iVal) ← g.withContext do
        let finGoal ← mkAppM ``Fin #[nGoal]
        let z0 ← mkAppOptM ``OfNat.ofNat #[some finGoal, some (mkNatLit 0), none]
        let iVar ← mkAppOptM ``LeanProofs.ConciseIPRA.Syn.var
          #[some T, some instSyn, some nGoal, some z0]
        pure (← inferType iVar, iVar)
      defs := defs.push (iId.getId, iTy, iVal)
  else
    if let some iId := idx1? then
      let (iTy, iVal) ← g.withContext do
        let finGoal ← mkAppM ``Fin #[nGoal]
        let z0 ← mkAppOptM ``OfNat.ofNat #[some finGoal, some (mkNatLit 0), none]
        let iVar ← mkAppOptM ``LeanProofs.ConciseIPRA.Syn.var
          #[some T, some instSyn, some nGoal, some z0]
        pure (← inferType iVar, iVar)
      defs := defs.push (iId.getId, iTy, iVal)
  -- `Δ`
  if let some dId := delta? then
    let dTy ← g.withContext (inferType ΓGoal)
    defs := defs.push (dId.getId, dTy, ΓGoal)
  -- `shifting [...]` items (elaborate in original goal context `g`)
  let _ := tyMid?
  for item in shiftItems do
    let (resId, tmStx) ← match item with
      | `(ipraShiftItem| $x:ident) =>
        pure (mkIdent (Name.mkSimple (x.getId.toString ++ "'")), (x : Term))
      | `(ipraShiftItem| $lhs:ident := $rhs:term) =>
        pure (lhs, rhs)
      | _ => throwUnsupportedSyntax
    let (vTy, vVal) ← g.withContext do
      let xExpr ← elabTerm tmStx (some tyBase)
      let shifted ← applyShift xExpr
      pure (← inferType shifted, shifted)
    defs := defs.push (resId.getId, vTy, vVal)
  let mut curG := g
  for (nm, ty, val) in defs do
    let g1 ← curG.define nm ty val
    let (_, g2) ← g1.intro1P
    curG := g2
  setGoals (curG :: rest)

end ScopeTactic

/-- `ipra_scope i sh Δ (shifting [x, y₁ := y, …])?`:
introduce `let`-bindings for `sh u := Syn.shift u`, `i := var 0`, `Δ := ‹ctx›`, and shifted
aliases (`let x' := Syn.shift x` / `let y₁ := Syn.shift y`). Any leading name may be `_`. -/
syntax "ipra_scope " ipraOptIdent ipraOptIdent ipraOptIdent
  (" shifting " "[" ipraShiftItem,+ "]")? : tactic

/-- `ipra_scope [r, i] sh Δ (shifting [x, y₁ := y, …])?`:
two-binder form under `n + 2` introducing `let r := var (Fin.succ 0)`, `let i := var 0`,
`let sh u := Syn.shift (Syn.shift u)`, `let Δ := ‹ctx›`, and double-shifted aliases. -/
syntax "ipra_scope " "[" ipraOptIdent "," ipraOptIdent "]" ipraOptIdent ipraOptIdent
  (" shifting " "[" ipraShiftItem,+ "]")? : tactic

elab_rules : tactic
  | `(tactic| ipra_scope $iStx $shStx $dStx $[shifting [$xs,*]]?) => do
    let i? ← parseOptIdent iStx
    let sh? ← parseOptIdent shStx
    let d? ← parseOptIdent dStx
    let items := match xs with | some xs => xs.getElems | none => #[]
    runScope i? none false sh? d? items
  | `(tactic| ipra_scope [$rStx, $iStx] $shStx $dStx $[shifting [$xs,*]]?) => do
    let r? ← parseOptIdent rStx
    let i? ← parseOptIdent iStx
    let sh? ← parseOptIdent shStx
    let d? ← parseOptIdent dStx
    let items := match xs with | some xs => xs.getElems | none => #[]
    runScope r? i? true sh? d? items

/-! ## Tactic 7: `ipra_by_contra` and `ipra_by_cases` -/

section ClassicalQFTactics

private def mkAutoQFProof (φ : Expr) : TacticM Term := do
  let _ := φ
  `(term| by first
    | exact by trivial
    | exact by simp [LeanProofs.ConciseIPRA.Fm.QF, LeanProofs.IPRA.neg,
        LeanProofs.IPRA.le, LeanProofs.IPRA.lt])

private def assertBranchHyp0 (goal : MVarId) (bindId : Ident) : TacticM MVarId := do
  let (hyp0, ty) ← goal.withContext do
    let some (T, instSyn, ax, n, Γ, _) ← parsePrfExpr? (← goal.getType)
      | throwError "expected a `Prf` goal, got `{← goal.getType}`"
    let some (psi, tail) ← peelListCons? Γ
      | throwError "expected cons sequent context, got `{Γ}`"
    let h ← mkAppOptM ``LeanProofs.ConciseIPRA.Prf.hyp0
      #[some T, some instSyn, some ax, some n, some tail, some psi]
    pure (h, ← inferType h)
  let g1 ← goal.assert bindId.getId ty hyp0
  let (_, g2) ← g1.intro1P
  return g2

end ClassicalQFTactics

declare_syntax_cat ipraWithStar
syntax "with " "*" : ipraWithStar

/-- `ipra_by_contra h (hqf)? (with *)?`:
apply constructive `qf_dne` to a quantifier-free `PRAAx` goal `Γ ⊢ φ` (optionally supplying
`hqf : φ.QF`), optionally run `ipra_wk *`, and bind `h : (neg φ :: Γ) ⊢[PRAAx] neg φ`. -/
syntax "ipra_by_contra " ident (" (" term ")")? (ipraWithStar)? : tactic

/-- `ipra_by_cases h : φ (hqf)? (with *)?`:
split on a quantifier-free formula `φ` using `qf_em φ hqf`, optionally run `ipra_wk *` in each
branch, and bind `h : (φ :: Γ) ⊢ φ` / `h : (neg φ :: Γ) ⊢ neg φ` in the two branches. -/
syntax "ipra_by_cases " ident " : " term (" (" term ")")? (ipraWithStar)? : tactic

elab_rules : tactic
  | `(tactic| ipra_by_contra $h $[($qf?)]? $[$star?:ipraWithStar]?) => do
    let g0 :: rest ← getGoals | throwNoGoalsToBeSolved
    let φ ← g0.withContext do
      let some (_, _, ax, _, _, φ) ← parsePrfExpr? (← g0.getType)
        | throwError "ipra_by_contra: expected a `Prf` goal"
      unless ← withNewMCtxDepth (isDefEq ax (mkConst ``LeanProofs.ConciseIPRA.PRAAx)) do
        throwError "ipra_by_contra: expected a `PRAAx` derivation goal, got `{ax}`"
      pure φ
    let qfStx ← match qf? with | some q => pure q | none => mkAutoQFProof φ
    try
      evalTactic (← `(tactic| refine LeanProofs.IPRA.LogicTactics.qf_dne ($qfStx) ?_))
    catch e =>
      throwError "ipra_by_contra: could not apply `qf_dne` (goal may not be quantifier-free): {e.toMessageData}"
    if star?.isSome then
      evalTactic (← `(tactic| ipra_wk *))
    let gBot :: rem ← getGoals | throwNoGoalsToBeSolved
    let gBound ← assertBranchHyp0 gBot h
    let _ := rest
    setGoals (gBound :: rem)
  | `(tactic| ipra_by_cases $h : $φStx $[($qf?)]? $[$star?:ipraWithStar]?) => do
    let g0 :: rest ← getGoals | throwNoGoalsToBeSolved
    let n ← g0.withContext do
      let some (_, _, ax, n, _, _) ← parsePrfExpr? (← g0.getType)
        | throwError "ipra_by_cases: expected a `Prf` goal"
      unless ← withNewMCtxDepth (isDefEq ax (mkConst ``LeanProofs.ConciseIPRA.PRAAx)) do
        throwError "ipra_by_cases: expected a `PRAAx` derivation goal, got `{ax}`"
      pure n
    let (φTerm, qfTerm?) ← g0.withContext do
      let expectedTy ← mkAppOptM ``LeanProofs.ConciseIPRA.Fm
        #[some (mkConst ``LeanProofs.ConciseIPRA.PTm), some n]
      let tryElabFm? (t : Term) : TacticM Bool := do
        let st ← saveState
        let msgs ← Core.getMessageLog
        Core.setMessageLog {}
        try
          let e ← elabTerm t (some expectedTy)
          Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
          if (← Core.getMessageLog).hasErrors || e.hasSorry then
            Core.setMessageLog msgs
            restoreState st
            return false
          Core.setMessageLog (msgs ++ (← Core.getMessageLog))
          return true
        catch _ =>
          Core.setMessageLog msgs
          restoreState st
          return false
      if ← tryElabFm? φStx then
        return (φStx, qf?)
      if let some extraArg := qf? then
        let rebuilt : Term ← `(term| $φStx ($extraArg))
        if ← tryElabFm? rebuilt then
          return (rebuilt, none)
      if qf?.isNone then
        let peeled? : Option (Term × Term) :=
          match φStx with
          | `($f:term ($a:term)) => some (f, a)
          | _ =>
            if φStx.raw.isOfKind ``Lean.Parser.Term.app then
              let fn := φStx.raw[0]!
              let args := φStx.raw[1]!.getArgs
              if h : args.size > 0 then
                let last := args[args.size - 1]
                if last.isOfKind ``Lean.Parser.Term.paren && last.getArgs.size ≥ 2 then
                  let inner : Term := ⟨last[1]⟩
                  let base : Term :=
                    if args.size == 1 then ⟨fn⟩
                    else ⟨mkNode ``Lean.Parser.Term.app #[fn, mkNullNode args.pop]⟩
                  some (base, inner)
                else none
              else none
            else none
        if let some (base, inner) := peeled? then
          if ← tryElabFm? base then
            return (base, some inner)
      throwError "ipra_by_cases: expected a `Fm PTm {n}` formula for `{φStx}`"
    let qfStx ← match qfTerm? with | some q => pure q | none => mkAutoQFProof n
    try
      evalTactic (← `(tactic|
        refine LeanProofs.ConciseIPRA.Prf.orE
          (LeanProofs.IPRA.LogicTactics.qf_em ($φTerm) ($qfStx)) ?_ ?_))
    catch e =>
      throwError "ipra_by_cases: could not prove `{φTerm}` is quantifier-free: {e.toMessageData}"
    let [gPos, gNeg] ← getGoals
      | throwError "ipra_by_cases: unexpected subgoals splitting `qf_em`"
    setGoals [gPos]
    if star?.isSome then
      evalTactic (← `(tactic| ipra_wk *))
    let gPos1 :: _ ← getGoals | throwNoGoalsToBeSolved
    let gPosBound ← assertBranchHyp0 gPos1 h
    setGoals [gNeg]
    if star?.isSome then
      evalTactic (← `(tactic| ipra_wk *))
    let gNeg1 :: _ ← getGoals | throwNoGoalsToBeSolved
    let gNegBound ← assertBranchHyp0 gNeg1 h
    setGoals ([gPosBound, gNegBound] ++ rest)

end LeanProofs.IPRA.LogicTactics
