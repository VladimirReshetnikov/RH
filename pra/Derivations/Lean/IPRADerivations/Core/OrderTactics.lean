import IPRADerivations.Core.CertificateTactics
import IPRADerivations.Core.ProdLemmas

/-!
# Positivity and automated polynomial order-certificate tactics

This zero-fan-out leaf tactic module extends `Core/CertificateTactics` and `Core/ProdLemmas`
with three high-leverage automation tactics that do not touch the shared `Core/` DAG:

* `ipra_pos ([h₁, …])? (using [d₁, …])?` / `ipra_pos with [h₁, …] (using [d₁, …])?`:
  automatically prove positivity goals in any of the canonical iPRA encodings
  (`le one t`, `le (succ zero) t`, `lt zero t`, `t ≐ succ (pred t)`, `neg (t ≐ zero)`,
  `neg (ZT.eq (ZT.ofNat t) (ZT.natLit 0))`) by combining context hypotheses, transitivity and
  congruence propagation, factor extraction from positive products, and structural decomposition
  over numerals (`O(1)` via `one_le_num` without unfolding `PTm.num`), `succ`, `*`, `+`, `pw`,
  `factF` (`fact`), `isqrt (succ _)`, and `monus` from strict bounds.
* `ipra_le! (with [h₁, …])? (using [d₁, …])?`:
  automatically derive natural-number order goals `Γ ⊢[PRAAx] le a b` / `lt a b` by
  normalizing terms into sparse multivariate polynomials over `Rat`, harvesting local (or
  supplied) `le`/`lt`/`zle`/equation hypotheses with bounded monomial lifting, solving the
  exact nonnegative linear certificate problem via Bland's-rule Phase-1 simplex, reconstructing
  explicit `Nonneg` and ring-equality proofs in the kernel (`le_of_comb` / `le_of_comb_mul`),
  and falling back to structural monotonicity (`pw_le_pw`, `pw_le_pw_exp`, `Common.mul_le_mul`,
  `Common.add_le_add`, `Order.succ_le_succ`).
* `ipra_zle! (with [h₁, …])? (using [d₁, …])?`:
  automatically derive integer-term order goals `Γ ⊢[PRAAx] zle u v` using the same
  exact-`Rat` certificate engine over `ZT.toZ`, `zsl`, `sl`, `nn_zsq`, `ZT.toZ_eq`, and `natEq`,
  supporting denominator clearing (`zle_of_comb`, `zle_of_comb_two`, `zle_of_comb_mul`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs true
set_option linter.unusedVariables true

namespace LeanProofs.IPRA.OrderTactics

open LeanProofs.ConciseIPRA
open Syn
open scoped Fm
open LeanProofs.ConciseIPRA.PTm (zero succ)
open LeanProofs.IPRA.PTm (monus pred num)

section KernelHelpers

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `1 ≤ num k` proved in `O(1)` without unfolding `PTm.num k`. -/
theorem one_le_num {k : ℕ} (hk : 1 ≤ k) : Γ ⊢[PRAAx] le one (num k) := by
  refine le_of_comb ((k - 1 : ℕ) : Groth (Q Γ)) ?_ (nn_natCast _)
  ipra_norm
  push_cast [hk]
  ring

/-- `num a ≤ num b` proved in `O(1)` without unfolding numerals. -/
theorem num_le_num {a b : ℕ} (h : a ≤ b) : Γ ⊢[PRAAx] le (num a) (num b) := by
  refine le_of_comb ((b - a : ℕ) : Groth (Q Γ)) ?_ (nn_natCast _)
  ipra_norm
  push_cast [h]
  ring

/-- `1 ≤ a → 1 ≤ a + b`. -/
theorem one_le_add_right {a b : PTm n} (ha : Γ ⊢[PRAAx] le one a) : Γ ⊢[PRAAx] le one (a + b) :=
  le_trans ha (le_add_right a b)

/-- `1 ≤ b → 1 ≤ a + b`. -/
theorem one_le_add_left {a b : PTm n} (hb : Γ ⊢[PRAAx] le one b) : Γ ⊢[PRAAx] le one (a + b) :=
  le_trans hb (le_add_left b a)

/-- Every bounded factorial code `ap2 factF x y` (including `Analysis.Products.fact x`) is `≥ 1`. -/
theorem factF_one_le (x y : PTm n) : Γ ⊢[PRAAx] le one (ap2 factF x y) :=
  prod_one_le_bounded (succ (var 0)) y x
    (.allI (.impI (by simpa [inst2] using Common.one_le_succ (Γ := _) (var 0))))

/-- `1 ≤ a → ¬(a = 0)`. -/
theorem ne_zero_of_one_le {a : PTm n} (h : Γ ⊢[PRAAx] le one a) : Γ ⊢[PRAAx] neg (a ≐ zero) :=
  Order.ne_symm (Common.ne_of_lt (a := zero) h)

/-- `¬(a = 0) → 1 ≤ a`. -/
theorem one_le_of_ne_zero {a : PTm n} (h : Γ ⊢[PRAAx] neg (a ≐ zero)) : Γ ⊢[PRAAx] le one a :=
  .orE (zero_or_succ a) (.botE _ (.impE h.wk Prf.hyp0)) (Order.zero_lt_of_eq_succ Prf.hyp0)

/-- `1 ≤ d → ¬(ZT.ofNat d = ZT.natLit 0)`. -/
theorem zt_ofNat_nonzero_of_one_le {d : PTm n} (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] neg (ZT.eq (ZT.ofNat d) (ZT.natLit 0)) := by
  refine .impI ?_
  have eq0 : (ZT.eq (ZT.ofNat d) (ZT.natLit 0) :: Γ) ⊢[PRAAx] d ≐ zero :=
    (add_zero d).eqSymm.eqTrans (Prf.hyp0.eqTrans (add_zero zero))
  exact lt_zero_absurd _ (le_congr (.eqRefl _) eq0 hd.wk)

/-- `1 ≤ a * b → 1 ≤ a`. -/
theorem one_le_of_mul_left {a b : PTm n} (h : Γ ⊢[PRAAx] le one (a * b)) : Γ ⊢[PRAAx] le one a :=
  one_le_of_ne_zero (.impI (lt_zero_absurd _
    (le_congr (.eqRefl _) ((congrMul Prf.hyp0 (.eqRefl _)).eqTrans (zero_mul _)) h.wk)))

/-- `1 ≤ a * b → 1 ≤ b`. -/
theorem one_le_of_mul_right {a b : PTm n} (h : Γ ⊢[PRAAx] le one (a * b)) : Γ ⊢[PRAAx] le one b :=
  one_le_of_ne_zero (.impI (lt_zero_absurd _
    (le_congr (.eqRefl _) ((congrMul (.eqRefl _) Prf.hyp0).eqTrans (mul_zero _)) h.wk)))

/-- Derive `a ≤ b` from a positive integer multiplier `k * (ι b - ι a) = z` with `Nonneg Γ z`. -/
theorem le_of_comb_mul {k : ℕ} (hk : 1 ≤ k) {a b : PTm n} (z : Groth (Q Γ))
    (hz : (k : Groth (Q Γ)) * (Groth.ι (Q.mk Γ b) - Groth.ι (Q.mk Γ a)) = z) (h : Nonneg Γ z) :
    Γ ⊢[PRAAx] le a b := by
  refine Common.mul_cancel_le (one_le_num hk) (le_of_comb z ?_ h)
  simp only [Q.mk_mul, Q.mk_num, map_mul, map_natCast]
  linear_combination hz

/-- Derive `zle u v` from a positive integer multiplier `k * (toZ v - toZ u) = z` with `Nonneg Γ z`. -/
theorem zle_of_comb_mul {k : ℕ} (hk : 1 ≤ k) {u v : ZT n} (z : Groth (Q Γ))
    (hz : (k : Groth (Q Γ)) * (ZT.toZ Γ v - ZT.toZ Γ u) = z) (h : Nonneg Γ z) :
    Γ ⊢[PRAAx] zle u v := by
  refine Common.mul_cancel_le (one_le_num hk) (le_of_comb z ?_ h)
  simp only [toZ_def, Q.mk_num, Q.mk_add, Q.mk_mul, map_add, map_mul, map_natCast] at hz ⊢
  linear_combination hz

end KernelHelpers

/-! ## MetaM Shared Parsing, Positivity Solver, and Exact-`Rat` Certificate Engine -/

open Lean Elab Tactic Meta

private partial def natLitOf? : Expr → Option Nat
  | .lit (.natVal k) => some k
  | .const ``Nat.zero _ => some 0
  | .app (.const ``Nat.succ _) k => (natLitOf? k).map (· + 1)
  | e =>
    if e.isAppOfArity ``OfNat.ofNat 3 then
      natLitOf? e.getAppArgs[1]!
    else
      none

private def mkNatLe1 (k : Nat) : MetaM Expr := do
  mkAppOptM ``Nat.le_of_ble_eq_true #[some (mkNatLit 1), some (mkNatLit k), some (← mkEqRefl (mkConst ``Bool.true))]

private def parsePrfGoal (goal : MVarId) : MetaM (Expr × Expr × Expr) :=
  goal.withContext do
    let ty ← instantiateMVars (← whnfR (← goal.getType))
    match ty.getAppFn.constName?, ty.getAppArgs with
    | some ``LeanProofs.ConciseIPRA.Prf, #[_, _, ax, n, Γ, φ] =>
      unless ← withNewMCtxDepth (isDefEq ax (mkConst ``LeanProofs.ConciseIPRA.PRAAx)) do
        throwError "expected a `PRAAx` derivation goal, got theory `{ax}`"
      return (n, Γ, ← instantiateMVars (← whnfR φ))
    | _, _ =>
      throwError "expected a `Prf` goal, got `{ty}`"

private def checkPrfExpr? (e n Γ : Expr) : MetaM (Option Expr) := do
  let ty ← instantiateMVars (← whnfR (← inferType e))
  match ty.getAppFn.constName?, ty.getAppArgs with
  | some ``LeanProofs.ConciseIPRA.Prf, #[_, _, ax', n', Γ', φ] =>
    if !(← withNewMCtxDepth (isDefEq ax' (mkConst ``LeanProofs.ConciseIPRA.PRAAx))) then
      return none
    if !(← withNewMCtxDepth (isDefEq n' n)) then
      return none
    if !(← withNewMCtxDepth (isDefEq Γ' Γ)) then
      return none
    return some (← instantiateMVars (← whnfR φ))
  | _, _ =>
    return none

private def checkPrfExprStrict (label : MessageData) (e n Γ : Expr) : MetaM Expr := do
  let ty ← instantiateMVars (← whnfR (← inferType e))
  match ty.getAppFn.constName?, ty.getAppArgs with
  | some ``LeanProofs.ConciseIPRA.Prf, #[_, _, ax', n', Γ', φ] =>
    unless ← isDefEq ax' (mkConst ``LeanProofs.ConciseIPRA.PRAAx) do
      throwError "{label} has theory `{ax'}`, expected `PRAAx`"
    unless ← isDefEq n' n do
      throwError "{label} has variable arity `{n'}`, expected `{n}`"
    unless ← isDefEq Γ' Γ do
      throwError "{label} has context `{Γ'}`, expected `{Γ}`"
    return ← instantiateMVars (← whnfR φ)
  | _, _ =>
    throwError "{label} is not an object-language derivation (`Prf`), got `{ty}`"

private def matchPTmZero? (e : Expr) : Bool :=
  e.isAppOfArity ``LeanProofs.ConciseIPRA.PTm.zero 1

private def matchPTmSucc? (e : Expr) : Option Expr :=
  if e.isAppOfArity ``LeanProofs.ConciseIPRA.PTm.succ 2 then some e.getAppArgs[1]! else none

private def matchPTmOne? (e : Expr) : Bool :=
  if e.isAppOfArity ``LeanProofs.IPRA.one 1 then true
  else match matchPTmSucc? e with
    | some inner => matchPTmZero? inner
    | none => false

private def matchPTmTwo? (e : Expr) : Bool :=
  if e.isAppOfArity ``LeanProofs.IPRA.two 1 then true
  else match matchPTmSucc? e with
    | some inner => matchPTmOne? inner
    | none => false

private def matchPTmNum? (e : Expr) : Option Nat :=
  if e.isAppOfArity ``LeanProofs.IPRA.PTm.num 2 then
    natLitOf? e.getAppArgs[1]!
  else
    none

private def matchPTmBin? (opH opCls opRaw : Name) (e : Expr) : Option (Expr × Expr) :=
  if e.isAppOfArity opH 6 then
    let a := e.getAppArgs
    some (a[4]!, a[5]!)
  else if e.isAppOfArity opCls 4 then
    let a := e.getAppArgs
    some (a[2]!, a[3]!)
  else if e.isAppOfArity opRaw 3 then
    let a := e.getAppArgs
    some (a[1]!, a[2]!)
  else
    none

private def matchPTmAdd? := matchPTmBin? ``HAdd.hAdd ``Add.add `LeanProofs.IPRA.PTm.add
private def matchPTmMul? := matchPTmBin? ``HMul.hMul ``Mul.mul `LeanProofs.IPRA.PTm.mul

private def matchPw? (e : Expr) : Option (Expr × Expr) :=
  if e.isAppOfArity ``LeanProofs.IPRA.pw 3 then
    let a := e.getAppArgs
    some (a[1]!, a[2]!)
  else if e.isAppOfArity ``LeanProofs.IPRA.ap2 4 then
    let a := e.getAppArgs
    if a[1]!.isAppOf ``LeanProofs.IPRA.powF then
      some (a[3]!, a[2]!)
    else
      none
  else
    none

private def matchFactF? (e : Expr) : Option (Expr × Expr) :=
  if e.isAppOfArity ``LeanProofs.IPRA.ap2 4 then
    let a := e.getAppArgs
    if a[1]!.isAppOf ``LeanProofs.IPRA.factF then
      some (a[2]!, a[3]!)
    else
      none
  else
    none

private def matchIsqrtSucc? (e : Expr) : Option Expr :=
  if e.isAppOfArity ``LeanProofs.IPRA.isqrt 2 then
    match matchPTmSucc? e.getAppArgs[1]! with
    | some z => some z
    | none => none
  else
    none

private def matchPTmMonus? (e : Expr) : Option (Expr × Expr) :=
  if e.isAppOfArity ``LeanProofs.IPRA.PTm.monus 3 then
    let a := e.getAppArgs
    some (a[1]!, a[2]!)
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

private def matchZle? (φ : Expr) : Option (Expr × Expr) :=
  if φ.isAppOfArity ``LeanProofs.IPRA.zle 3 then
    let a := φ.getAppArgs
    some (a[1]!, a[2]!)
  else
    none

private def matchFmEq? (φ : Expr) : Option (Expr × Expr) :=
  if φ.isAppOfArity ``LeanProofs.ConciseIPRA.Fm.eq 4 then
    let a := φ.getAppArgs
    some (a[2]!, a[3]!)
  else
    none

private def matchZtEq? (φ : Expr) : Option (Expr × Expr) :=
  if φ.isAppOfArity ``LeanProofs.IPRA.ZT.eq 3 then
    let a := φ.getAppArgs
    some (a[1]!, a[2]!)
  else
    none

private def matchNeg? (φ : Expr) : Option Expr :=
  if φ.isAppOfArity ``LeanProofs.IPRA.neg 2 then
    some φ.getAppArgs[1]!
  else if φ.isAppOfArity ``LeanProofs.ConciseIPRA.Fm.imp 4 then
    let a := φ.getAppArgs
    if a[3]!.isAppOfArity ``LeanProofs.ConciseIPRA.Fm.bot 2 then some a[2]! else none
  else
    none

private def exprEqSafe (a b : Expr) : MetaM Bool := do
  if a == b then return true
  withTransparency .reducible (withNewMCtxDepth (isDefEq a b))

private def isProtectedHead (fn : Name) : Bool :=
  fn == ``LeanProofs.IPRA.PTm.num ||
  fn == ``LeanProofs.ConciseIPRA.PTm.zero ||
  fn == ``LeanProofs.ConciseIPRA.PTm.succ ||
  fn == ``LeanProofs.ConciseIPRA.PTm.app ||
  fn == ``LeanProofs.ConciseIPRA.Syn.var ||
  fn == ``LeanProofs.ConciseIPRA.Syn.subst ||
  fn == ``LeanProofs.ConciseIPRA.Syn.shift ||
  fn == ``LeanProofs.IPRA.ap1 ||
  fn == ``LeanProofs.IPRA.ap2 ||
  fn == ``LeanProofs.IPRA.isqrt ||
  fn == ``LeanProofs.IPRA.PTm.monus ||
  fn == ``LeanProofs.IPRA.PTm.pred ||
  fn == ``LeanProofs.IPRA.pw ||
  fn == ``LeanProofs.IPRA.ZT.ofNat ||
  fn == ``LeanProofs.IPRA.ZT.natLit ||
  fn == ``LeanProofs.IPRA.ZT.mk ||
  fn == ``LeanProofs.IPRA.ZT.sq ||
  fn == ``HAdd.hAdd || fn == ``Add.add || fn == `LeanProofs.IPRA.PTm.add ||
  fn == ``HMul.hMul || fn == ``Mul.mul || fn == `LeanProofs.IPRA.PTm.mul ||
  fn == ``HSub.hSub || fn == ``Sub.sub || fn == ``Neg.neg

private def isPTmArithHead (e : Expr) : Bool :=
  matchPTmZero? e || matchPTmOne? e || matchPTmTwo? e ||
  (matchPTmNum? e).isSome || (matchPTmSucc? e).isSome ||
  (matchPTmAdd? e).isSome || (matchPTmMul? e).isSome

private def isPTmPosConstHead (e : Expr) : Bool :=
  matchPTmOne? e || matchPTmTwo? e || (matchPTmNum? e).isSome || (matchPTmSucc? e).isSome

private def isZTArithHead (e : Expr) : Bool :=
  e.isAppOfArity ``LeanProofs.IPRA.ZT.ofNat 2 ||
  e.isAppOfArity ``LeanProofs.IPRA.ZT.natLit 2 ||
  e.isAppOfArity ``LeanProofs.IPRA.ZT.mk 3 ||
  e.isAppOfArity ``LeanProofs.IPRA.ZT.sq 2 ||
  (matchPTmAdd? e).isSome ||
  (matchPTmMul? e).isSome ||
  (matchPTmBin? ``HSub.hSub ``Sub.sub ``HSub.hSub e).isSome ||
  e.isAppOfArity ``Neg.neg 3

private partial def unfoldToArith? (unfoldAbbrevs : Bool) (isArith : Expr → Bool)
    (extraUnfold : NameSet) (e : Expr) (fuel : Nat := 16) : MetaM (Option Expr) := do
  let mut cur ← instantiateMVars e
  if isArith cur then
    return some cur
  for _ in [:fuel] do
    let next? ← do
      if cur.isFVar then
        let decl ← cur.fvarId!.getDecl
        if let some v := decl.value? then
          pure (some (← instantiateMVars v))
        else
          pure none
      else if let some fn := cur.getAppFn.constName? then
        if !isProtectedHead fn && (extraUnfold.contains fn || (unfoldAbbrevs && (← isReducible fn))) then
          if let some cur' ← unfoldDefinition? cur then
            pure (some (← instantiateMVars cur'))
          else
            pure none
        else
          pure none
      else
        pure none
    let some nxt := next? | return none
    cur := nxt
    if isArith cur then
      return some cur
  return none

private def extractUnfoldNames (simpLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) :
    MetaM NameSet := do
  let mut out : NameSet := {}
  for ls in simpLs do
    match ls with
    | `(Lean.Parser.Tactic.simpLemma| $t:term) =>
      if t.raw.isIdent then
        try
          let c ← resolveGlobalConstNoOverload t
          out := out.insert c
        catch _ => pure ()
    | _ => pure ()
  return out

private def unfoldOneSafe? (t : Expr) : MetaM (Option Expr) := do
  if t.isFVar then
    let decl ← t.fvarId!.getDecl
    if let some v := decl.value? then
      return some (← instantiateMVars v)
    return none
  if let some fn := t.getAppFn.constName? then
    if !isProtectedHead fn then
      if let some t' ← unfoldDefinition? t then
        return some (← instantiateMVars t')
  return none

/-! ### `ipra_pos`: Structural Positivity Solver -/

private structure PosEnv where
  n : Expr
  Γ : Expr
  posList : Array (Expr × Expr) := #[]
  leEdges : Array (Expr × Expr × Expr) := #[]
  ltEdges : Array (Expr × Expr × Expr) := #[]
  eqEdges : Array (Expr × Expr × Expr) := #[]

private def PosEnv.findPos? (env : PosEnv) (t : Expr) : MetaM (Option Expr) := do
  for (a, pf) in env.posList do
    if a == t then return some pf
  for (a, pf) in env.posList do
    if ← withTransparency .reducible (withNewMCtxDepth (isDefEq a t)) then
      return some pf
  return none

private partial def PosEnv.insertPos (env : PosEnv) (a pf : Expr) (splitDepth : Nat := 3) :
    MetaM PosEnv := do
  let a ← instantiateMVars a
  if (← env.findPos? a).isSome then
    return env
  let mut env' := { env with posList := env.posList.push (a, pf) }
  if splitDepth > 0 then
    if let some (x, y) := matchPTmMul? a then
      let pfL ← mkAppM ``LeanProofs.IPRA.OrderTactics.one_le_of_mul_left #[pf]
      let pfR ← mkAppM ``LeanProofs.IPRA.OrderTactics.one_le_of_mul_right #[pf]
      env' ← env'.insertPos x pfL (splitDepth - 1)
      env' ← env'.insertPos y pfR (splitDepth - 1)
  return env'

private def PosEnv.addFact (env : PosEnv) (pf φ : Expr) : MetaM PosEnv := do
  let mut env := env
  if let some (a, b) := matchLe? φ then
    env := { env with leEdges := env.leEdges.push (a, b, pf) }
    let aNorm := (← unfoldToArith? true isPTmPosConstHead {} a).getD a
    if let some a' := matchPTmSucc? a then
      env := { env with ltEdges := env.ltEdges.push (a', b, pf) }
    if matchPTmOne? aNorm then
      env ← env.insertPos b pf
    else if matchPTmTwo? aNorm then
      let twoPos ← mkAppOptM ``LeanProofs.IPRA.Common.one_le_two #[some env.n, some env.Γ]
      let oneB ← mkAppM ``LeanProofs.IPRA.le_trans #[twoPos, pf]
      env ← env.insertPos b oneB
    else if let some k := matchPTmNum? aNorm then
      if k >= 1 then
        let oneNum ← mkAppOptM ``LeanProofs.IPRA.OrderTactics.one_le_num #[some env.n, some env.Γ, some (mkNatLit k), some (← mkNatLe1 k)]
        let oneB ← mkAppM ``LeanProofs.IPRA.le_trans #[oneNum, pf]
        env ← env.insertPos b oneB
    else if let some a' := matchPTmSucc? aNorm then
      let oneSucc ← mkAppOptM ``LeanProofs.IPRA.Common.one_le_succ #[some env.n, some env.Γ, some a']
      let oneB ← mkAppM ``LeanProofs.IPRA.le_trans #[oneSucc, pf]
      env ← env.insertPos b oneB
  else if let some (a, b) := matchLt? φ then
    env := { env with ltEdges := env.ltEdges.push (a, b, pf), leEdges := env.leEdges.push (← mkAppM ``LeanProofs.ConciseIPRA.PTm.succ #[a], b, pf) }
    if matchPTmZero? a then
      env ← env.insertPos b pf
    else
      let oneSucc ← mkAppOptM ``LeanProofs.IPRA.Common.one_le_succ #[some env.n, some env.Γ, some a]
      let oneB ← mkAppM ``LeanProofs.IPRA.le_trans #[oneSucc, pf]
      env ← env.insertPos b oneB
  else if let some (a, b) := matchFmEq? φ then
    let bSymm ← mkAppM ``LeanProofs.ConciseIPRA.Prf.eqSymm #[pf]
    env := { env with eqEdges := (env.eqEdges.push (a, b, pf)).push (b, a, bSymm) }
    if let some b' := matchPTmSucc? b then
      let isPredEq ←
        if b'.isAppOfArity ``LeanProofs.IPRA.PTm.pred 2 then
          exprEqSafe b'.getAppArgs[1]! a
        else
          pure false
      if isPredEq then
        let oneA ← mkAppM ``LeanProofs.IPRA.Common.one_le_of_pos #[pf]
        env ← env.insertPos a oneA
      else
        let oneA ← mkAppM ``LeanProofs.IPRA.Order.zero_lt_of_eq_succ #[pf]
        env ← env.insertPos a oneA
  else if let some inner := matchNeg? φ then
    if let some (a, b) := matchFmEq? inner then
      if matchPTmZero? b then
        let oneA ← mkAppM ``LeanProofs.IPRA.OrderTactics.one_le_of_ne_zero #[pf]
        env ← env.insertPos a oneA
  return env

private def PosEnv.propagate (env : PosEnv) : MetaM PosEnv := do
  let mut env := env
  for _ in [:6] do
    let prev := env.posList.size
    for (a, b, pfLe) in env.leEdges do
      if let some pfA ← env.findPos? a then
        let pfB ← mkAppM ``LeanProofs.IPRA.le_trans #[pfA, pfLe]
        env ← env.insertPos b pfB
    for (a, b, eqAB) in env.eqEdges do
      if let some pfA ← env.findPos? a then
        let oneRefl ← mkAppOptM ``LeanProofs.ConciseIPRA.Prf.eqRefl
          #[some (mkConst ``LeanProofs.ConciseIPRA.PTm), none, some (mkConst ``LeanProofs.ConciseIPRA.PRAAx),
            some env.n, some env.Γ, some (← mkAppOptM ``LeanProofs.IPRA.one #[some env.n])]
        let pfB ← mkAppM ``LeanProofs.IPRA.le_congr #[oneRefl, eqAB, pfA]
        env ← env.insertPos b pfB
    if env.posList.size == prev then break
  return env

private partial def solvePos (env : PosEnv) (t : Expr) (visited : Array Expr := #[]) (fuel : Nat := 32) :
    MetaM (Option Expr) := do
  let t ← instantiateMVars t
  if let some pf ← env.findPos? t then
    return some pf
  if fuel == 0 then
    return none
  if matchPTmOne? t then
    let oneE ← mkAppOptM ``LeanProofs.IPRA.one #[some env.n]
    return some (← mkAppOptM ``LeanProofs.IPRA.le_refl #[some env.n, some env.Γ, some oneE])
  if matchPTmTwo? t then
    return some (← mkAppOptM ``LeanProofs.IPRA.Common.one_le_two #[some env.n, some env.Γ])
  if let some k := matchPTmNum? t then
    if k >= 1 then
      return some (← mkAppOptM ``LeanProofs.IPRA.OrderTactics.one_le_num #[some env.n, some env.Γ, some (mkNatLit k), some (← mkNatLe1 k)])
  if let some a := matchPTmSucc? t then
    return some (← mkAppOptM ``LeanProofs.IPRA.Common.one_le_succ #[some env.n, some env.Γ, some a])
  if let some (x, y) := matchFactF? t then
    return some (← mkAppOptM ``LeanProofs.IPRA.OrderTactics.factF_one_le #[some env.n, some env.Γ, some x, some y])
  if let some z := matchIsqrtSucc? t then
    return some (← mkAppOptM ``LeanProofs.IPRA.Isqrt.one_le_succ #[some env.n, some env.Γ, some z])
  if let some (a, b) := matchPTmMul? t then
    if let some pa ← solvePos env a visited (fuel - 1) then
      if let some pb ← solvePos env b visited (fuel - 1) then
        return some (← mkAppM ``LeanProofs.IPRA.Common.one_le_mul #[a, b, pa, pb])
  if let some (a, b) := matchPTmAdd? t then
    if let some pa ← solvePos env a visited (fuel - 1) then
      return some (← mkAppOptM ``LeanProofs.IPRA.OrderTactics.one_le_add_right #[some env.n, some env.Γ, some a, some b, some pa])
    if let some pb ← solvePos env b visited (fuel - 1) then
      return some (← mkAppOptM ``LeanProofs.IPRA.OrderTactics.one_le_add_left #[some env.n, some env.Γ, some a, some b, some pb])
  if let some (a, m) := matchPw? t then
    if let some pa ← solvePos env a visited (fuel - 1) then
      return some (← mkAppM ``LeanProofs.IPRA.pw_one_le #[pa, m])
  if let some (b, a) := matchPTmMonus? t then
    for (a', b', pf) in env.ltEdges do
      if (← exprEqSafe a a') && (← exprEqSafe b b') then
        return some (← mkAppM ``LeanProofs.IPRA.Common.one_le_monus_of_lt #[a', b', pf])
  if let some t' ← unfoldOneSafe? t then
    if let some pf ← solvePos env t' visited (fuel - 1) then
      return some pf
  for (a, b, eqAB) in env.eqEdges do
    if ← exprEqSafe b t then
      let mut seen := false
      for v in visited do
        if ← exprEqSafe v a then seen := true; break
      if !seen then
        if let some pa ← solvePos env a (visited.push a) (fuel - 1) then
          let oneRefl ← mkAppOptM ``LeanProofs.ConciseIPRA.Prf.eqRefl
            #[some (mkConst ``LeanProofs.ConciseIPRA.PTm), none, some (mkConst ``LeanProofs.ConciseIPRA.PRAAx),
              some env.n, some env.Γ, some (← mkAppOptM ``LeanProofs.IPRA.one #[some env.n])]
          return some (← mkAppM ``LeanProofs.IPRA.le_congr #[oneRefl, eqAB, pa])
  return none

private def runPosTactic (extraTerms : Array Term) (simpLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) :
    TacticM Unit := do
  if !simpLs.isEmpty then
    withOptions (fun o => o.setBool `linter.unusedSimpArgs false) do
      try
        evalTactic (← `(tactic| dsimp only [$simpLs,*] at *))
      catch _ =>
        try evalTactic (← `(tactic| dsimp only [$simpLs,*])) catch _ => pure ()
  let goal ← getMainGoal
  let (n, Γ, φ) ← parsePrfGoal goal
  -- Normalize non-canonical positivity target shapes to `Γ ⊢[PRAAx] le one t`
  let targetTerm ← goal.withContext do
    if let some (a, b) := matchLe? φ then
      if matchPTmOne? a then pure b
      else throwError "ipra_pos: expected `le one t` or positivity goal, got `{φ}`"
    else if let some (a, b) := matchLt? φ then
      if matchPTmZero? a then pure b
      else throwError "ipra_pos: expected `lt zero t` or positivity goal, got `{φ}`"
    else if let some (lhs, rhs) := matchFmEq? φ then
      let mut ok := false
      if let some inner := matchPTmSucc? rhs then
        if inner.isAppOfArity ``LeanProofs.IPRA.PTm.pred 2 then
          if ← exprEqSafe inner.getAppArgs[1]! lhs then
            ok := true
      if !ok then
        throwError "ipra_pos: expected `t ≐ succ (pred t)` positivity equation, got `{φ}`"
      evalTactic (← `(tactic| refine LeanProofs.IPRA.Common.pos_of_one_le ?_))
      pure lhs
    else if let some inner := matchNeg? φ then
      if let some (a, b) := matchFmEq? inner then
        if matchPTmZero? b then
          evalTactic (← `(tactic| refine LeanProofs.IPRA.OrderTactics.ne_zero_of_one_le ?_))
          pure a
        else
          throwError "ipra_pos: expected `neg (t ≐ zero)`, got `{φ}`"
      else if let some (u, v) := matchZtEq? inner then
        if u.isAppOfArity ``LeanProofs.IPRA.ZT.ofNat 2 &&
           v.isAppOfArity ``LeanProofs.IPRA.ZT.natLit 2 &&
           natLitOf? v.getAppArgs[1]! == some 0 then
          evalTactic (← `(tactic| refine LeanProofs.IPRA.OrderTactics.zt_ofNat_nonzero_of_one_le ?_))
          pure u.getAppArgs[1]!
        else
          throwError "ipra_pos: expected `neg (ZT.eq (ZT.ofNat t) (ZT.natLit 0))`, got `{φ}`"
      else
        throwError "ipra_pos: unsupported negation positivity goal `{φ}`"
    else
      throwError "ipra_pos: unsupported goal formula `{φ}`"
  let subGoal ← getMainGoal
  subGoal.withContext do
    let mut env : PosEnv := { n, Γ }
    let lctx ← getLCtx
    for ldecl in lctx do
      if !ldecl.isImplementationDetail then
        if let some hφ ← checkPrfExpr? ldecl.toExpr n Γ then
          env ← env.addFact ldecl.toExpr hφ
    for hStx in extraTerms do
      let h ← elabTerm hStx none
      let hφ ← checkPrfExprStrict m!"positivity hint `{hStx}`" h n Γ
      env ← env.addFact h hφ
    env ← env.propagate
    let some pf ← solvePos env targetTerm |
      throwError "ipra_pos: could not prove positivity of `{targetTerm}`"
    let expected ← mkAppOptM ``LeanProofs.ConciseIPRA.Prf
      #[some (mkConst ``LeanProofs.ConciseIPRA.PTm), none, some (mkConst ``LeanProofs.ConciseIPRA.PRAAx),
        some n, some Γ, some (← mkAppM ``LeanProofs.IPRA.le
          #[← mkAppOptM ``LeanProofs.IPRA.one #[some n], targetTerm])]
    let pfTy ← inferType pf
    let ok ←
      if ← withTransparency .reducible (isDefEq pfTy expected) then pure true
      else isDefEq pfTy expected
    unless ok do
      throwError "ipra_pos: internal type mismatch for `{targetTerm}`"
    subGoal.assign pf
    replaceMainGoal []

/-- `ipra_pos ([h₁, …])? (using [d₁, …])?`: prove `le one t`, `le (succ zero) t`, `lt zero t`,
`t ≐ succ (pred t)`, `neg (t ≐ zero)`, or `neg (ZT.eq (ZT.ofNat t) (ZT.natLit 0))`. -/
syntax "ipra_pos" (" [" term,* "]")? (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

/-- `ipra_pos with [h₁, …] (using [d₁, …])?`: same with explicit `with` keyword. -/
syntax "ipra_pos" " with " "[" term,* "]" (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

elab_rules : tactic
  | `(tactic| ipra_pos $[[$hs,*]]? $[using [$ls,*]]?) => do
    let extra := match hs with | some hs => hs.getElems | none => #[]
    let simpLs := match ls with | some ls => ls.getElems | none => #[]
    runPosTactic extra simpLs
  | `(tactic| ipra_pos with [$hs,*] $[using [$ls,*]]?) => do
    let simpLs := match ls with | some ls => ls.getElems | none => #[]
    runPosTactic hs.getElems simpLs

/-! ### Sparse Multivariate Polynomials & Exact-`Rat` Phase-1 Simplex -/

private abbrev Mono := Array (Nat × Nat)
private abbrev Poly := Array (Mono × Rat)

private def cmpMono (a b : Mono) : Ordering := Id.run do
  let lenA := a.size
  let lenB := b.size
  let minL := min lenA lenB
  for i in [:minL] do
    let (ia, ea) := a[i]!
    let (ib, eb) := b[i]!
    if ia < ib then return .lt
    if ia > ib then return .gt
    if ea < eb then return .lt
    if ea > eb then return .gt
  return compare lenA lenB

private def mulMono (a b : Mono) : Mono := Id.run do
  let mut out : Mono := #[]
  let mut i := 0
  let mut j := 0
  while i < a.size && j < b.size do
    let (ia, ea) := a[i]!
    let (ib, eb) := b[j]!
    if ia < ib then
      out := out.push (ia, ea); i := i + 1
    else if ib < ia then
      out := out.push (ib, eb); j := j + 1
    else
      out := out.push (ia, ea + eb); i := i + 1; j := j + 1
  while i < a.size do
    out := out.push a[i]!; i := i + 1
  while j < b.size do
    out := out.push b[j]!; j := j + 1
  return out

private def divMono? (num den : Mono) : Option Mono := Id.run do
  let mut out : Mono := #[]
  let mut i := 0
  let mut j := 0
  while i < num.size && j < den.size do
    let (inm, enm) := num[i]!
    let (idn, edn) := den[j]!
    if inm < idn then
      out := out.push (inm, enm); i := i + 1
    else if idn < inm then
      return none
    else
      if enm < edn then return none
      if enm > edn then out := out.push (inm, enm - edn)
      i := i + 1; j := j + 1
  if j < den.size then return none
  while i < num.size do
    out := out.push num[i]!; i := i + 1
  return some out

private def polyConst (c : Rat) : Poly :=
  if c == 0 then #[] else #[(#[], c)]

private def polyAtom (idx : Nat) : Poly :=
  #[(#[(idx, 1)], (1 : Rat))]

private def addPoly (p q : Poly) : Poly := Id.run do
  let mut out : Poly := #[]
  let mut i := 0
  let mut j := 0
  while i < p.size && j < q.size do
    let (ma, ca) := p[i]!
    let (mb, cb) := q[j]!
    match cmpMono ma mb with
    | .lt => out := out.push (ma, ca); i := i + 1
    | .gt => out := out.push (mb, cb); j := j + 1
    | .eq =>
      let s := ca + cb
      if s != 0 then out := out.push (ma, s)
      i := i + 1; j := j + 1
  while i < p.size do out := out.push p[i]!; i := i + 1
  while j < q.size do out := out.push q[j]!; j := j + 1
  return out

private def scalePoly (k : Rat) (p : Poly) : Poly :=
  if k == 0 then #[] else p.map (fun (m, c) => (m, k * c))

private def negPoly (p : Poly) : Poly := scalePoly (-1) p
private def subPoly (p q : Poly) : Poly := addPoly p (negPoly q)

private def mulPoly (p q : Poly) : Poly := Id.run do
  let mut acc : Poly := #[]
  for (ma, ca) in p do
    let scaled := q.map (fun (mb, cb) => (mulMono ma mb, ca * cb))
    -- Sort & merge scaled (since mulMono respects strictly sorted inputs if sorted, still sort safely)
    let sorted := scaled.qsort (fun x y => cmpMono x.1 y.1 == .lt)
    acc := addPoly acc sorted
  return acc

private def mulPolyCapped (maxTerms : Nat) (p q : Poly) : Option Poly := Id.run do
  if p.size * q.size > maxTerms * 4 then
    return none
  let mut acc : Poly := #[]
  for (ma, ca) in p do
    let scaled := q.map (fun (mb, cb) => (mulMono ma mb, ca * cb))
    let sorted := scaled.qsort (fun x y => cmpMono x.1 y.1 == .lt)
    acc := addPoly acc sorted
    if acc.size > maxTerms then
      return none
  return some acc

private structure AtomEntry where
  expr : Expr
  isZT : Bool
  isNonneg : Bool
  deriving Inhabited

private abbrev AtomM := StateT (Array AtomEntry) TacticM

private def internAtom (e : Expr) (isZT isNonneg : Bool) : AtomM Nat := do
  let atoms ← get
  for i in [:atoms.size] do
    let ent := atoms[i]!
    if ent.isZT == isZT then
      if ← liftM (exprEqSafe ent.expr e) then
        return i
  let idx := atoms.size
  set (atoms.push { expr := e, isZT, isNonneg })
  return idx

private def isNonnegMono (atoms : Array AtomEntry) (m : Mono) : Bool :=
  m.all fun (idx, exp) => atoms[idx]!.isNonneg || exp % 2 == 0

private def isPolyNonneg (atoms : Array AtomEntry) (p : Poly) : Bool :=
  p.all fun (m, c) => c >= 0 && isNonnegMono atoms m

private def polySharesAtoms (p : Poly) (atomSet : Array Bool) : Bool :=
  p.any fun (m, _) =>
    m.isEmpty || m.any fun (idx, _) => idx < atomSet.size && atomSet[idx]!

private partial def parsePTmPoly (unfoldAbbrevs : Bool) (extraUnfold : NameSet) (t : Expr)
    (fuel : Nat := 32) (maxTerms : Nat := 128) : AtomM Poly := do
  let t ← instantiateMVars t
  if matchPTmZero? t then
    return #[]
  if matchPTmOne? t then
    return polyConst 1
  if matchPTmTwo? t then
    return polyConst 2
  if let some k := matchPTmNum? t then
    return polyConst (k : Rat)
  if let some a := matchPTmSucc? t then
    return addPoly (← parsePTmPoly unfoldAbbrevs extraUnfold a fuel maxTerms) (polyConst 1)
  if let some (a, b) := matchPTmAdd? t then
    return addPoly (← parsePTmPoly unfoldAbbrevs extraUnfold a fuel maxTerms)
      (← parsePTmPoly unfoldAbbrevs extraUnfold b fuel maxTerms)
  if let some (a, b) := matchPTmMul? t then
    let pa ← parsePTmPoly unfoldAbbrevs extraUnfold a fuel maxTerms
    let pb ← parsePTmPoly unfoldAbbrevs extraUnfold b fuel maxTerms
    let some prod := mulPolyCapped maxTerms pa pb
      | throwError "ipra_order: polynomial term limit exceeded"
    return prod
  if fuel > 0 && t.isFVar then
    let decl ← t.fvarId!.getDecl
    if let some v := decl.value? then
      return ← parsePTmPoly unfoldAbbrevs extraUnfold v (fuel - 1) maxTerms
  if fuel > 0 then
    if let some t' ← liftM (unfoldToArith? unfoldAbbrevs isPTmArithHead extraUnfold t (min fuel 16)) then
      return ← parsePTmPoly unfoldAbbrevs extraUnfold t' (fuel - 1) maxTerms
  let idx ← internAtom t false true
  return polyAtom idx

private partial def parseZTPoly (unfoldAbbrevs : Bool) (extraUnfold : NameSet) (n : Expr)
    (expandZT : Bool) (u : Expr) (fuel : Nat := 32) (maxTerms : Nat := 128) : AtomM Poly := do
  let u ← instantiateMVars u
  if u.isAppOfArity ``LeanProofs.IPRA.ZT.ofNat 2 then
    return ← parsePTmPoly unfoldAbbrevs extraUnfold u.getAppArgs[1]! fuel maxTerms
  if u.isAppOfArity ``LeanProofs.IPRA.ZT.natLit 2 then
    if let some k := natLitOf? u.getAppArgs[1]! then
      return polyConst (k : Rat)
  if u.isAppOfArity ``LeanProofs.IPRA.ZT.mk 3 then
    let a := u.getAppArgs
    return subPoly (← parsePTmPoly unfoldAbbrevs extraUnfold a[1]! fuel maxTerms)
      (← parsePTmPoly unfoldAbbrevs extraUnfold a[2]! fuel maxTerms)
  if u.isAppOfArity ``LeanProofs.IPRA.ZT.sq 2 then
    let p ← parseZTPoly unfoldAbbrevs extraUnfold n expandZT u.getAppArgs[1]! fuel maxTerms
    let some prod := mulPolyCapped maxTerms p p
      | throwError "ipra_order: polynomial term limit exceeded"
    return prod
  if let some (a, b) := matchPTmAdd? u then
    return addPoly (← parseZTPoly unfoldAbbrevs extraUnfold n expandZT a fuel maxTerms)
      (← parseZTPoly unfoldAbbrevs extraUnfold n expandZT b fuel maxTerms)
  if let some (a, b) := matchPTmMul? u then
    let pa ← parseZTPoly unfoldAbbrevs extraUnfold n expandZT a fuel maxTerms
    let pb ← parseZTPoly unfoldAbbrevs extraUnfold n expandZT b fuel maxTerms
    let some prod := mulPolyCapped maxTerms pa pb
      | throwError "ipra_order: polynomial term limit exceeded"
    return prod
  if let some (a, b) := matchPTmBin? ``HSub.hSub ``Sub.sub ``HSub.hSub u then
    return subPoly (← parseZTPoly unfoldAbbrevs extraUnfold n expandZT a fuel maxTerms)
      (← parseZTPoly unfoldAbbrevs extraUnfold n expandZT b fuel maxTerms)
  if u.isAppOfArity ``Neg.neg 3 then
    return negPoly (← parseZTPoly unfoldAbbrevs extraUnfold n expandZT u.getAppArgs[2]! fuel maxTerms)
  if fuel > 0 && u.isFVar then
    let decl ← u.fvarId!.getDecl
    if let some v := decl.value? then
      return ← parseZTPoly unfoldAbbrevs extraUnfold n expandZT v (fuel - 1) maxTerms
  if fuel > 0 then
    if let some u' ← liftM (unfoldToArith? unfoldAbbrevs isZTArithHead extraUnfold u (min fuel 16)) then
      return ← parseZTPoly unfoldAbbrevs extraUnfold n expandZT u' (fuel - 1) maxTerms
  if expandZT then
    let uPos ← liftM (mkAppOptM ``LeanProofs.IPRA.ZT.pos #[some n, some u])
    let uNeg ← liftM (mkAppOptM ``LeanProofs.IPRA.ZT.neg #[some n, some u])
    return subPoly (← parsePTmPoly unfoldAbbrevs extraUnfold uPos fuel maxTerms)
      (← parsePTmPoly unfoldAbbrevs extraUnfold uNeg fuel maxTerms)
  let idx ← internAtom u true false
  return polyAtom idx

private structure SlackInfo where
  poly : Poly
  baseExpr : Expr
  baseNN : Expr
  multMono? : Option Mono := none
  deriving Inhabited

private structure EqInfo where
  poly : Poly
  eqExpr : Expr
  multMono? : Option Mono := none
  deriving Inhabited

private def solveSimplexNonneg (cols : Array (Array Rat)) (bRaw : Array Rat) (maxPivots : Nat := 256) :
    Option (Array Rat) := Id.run do
  let m := bRaw.size
  let n := cols.size
  if m == 0 then
    return some (Array.replicate n 0)
  if n == 0 then
    if bRaw.all (· == 0) then return some #[] else return none
  -- Build tableau rows `0..m-1`, columns `0..n+m-1`, rhs `b[r]`
  let mut tab : Array (Array Rat) := Array.mkEmpty m
  let mut b : Array Rat := Array.mkEmpty m
  for r in [:m] do
    let sign : Rat := if bRaw[r]! < 0 then -1 else 1
    let rhs := sign * bRaw[r]!
    let mut row : Array Rat := Array.mkEmpty (n + m)
    for j in [:n] do
      row := row.push (sign * (cols[j]!)[r]!)
    for ar in [:m] do
      row := row.push (if ar == r then 1 else 0)
    -- If row is identically zero over non-art columns and rhs > 0, infeasible
    let mut anyNz := false
    for j in [:n] do
      if row[j]! != 0 then anyNz := true; break
    if !anyNz && rhs != 0 then
      return none
    tab := tab.push row
    b := b.push rhs
  let totalCols := n + m
  let mut basis : Array Nat := Array.mkEmpty m
  for r in [:m] do
    basis := basis.push (n + r)
  let mut obj : Array Rat := Array.replicate totalCols 0
  let mut objRhs : Rat := 0
  for r in [:m] do
    objRhs := objRhs + b[r]!
    for j in [:n] do
      obj := obj.modify j (· - (tab[r]!)[j]!)
  -- Bland's rule pivot loop
  for _ in [:maxPivots] do
    let mut enter? : Option Nat := none
    for j in [:totalCols] do
      if obj[j]! < 0 then
        enter? := some j
        break
    let some enterCol := enter? | break
    let mut leave? : Option (Nat × Rat) := none
    for r in [:m] do
      let a := (tab[r]!)[enterCol]!
      if a > 0 then
        let ratio := b[r]! / a
        let take := match leave? with
          | none => true
          | some (bestR, bestRatio) =>
            ratio < bestRatio || (ratio == bestRatio && basis[r]! < basis[bestR]!)
        if take then
          leave? := some (r, ratio)
    let some (leaveRow, _) := leave? | return none
    let piv := (tab[leaveRow]!)[enterCol]!
    let pivRow := (tab[leaveRow]!).map (· / piv)
    let pivRhs := b[leaveRow]! / piv
    tab := tab.set! leaveRow pivRow
    b := b.set! leaveRow pivRhs
    for r in [:m] do
      if r != leaveRow then
        let f := (tab[r]!)[enterCol]!
        if f != 0 then
          let curRow := tab[r]!
          let nextRow := Array.ofFn fun (j : Fin totalCols) =>
            if j.1 == enterCol then 0 else curRow[j.1]! - f * pivRow[j.1]!
          tab := tab.set! r nextRow
          b := b.set! r (b[r]! - f * pivRhs)
    let fObj := obj[enterCol]!
    if fObj != 0 then
      obj := Array.ofFn fun (j : Fin totalCols) =>
        if j.1 == enterCol then 0 else obj[j.1]! - fObj * pivRow[j.1]!
      objRhs := objRhs - fObj * pivRhs
    basis := basis.set! leaveRow enterCol
  -- Verify feasibility (all artificial vars equal zero)
  for r in [:m] do
    if basis[r]! >= n && b[r]! != 0 then
      return none
  let mut sol : Array Rat := Array.replicate n 0
  for r in [:m] do
    let bv := basis[r]!
    if bv < n then
      if b[r]! < 0 then return none
      sol := sol.set! bv b[r]!
  -- Exact verification
  for r in [:m] do
    let mut sum : Rat := 0
    for j in [:n] do
      if sol[j]! != 0 then
        sum := sum + sol[j]! * (cols[j]!)[r]!
    if sum != bRaw[r]! then
      return none
  return some sol

private def mkGrothTy (n Γ : Expr) : MetaM Expr := do
  let qTy ← mkAppOptM ``LeanProofs.IPRA.Q #[some n, some Γ]
  mkAppOptM ``LeanProofs.IPRA.Groth #[some qTy, none, none]

private def mkGrothNatCast (grothTy : Expr) (k : Nat) : MetaM Expr :=
  mkAppOptM ``Nat.cast #[some grothTy, none, some (mkNatLit k)]

private def mkGrothAdd (grothTy a b : Expr) : MetaM Expr :=
  mkAppOptM ``HAdd.hAdd #[some grothTy, some grothTy, some grothTy, none, some a, some b]

private def mkGrothMul (grothTy a b : Expr) : MetaM Expr :=
  mkAppOptM ``HMul.hMul #[some grothTy, some grothTy, some grothTy, none, some a, some b]

private def mkMonoExprAndNN (n Γ grothTy : Expr) (atoms : Array AtomEntry) (m : Mono) :
    MetaM (Expr × Expr) := do
  if m.isEmpty then
    let oneG ← mkGrothNatCast grothTy 1
    let nnOne ← mkAppOptM ``LeanProofs.IPRA.nn_natCast #[some n, some Γ, some (mkNatLit 1)]
    return (oneG, nnOne)
  let mut accE? : Option Expr := none
  let mut accNN? : Option Expr := none
  for (idx, exp) in m do
    let ent := atoms[idx]!
    let (baseE, baseNN, effExp) ←
      if !ent.isZT then
        let qMk ← mkAppOptM ``LeanProofs.IPRA.Q.mk #[some n, some Γ, some ent.expr]
        let qTy ← mkAppOptM ``LeanProofs.IPRA.Q #[some n, some Γ]
        let iotaHom ← mkAppOptM ``LeanProofs.IPRA.Groth.ι #[some qTy, none, none]
        let gAtom ← mkAppM ``DFunLike.coe #[iotaHom, qMk]
        let nn ← mkAppOptM ``LeanProofs.IPRA.nn_term #[some n, some Γ, some ent.expr]
        pure (gAtom, nn, exp)
      else
        let zE ← mkAppOptM ``LeanProofs.IPRA.ZT.toZ #[some n, some Γ, some ent.expr]
        let sqE ← mkAppOptM ``HPow.hPow #[some grothTy, some (mkConst ``Nat), some grothTy, none, some zE, some (mkNatLit 2)]
        let nnSq ← mkAppOptM ``LeanProofs.IPRA.nn_zsq #[some n, some Γ, some ent.expr]
        pure (sqE, nnSq, exp / 2)
    let (facE, facNN) ←
      if effExp == 1 then
        pure (baseE, baseNN)
      else
        let pE ← mkAppOptM ``HPow.hPow #[some grothTy, some (mkConst ``Nat), some grothTy, none, some baseE, some (mkNatLit effExp)]
        let nnP ← mkAppM ``LeanProofs.IPRA.nn_pow #[baseNN, mkNatLit effExp]
        pure (pE, nnP)
    match accE?, accNN? with
    | none, _ => accE? := some facE; accNN? := some facNN
    | some eAcc, some nnAcc =>
      accE? := some (← mkGrothMul grothTy eAcc facE)
      accNN? := some (← mkAppM ``LeanProofs.IPRA.nn_mul #[nnAcc, facNN])
    | _, _ => unreachable!
  return (accE?.get!, accNN?.get!)

private def addNonnegTerm (_ _ grothTy : Expr) (acc : Option (Expr × Expr)) (termE termNN : Expr) :
    MetaM (Option (Expr × Expr)) := do
  match acc with
  | none => return some (termE, termNN)
  | some (eAcc, nnAcc) =>
    let e' ← mkGrothAdd grothTy eAcc termE
    let nn' ← mkAppM ``LeanProofs.IPRA.nn_add #[nnAcc, termNN]
    return some (e', nn')

private def applyCombAndAssignNN (isZle : Bool) (denom : Nat) (n Γ lhsE rhsE zE nnE : Expr) :
    TacticM Unit := do
  let goal ← getMainGoal
  let subGoals ← goal.withContext do
    let comb ←
      if denom == 1 then
        let thmName := if isZle then ``LeanProofs.IPRA.zle_of_comb else ``LeanProofs.IPRA.le_of_comb
        mkAppOptM thmName #[some n, some Γ, some lhsE, some rhsE, some zE]
      else if isZle && denom == 2 then
        mkAppOptM ``LeanProofs.IPRA.zle_of_comb_two #[some n, some Γ, some lhsE, some rhsE, some zE]
      else
        let thmName :=
          if isZle then ``LeanProofs.IPRA.OrderTactics.zle_of_comb_mul
          else ``LeanProofs.IPRA.OrderTactics.le_of_comb_mul
        let hk ← mkNatLe1 denom
        mkAppOptM thmName #[some n, some Γ, some (mkNatLit denom), some hk, some lhsE, some rhsE, some zE]
    goal.apply comb
  match subGoals with
  | [gHz, gHnn] =>
    gHnn.withContext do
      unless ← isDefEq (← inferType nnE) (← gHnn.getType) do
        throwError "order certificate nonnegativity proof type mismatch"
      gHnn.assign nnE
    setGoals [gHz]
  | _ =>
    throwError "unexpected subgoals when applying order certificate lemma"

private def closeRingSubgoal (useToZDef : Bool) (eqTerms : Array Expr) (grothTy : Expr)
    (simpLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) : TacticM Unit := do
  let allSimpLs ←
    if useToZDef then
      let tzStx ← `(Lean.Parser.Tactic.simpLemma| LeanProofs.IPRA.toZ_def)
      pure (#[tzStx] ++ simpLs)
    else
      pure simpLs
  if eqTerms.isEmpty then
    withOptions (fun o => o.setBool `linter.unusedSimpArgs false) do
      if allSimpLs.isEmpty then
        evalTactic (← `(tactic| ipra_close))
      else
        evalTactic (← `(tactic| ipra_close [$allSimpLs,*]))
  else
    let g0 ← getMainGoal
    let (sumEq, sumEqTy) ← g0.withContext do
      let addFn ← mkAppOptM ``HAdd.hAdd #[some grothTy, some grothTy, some grothTy, none]
      let mut sumEq := eqTerms[0]!
      for idx in [1:eqTerms.size] do
        let congLeft ← mkAppM ``congrArg #[addFn, sumEq]
        sumEq ← mkAppM ``congr #[congLeft, eqTerms[idx]!]
      pure (sumEq, ← inferType sumEq)
    let g1 ← g0.assert (Name.mkSimple "__ord_eq") sumEqTy sumEq
    let (fv, g2) ← g1.intro1P
    setGoals [g2]
    g2.withContext do
      let eqIdent := mkIdent (← fv.getDecl).userName
      withOptions (fun o => o.setBool `linter.unusedSimpArgs false) do
        if allSimpLs.isEmpty then
          evalTactic (← `(tactic| linear_combination (norm := ipra_close) $eqIdent:term))
        else
          evalTactic (← `(tactic| linear_combination (norm := ipra_close [$allSimpLs,*]) $eqIdent:term))

private def tryZeroSlackFastPath (isZle useToZDef : Bool) (n Γ lhsE rhsE : Expr)
    (atoms : Array AtomEntry) (target : Poly)
    (simpLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) : TacticM Bool := do
  if isPolyNonneg atoms target then
    let goal ← getMainGoal
    let fastRes? ← goal.withContext do
      let grothTy ← mkGrothTy n Γ
      let mut acc : Option (Expr × Expr) := none
      let mut ok := true
      for (m, c) in target do
        if c.den == 1 then
          let k := c.num.toNat
          if m.isEmpty then
            let e ← mkGrothNatCast grothTy k
            let nn ← mkAppOptM ``LeanProofs.IPRA.nn_natCast #[some n, some Γ, some (mkNatLit k)]
            acc ← addNonnegTerm n Γ grothTy acc e nn
          else
            let (mE, mNN) ← mkMonoExprAndNN n Γ grothTy atoms m
            if k == 1 then
              acc ← addNonnegTerm n Γ grothTy acc mE mNN
            else
              let cE ← mkGrothNatCast grothTy k
              let cNN ← mkAppOptM ``LeanProofs.IPRA.nn_natCast #[some n, some Γ, some (mkNatLit k)]
              acc ← addNonnegTerm n Γ grothTy acc (← mkGrothMul grothTy cE mE)
                (← mkAppM ``LeanProofs.IPRA.nn_mul #[cNN, mNN])
        else
          ok := false; break
      if ok then
        match acc with
        | some (zE, nnE) => pure (some (grothTy, zE, nnE))
        | none =>
          let zE ← mkGrothNatCast grothTy 0
          let nnE ← mkAppOptM ``LeanProofs.IPRA.nn_natCast #[some n, some Γ, some (mkNatLit 0)]
          pure (some (grothTy, zE, nnE))
      else
        pure none
    if let some (grothTy, zE, nnE) := fastRes? then
      applyCombAndAssignNN isZle 1 n Γ lhsE rhsE zE nnE
      closeRingSubgoal useToZDef #[] grothTy simpLs
      return true
  return false

private def buildCertAndClose (isZle useToZDef : Bool) (n Γ lhsE rhsE : Expr) (atoms : Array AtomEntry)
    (target : Poly) (baseSlacks : Array SlackInfo) (baseEqs : Array EqInfo)
    (simpLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) : TacticM Bool := do
  if ← tryZeroSlackFastPath isZle useToZDef n Γ lhsE rhsE atoms target simpLs then
    return true
  let targetMonos := target.map (·.1)
  let appendUniqueMonos (init : Array Mono) (polys : Array Poly) (cap : Nat) : Array Mono := Id.run do
    let mut out := init
    for p in polys do
      if out.size >= cap then break
      for (m, _) in p do
        if out.size >= cap then break
        if !m.isEmpty && !out.any (· == m) then
          out := out.push m
    return out
  let targetMonosUnique : Array Mono := Id.run do
    let mut out : Array Mono := #[]
    for m in targetMonos do
      if !m.isEmpty && !out.any (· == m) then
        out := out.push m
    return out
  -- Lift equalities first against target (priority 1), baseSlacks (up to 48), and baseEqs (up to 64)
  let eqSeed1 := appendUniqueMonos targetMonosUnique (baseSlacks.map (·.poly)) 48
  let eqSeedMonos := appendUniqueMonos eqSeed1 (baseEqs.map (·.poly)) 64
  let mut eqs : Array EqInfo := baseEqs
  let mut eqLiftCount := 0
  for tm in eqSeedMonos do
    if eqLiftCount >= 48 then break
    for e in baseEqs do
      if eqLiftCount >= 48 then break
      for (me, _) in e.poly do
        if eqLiftCount >= 48 then break
        if let some quot := divMono? tm me then
          if !quot.isEmpty then
            let liftedPoly := mulPoly #[(quot, (1 : Rat))] e.poly
            let dup := eqs.any fun ex => ex.poly == liftedPoly
            if !dup then
              eqs := eqs.push { e with poly := liftedPoly, multMono? := some quot }
              eqLiftCount := eqLiftCount + 1
  -- Lift slacks against target (priority 1), lifted eqs (up to 72), and baseSlacks (up to 84)
  let slackSeed1 := appendUniqueMonos targetMonosUnique (eqs.map (·.poly)) 72
  let slackSeedMonos := appendUniqueMonos slackSeed1 (baseSlacks.map (·.poly)) 84
  let mut slacks : Array SlackInfo := baseSlacks
  let mut liftCount := 0
  for tm in slackSeedMonos do
    if liftCount >= 96 then break
    for s in baseSlacks do
      if liftCount >= 96 then break
      for (ms, _) in s.poly do
        if liftCount >= 96 then break
        if let some quot := divMono? tm ms then
          if !quot.isEmpty && isNonnegMono atoms quot then
            let liftedPoly := mulPoly #[(quot, (1 : Rat))] s.poly
            let dup := slacks.any fun ex => ex.poly == liftedPoly
            if !dup then
              slacks := slacks.push { s with poly := liftedPoly, multMono? := some quot }
              liftCount := liftCount + 1
  -- Build full monomial universe
  let mut allMonos : Array Mono := #[]
  let addMonoList (arr : Array Mono) (p : Poly) : Array Mono := Id.run do
    let mut out := arr
    for (m, _) in p do
      if !out.any (· == m) then out := out.push m
    return out
  allMonos := addMonoList allMonos target
  for s in slacks do allMonos := addMonoList allMonos s.poly
  for e in eqs do allMonos := addMonoList allMonos e.poly
  let rowCount := allMonos.size
  let findRow (m : Mono) : Option Nat :=
    (List.range allMonos.size).find? fun r => allMonos[r]! == m
  let polyToVec (p : Poly) : Array Rat := Id.run do
    let mut v := Array.replicate rowCount (0 : Rat)
    for (m, c) in p do
      if let some r := findRow m then
        v := v.set! r c
    return v
  -- Nonneg monomial remainder columns
  let nonnegMonos : Array Mono := allMonos.filter (isNonnegMono atoms ·)
  let bVec := polyToVec target
  let mut cols : Array (Array Rat) := #[]
  for s in slacks do
    cols := cols.push (polyToVec s.poly)
  let eqPosStart := cols.size
  for e in eqs do
    cols := cols.push (polyToVec e.poly)
    cols := cols.push (polyToVec (negPoly e.poly))
  let remStart := cols.size
  for m in nonnegMonos do
    let mut v := Array.replicate rowCount (0 : Rat)
    if let some r := findRow m then v := v.set! r 1
    cols := cols.push v
  let some sol := solveSimplexNonneg cols bVec | return false
  -- Clear denominators
  let mut denom : Nat := 1
  for x in sol do
    if x != 0 then
      denom := Nat.lcm denom x.den
  if denom == 0 then return false
  let scaleRatToNat (x : Rat) : Nat := (x * (denom : Rat)).num.toNat
  -- Construct `zExpr`, `nnProof`, and collected scaled equations in goal context
  let goal ← getMainGoal
  let (grothTy, zE, nnE, eqTerms) ← goal.withContext do
    let grothTy ← mkGrothTy n Γ
    let mut acc : Option (Expr × Expr) := none
    for i in [:slacks.size] do
      let cNat := scaleRatToNat sol[i]!
      if cNat > 0 then
        let s := slacks[i]!
        let (baseE, baseNN) ← match s.multMono? with
          | none => pure (s.baseExpr, s.baseNN)
          | some m =>
            let (mE, mNN) ← mkMonoExprAndNN n Γ grothTy atoms m
            pure (← mkGrothMul grothTy mE s.baseExpr, ← mkAppM ``LeanProofs.IPRA.nn_mul #[mNN, s.baseNN])
        if cNat == 1 then
          acc ← addNonnegTerm n Γ grothTy acc baseE baseNN
        else
          let cE ← mkGrothNatCast grothTy cNat
          let cNN ← mkAppOptM ``LeanProofs.IPRA.nn_natCast #[some n, some Γ, some (mkNatLit cNat)]
          acc ← addNonnegTerm n Γ grothTy acc (← mkGrothMul grothTy cE baseE)
            (← mkAppM ``LeanProofs.IPRA.nn_mul #[cNN, baseNN])
    for k in [:nonnegMonos.size] do
      let rNat := scaleRatToNat sol[remStart + k]!
      if rNat > 0 then
        let m := nonnegMonos[k]!
        if m.isEmpty then
          let cE ← mkGrothNatCast grothTy rNat
          let cNN ← mkAppOptM ``LeanProofs.IPRA.nn_natCast #[some n, some Γ, some (mkNatLit rNat)]
          acc ← addNonnegTerm n Γ grothTy acc cE cNN
        else
          let (mE, mNN) ← mkMonoExprAndNN n Γ grothTy atoms m
          if rNat == 1 then
            acc ← addNonnegTerm n Γ grothTy acc mE mNN
          else
            let cE ← mkGrothNatCast grothTy rNat
            let cNN ← mkAppOptM ``LeanProofs.IPRA.nn_natCast #[some n, some Γ, some (mkNatLit rNat)]
            acc ← addNonnegTerm n Γ grothTy acc (← mkGrothMul grothTy cE mE)
              (← mkAppM ``LeanProofs.IPRA.nn_mul #[cNN, mNN])
    let (zE, nnE) ← match acc with
      | some p => pure p
      | none =>
        pure (← mkGrothNatCast grothTy 0,
          ← mkAppOptM ``LeanProofs.IPRA.nn_natCast #[some n, some Γ, some (mkNatLit 0)])
    -- Collect used equalities
    let mut eqTerms : Array Expr := #[]
    for j in [:eqs.size] do
      let dPos := scaleRatToNat sol[eqPosStart + 2 * j]!
      let dNeg := scaleRatToNat sol[eqPosStart + 2 * j + 1]!
      if dPos != dNeg then
        let e := eqs[j]!
        let (posDir, coeffNat) := if dPos > dNeg then (true, dPos - dNeg) else (false, dNeg - dPos)
        let pf0 ← if posDir then pure e.eqExpr else mkAppM ``Eq.symm #[e.eqExpr]
        let scaleExpr? : Option Expr ← match e.multMono?, coeffNat with
          | none, 1 => pure none
          | none, k => pure (some (← mkGrothNatCast grothTy k))
          | some m, 1 =>
            let (mE, _) ← mkMonoExprAndNN n Γ grothTy atoms m
            pure (some mE)
          | some m, k =>
            let (mE, _) ← mkMonoExprAndNN n Γ grothTy atoms m
            let cE ← mkGrothNatCast grothTy k
            pure (some (← mkGrothMul grothTy cE mE))
        let scaledPf ← match scaleExpr? with
          | none => pure pf0
          | some sc =>
            let mulFn ← mkAppOptM ``HMul.hMul #[some grothTy, some grothTy, some grothTy, none, some sc]
            mkAppM ``congrArg #[mulFn, pf0]
        eqTerms := eqTerms.push scaledPf
    pure (grothTy, zE, nnE, eqTerms)
  applyCombAndAssignNN isZle denom n Γ lhsE rhsE zE nnE
  closeRingSubgoal useToZDef eqTerms grothTy simpLs
  return true

private def parseHypEntry (unfoldAbbrevs : Bool) (extraUnfold : NameSet) (isZle : Bool)
    (n : Expr) (maxTerms : Nat) (h hφ : Expr) :
    AtomM (Option SlackInfo × Option EqInfo × Bool) := do
  let expandZT := !isZle
  if let some (a, b) := matchLe? hφ then
    let p := subPoly (← parsePTmPoly unfoldAbbrevs extraUnfold b (maxTerms := maxTerms))
      (← parsePTmPoly unfoldAbbrevs extraUnfold a (maxTerms := maxTerms))
    let slE ← liftM (mkAppM ``LeanProofs.IPRA.sl #[h])
    let nnSl ← liftM (mkAppM ``LeanProofs.IPRA.nn_sl #[h])
    return (some { poly := p, baseExpr := slE, baseNN := nnSl }, none, false)
  else if let some (a, b) := matchLt? hφ then
    let p := subPoly (← parsePTmPoly unfoldAbbrevs extraUnfold b (maxTerms := maxTerms))
      (addPoly (← parsePTmPoly unfoldAbbrevs extraUnfold a (maxTerms := maxTerms)) (polyConst 1))
    let slE ← liftM (mkAppM ``LeanProofs.IPRA.sl #[h])
    let nnSl ← liftM (mkAppM ``LeanProofs.IPRA.nn_sl #[h])
    return (some { poly := p, baseExpr := slE, baseNN := nnSl }, none, false)
  else if let some (u, v) := matchZle? hφ then
    let p := subPoly (← parseZTPoly unfoldAbbrevs extraUnfold n expandZT v (maxTerms := maxTerms))
      (← parseZTPoly unfoldAbbrevs extraUnfold n expandZT u (maxTerms := maxTerms))
    let zslE ← liftM (mkAppM ``LeanProofs.IPRA.zsl #[h])
    let nnZsl ← liftM (mkAppM ``LeanProofs.IPRA.nn_zsl #[h])
    return (some { poly := p, baseExpr := zslE, baseNN := nnZsl }, none, expandZT)
  else if let some (a, b) := matchFmEq? hφ then
    let p := subPoly (← parsePTmPoly unfoldAbbrevs extraUnfold a (maxTerms := maxTerms))
      (← parsePTmPoly unfoldAbbrevs extraUnfold b (maxTerms := maxTerms))
    let natEqE ← liftM (mkAppM ``LeanProofs.IPRA.natEq #[h])
    return (none, some { poly := p, eqExpr := natEqE }, false)
  else if let some (u, v) := matchZtEq? hφ then
    let p := subPoly (← parseZTPoly unfoldAbbrevs extraUnfold n expandZT u (maxTerms := maxTerms))
      (← parseZTPoly unfoldAbbrevs extraUnfold n expandZT v (maxTerms := maxTerms))
    let zEqE ← liftM (mkAppM ``LeanProofs.IPRA.ZT.toZ_eq #[h])
    return (none, some { poly := p, eqExpr := zEqE }, expandZT)
  return (none, none, false)

private def harvestCerts (unfoldAbbrevs : Bool) (extraUnfold : NameSet) (isZle : Bool) (n Γ : Expr)
    (withTerms? : Option (Array Term)) : AtomM (Array SlackInfo × Array EqInfo × Bool) := do
  let mut rawHyps : Array (Expr × Expr) := #[]
  match withTerms? with
  | some terms =>
    for tStx in terms do
      let h ← elabTerm tStx none
      let hφ ← liftM (checkPrfExprStrict m!"hypothesis `{tStx}`" h n Γ)
      rawHyps := rawHyps.push (h, hφ)
  | none =>
    let lctx ← getLCtx
    for ldecl in lctx do
      if !ldecl.isImplementationDetail then
        if let some hφ ← liftM (checkPrfExpr? ldecl.toExpr n Γ) then
          rawHyps := rawHyps.push (ldecl.toExpr, hφ)
  let mut slacks : Array SlackInfo := #[]
  let mut eqs : Array EqInfo := #[]
  let mut usedZTBridge : Bool := false
  let maxTerms := if withTerms?.isSome then 256 else 64
  for (h, hφ) in rawHyps do
    let res? ←
      if withTerms?.isSome then
        some <$> parseHypEntry unfoldAbbrevs extraUnfold isZle n maxTerms h hφ
      else
        let savedAtoms ← get
        try
          some <$> parseHypEntry unfoldAbbrevs extraUnfold isZle n maxTerms h hφ
        catch _ =>
          set savedAtoms
          pure none
    if let some (s?, e?, ztB) := res? then
      if let some s := s? then slacks := slacks.push s
      if let some e := e? then eqs := eqs.push e
      if ztB then usedZTBridge := true
  return (slacks, eqs, usedZTBridge)

private def filterByConnectedAtoms (target : Poly) (numAtoms : Nat)
    (slacks : Array SlackInfo) (eqs : Array EqInfo) : Array SlackInfo × Array EqInfo := Id.run do
  let mut active := Array.replicate numAtoms false
  for (m, _) in target do
    for (idx, _) in m do
      active := active.set! idx true
  for _ in [:3] do
    for s in slacks do
      if polySharesAtoms s.poly active then
        for (m, _) in s.poly do
          for (idx, _) in m do active := active.set! idx true
    for e in eqs do
      if polySharesAtoms e.poly active then
        for (m, _) in e.poly do
          for (idx, _) in m do active := active.set! idx true
  let sFilt := slacks.filter (polySharesAtoms ·.poly active)
  let eFilt := eqs.filter (polySharesAtoms ·.poly active)
  return (sFilt, eFilt)

private def parseGoalOnly (unfoldAbbrevs : Bool) (extraUnfold : NameSet) (isZle : Bool)
    (n φ : Expr) : AtomM (Expr × Expr × Poly) := do
  if isZle then
    let some (u, v) := matchZle? φ | throwError "ipra_zle!: expected `zle u v` goal, got `{φ}`"
    return (u, v, subPoly (← parseZTPoly unfoldAbbrevs extraUnfold n false v (maxTerms := 256))
      (← parseZTPoly unfoldAbbrevs extraUnfold n false u (maxTerms := 256)))
  else
    if let some (a, b) := matchLe? φ then
      return (a, b, subPoly (← parsePTmPoly unfoldAbbrevs extraUnfold b (maxTerms := 256))
        (← parsePTmPoly unfoldAbbrevs extraUnfold a (maxTerms := 256)))
    else if let some (a, b) := matchLt? φ then
      let succA ← liftM (mkAppOptM ``LeanProofs.ConciseIPRA.PTm.succ #[some n, some a])
      return (succA, b, subPoly (← parsePTmPoly unfoldAbbrevs extraUnfold b (maxTerms := 256))
        (addPoly (← parsePTmPoly unfoldAbbrevs extraUnfold a (maxTerms := 256)) (polyConst 1)))
    else
      throwError "ipra_le!: expected `le a b` or `lt a b` goal, got `{φ}`"

private def tryCertSolve (isZle : Bool) (withTerms? : Option (Array Term))
    (simpLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) : TacticM Bool := do
  let goals ← getGoals
  let g0 :: rest := goals | return false
  let st ← saveState
  setGoals [g0]
  let runFastStage (unfoldAbbrevs : Bool) : TacticM Bool := do
    try
      let (n, Γ, φ) ← parsePrfGoal g0
      let ((lhsE, rhsE, target), atoms) ← g0.withContext do
        let extraUnfold ← extractUnfoldNames simpLs
        (parseGoalOnly unfoldAbbrevs extraUnfold isZle n φ).run #[]
      let ok ← tryZeroSlackFastPath isZle false n Γ lhsE rhsE atoms target simpLs
      if ok && (← getGoals).isEmpty then
        setGoals rest
        return true
    catch _ => pure ()
    restoreState st
    setGoals [g0]
    return false
  let runFullStage (unfoldAbbrevs : Bool) : TacticM Bool := do
    try
      let (n, Γ, φ) ← parsePrfGoal g0
      let ((lhsE, rhsE, target, slacks, eqs, usedZTBridge), atoms) ← g0.withContext do
        let extraUnfold ← extractUnfoldNames simpLs
        let action : AtomM (Expr × Expr × Poly × Array SlackInfo × Array EqInfo × Bool) := do
          let (lhsE, rhsE, tgt) ← parseGoalOnly unfoldAbbrevs extraUnfold isZle n φ
          let (slacks, eqs, usedZTBridge) ← harvestCerts unfoldAbbrevs extraUnfold isZle n Γ withTerms?
          return (lhsE, rhsE, tgt, slacks, eqs, usedZTBridge)
        action.run #[]
      let (slacksF, eqsF) :=
        if withTerms?.isSome then (slacks, eqs)
        else filterByConnectedAtoms target atoms.size slacks eqs
      let ok ← buildCertAndClose isZle (!isZle && usedZTBridge) n Γ lhsE rhsE atoms target slacksF eqsF simpLs
      if ok && (← getGoals).isEmpty then
        setGoals rest
        return true
    catch _ => pure ()
    restoreState st
    setGoals [g0]
    return false
  if ← runFastStage false then return true
  if ← runFastStage true then return true
  if ← runFullStage false then return true
  if ← runFullStage true then return true
  restoreState st
  return false

private partial def runLeStructuralFallback (withTerms? : Option (Array Term))
    (simpLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) (tryCertFirst : Bool)
    (fuel : Nat := 4) : TacticM Bool := do
  if tryCertFirst then
    let stCert ← saveState
    if ← tryCertSolve false withTerms? simpLs then
      if (← getGoals).isEmpty then
        return true
    restoreState stCert
  if fuel == 0 then return false
  let goal ← getMainGoal
  let (_, _, φ) ← parsePrfGoal goal
  let some (lhs, rhs) := matchLe? φ | return false
  if let some (a, m) := matchPw? lhs then
    if let some (b, m') := matchPw? rhs then
      if ← exprEqSafe m m' then
        let st ← saveState
        try
          evalTactic (← `(tactic| refine LeanProofs.IPRA.pw_le_pw _ ?_))
          let gSub :: rest ← getGoals | restoreState st; return false
          setGoals [gSub]
          let ok ← runLeStructuralFallback withTerms? simpLs true (fuel - 1)
          if ok && (← getGoals).isEmpty then
            setGoals rest
            return true
        catch _ => pure ()
        restoreState st
      if ← exprEqSafe a b then
        let st ← saveState
        try
          evalTactic (← `(tactic| refine LeanProofs.IPRA.pw_le_pw_exp ?_ ?_))
          let gPos :: gExp :: rest ← getGoals | restoreState st; return false
          setGoals [gPos]
          runPosTactic (withTerms?.getD #[]) #[]
          if (← getGoals).isEmpty then
            setGoals [gExp]
            let ok ← runLeStructuralFallback withTerms? simpLs true (fuel - 1)
            if ok && (← getGoals).isEmpty then
              setGoals rest
              return true
        catch _ => pure ()
        restoreState st
  if let some _ := matchPTmMul? lhs then
    if let some _ := matchPTmMul? rhs then
      let st ← saveState
      try
        evalTactic (← `(tactic| refine LeanProofs.IPRA.Common.mul_le_mul ?_ ?_))
        let g1 :: g2 :: rest ← getGoals | restoreState st; return false
        setGoals [g1]
        let ok1 ← runLeStructuralFallback withTerms? simpLs true (fuel - 1)
        if ok1 && (← getGoals).isEmpty then
          setGoals [g2]
          let ok2 ← runLeStructuralFallback withTerms? simpLs true (fuel - 1)
          if ok2 && (← getGoals).isEmpty then
            setGoals rest
            return true
      catch _ => pure ()
      restoreState st
  if let some _ := matchPTmAdd? lhs then
    if let some _ := matchPTmAdd? rhs then
      let st ← saveState
      try
        evalTactic (← `(tactic| refine LeanProofs.IPRA.Common.add_le_add ?_ ?_))
        let g1 :: g2 :: rest ← getGoals | restoreState st; return false
        setGoals [g1]
        let ok1 ← runLeStructuralFallback withTerms? simpLs true (fuel - 1)
        if ok1 && (← getGoals).isEmpty then
          setGoals [g2]
          let ok2 ← runLeStructuralFallback withTerms? simpLs true (fuel - 1)
          if ok2 && (← getGoals).isEmpty then
            setGoals rest
            return true
      catch _ => pure ()
      restoreState st
  if let some _ := matchPTmSucc? lhs then
    if let some _ := matchPTmSucc? rhs then
      let st ← saveState
      try
        evalTactic (← `(tactic| refine LeanProofs.IPRA.Order.succ_le_succ ?_))
        let gSub :: rest ← getGoals | restoreState st; return false
        setGoals [gSub]
        let ok ← runLeStructuralFallback withTerms? simpLs true (fuel - 1)
        if ok && (← getGoals).isEmpty then
          setGoals rest
          return true
      catch _ => pure ()
      restoreState st
  return false

private def runOrderCertTactic (isZle : Bool) (withTerms? : Option (Array Term))
    (simpLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) : TacticM Unit := do
  if !simpLs.isEmpty then
    withOptions (fun o => o.setBool `linter.unusedSimpArgs false) do
      try
        evalTactic (← `(tactic| dsimp only [$simpLs,*] at *))
      catch _ =>
        try evalTactic (← `(tactic| dsimp only [$simpLs,*])) catch _ => pure ()
  let goal ← getMainGoal
  let (_, _, φ) ← parsePrfGoal goal
  if isZle then
    unless (matchZle? φ).isSome do
      throwError "ipra_zle!: expected `zle u v` goal, got `{φ}`"
  else
    unless (matchLe? φ).isSome || (matchLt? φ).isSome do
      throwError "ipra_le!: expected `le a b` or `lt a b` goal, got `{φ}`"
  if ← tryCertSolve isZle withTerms? simpLs then
    return
  if !isZle then
    let okFallback ← runLeStructuralFallback withTerms? simpLs false 4
    if okFallback && (← getGoals).isEmpty then
      return
  throwError (if isZle then "ipra_zle!: could not find a nonnegative integer certificate for `{φ}`"
              else "ipra_le!: could not find a nonnegative certificate or structural proof for `{φ}`")

/-- `ipra_le! (with [h₁, …])? (using [d₁, …])?`: automatically derive `Γ ⊢[PRAAx] le a b` or `lt a b`
using an exact-`Rat` Phase-1 simplex polynomial certificate solver plus structural monotonicity fallback. -/
syntax "ipra_le!" (" with " "[" term,* "]")? (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

/-- `ipra_zle! (with [h₁, …])? (using [d₁, …])?`: automatically derive `Γ ⊢[PRAAx] zle u v` using
the exact-`Rat` polynomial certificate solver over `ZT.toZ`, `zsl`, `sl`, `nn_zsq`, `ZT.toZ_eq`, and `natEq`. -/
syntax "ipra_zle!" (" with " "[" term,* "]")? (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

elab_rules : tactic
  | `(tactic| ipra_le! $[with [$hs,*]]? $[using [$ls,*]]?) => do
    let w := hs.map (·.getElems)
    let simpLs := match ls with | some ls => ls.getElems | none => #[]
    runOrderCertTactic false w simpLs
  | `(tactic| ipra_zle! $[with [$hs,*]]? $[using [$ls,*]]?) => do
    let w := hs.map (·.getElems)
    let simpLs := match ls with | some ls => ls.getElems | none => #[]
    runOrderCertTactic true w simpLs

end LeanProofs.IPRA.OrderTactics
