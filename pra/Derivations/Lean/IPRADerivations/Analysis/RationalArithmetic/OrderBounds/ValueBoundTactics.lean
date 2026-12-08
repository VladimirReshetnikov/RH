import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalValueBounds
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalUpperAddition
import IPRADerivations.Analysis.RationalArithmetic.RationalAlgebra
import IPRADerivations.Core.AlgebraTactics
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Core.RewriteTactics

/-!
# Scalar Rational Order-Bound Automation (`Analysis/` & `GRH/`)

Zero-fan-out leaf tactic module anchored at `RationalValueBounds` and
`RationalUpperAddition`. All tactics treat `upper`, `radius`, `crossLeft`,
`negate`, `RationalArithmetic.add`/`multiply`/`negative` as opaque constructors —
never expanding them with full default `whnf`.

Provides five user-facing tactics:
* `ipra_val_pos (with [h₁, …])? (using [d₁, …])?` — prove `le one t` or `lt zero t`.
* `ipra_val_congr term (with [e₁, …])? (using [d₁, …])?` — transport `upper`/`radius`
  across endpoint/budget equalities, symmetry, `negate`, `radius → upper`, and exact factor cancellation.
* `ipra_val_mono term (with [p₁, …])? (using [d₁, …])?` — relax `upper`/`radius` via
  `upper_mono`/`radius_mono` (or convert between `le (crossLeft a b) (crossLeft b a)` and `upper`).
* `ipra_val_chain [h₁, …, hₖ] (with [p₁, …])? (using [d₁, …])?` — assemble triangle,
  exact-order (`upper_order_left`/`right`), congruence, and monotonicity chains into `upper`/`radius`.
* `ipra_val_bound (with [p₁, …])? (using [d₁, …])?` — synthesize `radius` from opposing
  `upper`s, `upper (add _ _) (add _ _)`, `negate` bounds, or single-hypothesis relaxation.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs true
set_option linter.unusedVariables true

namespace LeanProofs.IPRA.Analysis.ValueBoundTactics

open_ipra
open LeanProofs.IPRA.Analysis.RationalSupMetric (denominatorOf)
open LeanProofs.IPRA.Analysis.RationalArithmetic (add productDenominator)
open LeanProofs.IPRA.Analysis.RationalValueBounds
  (denominator_positive crossLeft upper radius upper_of_radius radius_symmetric radius_of_upper
   upper_congr radius_congr upper_triangle upper_of_order order_of_upper_zero
   upper_mono upper_mono_den radius_mono radius_triangle
   upper_order_left upper_order_right radius_diagonal upper_triangle_same radius_triangle_same
   negate negate_congr upper_negate radius_negate upper_unnegate_left upper_unnegate_right upper_negate_elim)
open LeanProofs.IPRA.Analysis.RationalUpperAddition (add_upper add_upper_same add_upper_order_right)
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (le_mul_mono)

/-! ## Section 1: Kernel Helper Lemmas -/

section KernelHelpers

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem vb_le_refl_one : Γ ⊢[PRAAx] le one (one : PTm n) := le_refl one
private theorem vb_one_le_two : Γ ⊢[PRAAx] le one (two : PTm n) := Common.one_le_two
private theorem vb_one_le_succ (a : PTm n) : Γ ⊢[PRAAx] le one (succ a) := Common.one_le_succ a
private theorem vb_one_le_num {k : ℕ} (hk : 1 ≤ k) : Γ ⊢[PRAAx] le one (num k : PTm n) :=
  OrderTactics.one_le_num hk
private theorem vb_den_pos (a : PTm n) : Γ ⊢[PRAAx] le one (denominatorOf a) := denominator_positive a
private theorem vb_prod_den_pos (a b : PTm n) : Γ ⊢[PRAAx] le one (productDenominator a b) :=
  RationalArithmetic.product_denominator_positive a b
private theorem vb_pos_prod {a b : PTm n} (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] le one (a * b) := RationalAlgebra.positive_product ha hb
private theorem vb_pos_add_l {a b : PTm n} (ha : Γ ⊢[PRAAx] le one a) :
    Γ ⊢[PRAAx] le one (a + b) := OrderTactics.one_le_add_right ha
private theorem vb_pos_add_r {a b : PTm n} (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] le one (a + b) := OrderTactics.one_le_add_left hb
private theorem vb_pw_pos {a k : PTm n} (ha : Γ ⊢[PRAAx] le one a) :
    Γ ⊢[PRAAx] le one (pw a k) := pw_one_le ha k
private theorem vb_pos_trans {a b : PTm n} (ha : Γ ⊢[PRAAx] le one a) (hab : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] le one b := le_trans ha hab
private theorem vb_pos_of_lt {a x : PTm n} (h : Γ ⊢[PRAAx] lt a x) : Γ ⊢[PRAAx] le one x :=
  le_trans (Common.one_le_succ a) h
private theorem vb_pos_of_eq_succ {x y : PTm n} (h : Γ ⊢[PRAAx] x ≐ succ y) : Γ ⊢[PRAAx] le one x :=
  Order.zero_lt_of_eq_succ h
private theorem vb_pos_of_eq {x y : PTm n} (he : Γ ⊢[PRAAx] x ≐ y) (hy : Γ ⊢[PRAAx] le one y) :
    Γ ⊢[PRAAx] le one x := le_congr (.eqRefl _) he.eqSymm hy
private theorem vb_lt_zero_of_le_one {x : PTm n} (h : Γ ⊢[PRAAx] le one x) : Γ ⊢[PRAAx] lt zero x := by
  ipra_le! with [h]

private theorem vb_eq_refl {a : PTm n} : Γ ⊢[PRAAx] a ≐ a := .eqRefl a
private theorem vb_eq_symm {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) : Γ ⊢[PRAAx] b ≐ a := h.eqSymm
private theorem vb_eq_trans {a b c : PTm n} (h1 : Γ ⊢[PRAAx] a ≐ b) (h2 : Γ ⊢[PRAAx] b ≐ c) :
    Γ ⊢[PRAAx] a ≐ c := h1.eqTrans h2
private theorem vb_congr_add {a a' b b' : PTm n} (h1 : Γ ⊢[PRAAx] a ≐ a') (h2 : Γ ⊢[PRAAx] b ≐ b') :
    Γ ⊢[PRAAx] a + b ≐ a' + b' := congrAdd h1 h2
private theorem vb_congr_mul {a a' b b' : PTm n} (h1 : Γ ⊢[PRAAx] a ≐ a') (h2 : Γ ⊢[PRAAx] b ≐ b') :
    Γ ⊢[PRAAx] a * b ≐ a' * b' := congrMul h1 h2
private theorem vb_congr_succ {a a' : PTm n} (h : Γ ⊢[PRAAx] a ≐ a') :
    Γ ⊢[PRAAx] succ a ≐ succ a' := congrSucc h
private theorem vb_congr_pred {a a' : PTm n} (h : Γ ⊢[PRAAx] a ≐ a') :
    Γ ⊢[PRAAx] PTm.pred a ≐ PTm.pred a' := congrPred h
private theorem vb_congr_monus {a a' b b' : PTm n} (h1 : Γ ⊢[PRAAx] a ≐ a') (h2 : Γ ⊢[PRAAx] b ≐ b') :
    Γ ⊢[PRAAx] PTm.monus a b ≐ PTm.monus a' b' := congrMonus h1 h2
private theorem vb_congr_pair {a a' b b' : PTm n} (h1 : Γ ⊢[PRAAx] a ≐ a') (h2 : Γ ⊢[PRAAx] b ≐ b') :
    Γ ⊢[PRAAx] pairT a b ≐ pairT a' b' := Common.congrPairT h1 h2
private theorem vb_congr_fst {a a' : PTm n} (h : Γ ⊢[PRAAx] a ≐ a') :
    Γ ⊢[PRAAx] fstT a ≐ fstT a' := congrFst h
private theorem vb_congr_snd {a a' : PTm n} (h : Γ ⊢[PRAAx] a ≐ a') :
    Γ ⊢[PRAAx] sndT a ≐ sndT a' := congrSnd h
private theorem vb_congr_ap1 (f : PR 1) {a a' : PTm n} (h : Γ ⊢[PRAAx] a ≐ a') :
    Γ ⊢[PRAAx] ap1 f a ≐ ap1 f a' := congrAp1 f h
private theorem vb_congr_ap2 (f : PR 2) {a a' b b' : PTm n} (h1 : Γ ⊢[PRAAx] a ≐ a')
    (h2 : Γ ⊢[PRAAx] b ≐ b') : Γ ⊢[PRAAx] ap2 f a b ≐ ap2 f a' b' := congrAp2 f h1 h2
private theorem vb_congr_ap3 (f : PR 3) {a a' b b' c c' : PTm n} (h1 : Γ ⊢[PRAAx] a ≐ a')
    (h2 : Γ ⊢[PRAAx] b ≐ b') (h3 : Γ ⊢[PRAAx] c ≐ c') : Γ ⊢[PRAAx] ap3 f a b c ≐ ap3 f a' b' c' :=
  congrAp3 f h1 h2 h3

private theorem vb_upper_diag (a A B : PTm n) : Γ ⊢[PRAAx] upper a a A B :=
  upper_of_radius a a A B (radius_diagonal a A B)

private theorem vb_upper_mono_same {a b A C B : PTm n} (hB : Γ ⊢[PRAAx] le one B)
    (hAC : Γ ⊢[PRAAx] le A C) (h : Γ ⊢[PRAAx] upper a b A B) : Γ ⊢[PRAAx] upper a b C B :=
  upper_mono a b A B C B hB h (le_mul_mono hAC (le_refl B))

private theorem vb_radius_mono_den {a b A B D : PTm n} (hB : Γ ⊢[PRAAx] le one B)
    (hDB : Γ ⊢[PRAAx] le D B) (h : Γ ⊢[PRAAx] radius a b A B) : Γ ⊢[PRAAx] radius a b A D :=
  radius_mono a b A B A D hB h (le_mul_mono (le_refl A) hDB)

private theorem vb_radius_mono_same {a b A C B : PTm n} (hB : Γ ⊢[PRAAx] le one B)
    (hAC : Γ ⊢[PRAAx] le A C) (h : Γ ⊢[PRAAx] radius a b A B) : Γ ⊢[PRAAx] radius a b C B :=
  radius_mono a b A B C B hB h (le_mul_mono hAC (le_refl B))

private theorem vb_upper_equiv {a b A B C D : PTm n} (hB : Γ ⊢[PRAAx] le one B)
    (heq : Γ ⊢[PRAAx] A * D ≐ C * B) (h : Γ ⊢[PRAAx] upper a b A B) : Γ ⊢[PRAAx] upper a b C D :=
  upper_mono a b A B C D hB h (le_congr heq.eqSymm (.eqRefl _) (le_refl _))

private theorem vb_radius_equiv {a b A B C D : PTm n} (hB : Γ ⊢[PRAAx] le one B)
    (heq : Γ ⊢[PRAAx] A * D ≐ C * B) (h : Γ ⊢[PRAAx] radius a b A B) : Γ ⊢[PRAAx] radius a b C D :=
  radius_mono a b A B C D hB h (le_congr heq.eqSymm (.eqRefl _) (le_refl _))

private theorem vb_order_congr {a a' b b' : PTm n} (ha : Γ ⊢[PRAAx] a ≐ a') (hb : Γ ⊢[PRAAx] b ≐ b')
    (h : Γ ⊢[PRAAx] le (crossLeft a b) (crossLeft b a)) :
    Γ ⊢[PRAAx] le (crossLeft a' b') (crossLeft b' a') :=
  order_of_upper_zero vb_le_refl_one
    (upper_congr ha hb (.eqRefl zero) (.eqRefl one) (upper_of_order a b zero one h))

private theorem vb_add_upper_order_left {a b c d C D : PTm n}
    (hab : Γ ⊢[PRAAx] le (crossLeft a b) (crossLeft b a)) (hcd : Γ ⊢[PRAAx] upper c d C D) :
    Γ ⊢[PRAAx] upper (add a c) (add b d) C D :=
  upper_congr vb_eq_refl vb_eq_refl (by ipra_ring) (by ipra_ring)
    (add_upper a b c d zero one C D (upper_of_order a b zero one hab) hcd)

private theorem vb_upper_unnegate_both {a b A B : PTm n}
    (h : Γ ⊢[PRAAx] upper (negate a) (negate b) A B) : Γ ⊢[PRAAx] upper b a A B :=
  upper_unnegate_left b a A B (upper_unnegate_right (negate (negate b)) a A B (upper_negate (negate a) (negate b) A B h))

private theorem vb_upper_negate_elim_right (a b A B : PTm n)
    (h : Γ ⊢[PRAAx] upper a (negate b) A B) : Γ ⊢[PRAAx] upper b (negate a) A B :=
  upper_unnegate_left b (negate a) A B (upper_negate a (negate b) A B h)

private theorem vb_radius_unnegate {a b A B : PTm n}
    (h : Γ ⊢[PRAAx] radius (negate a) (negate b) A B) : Γ ⊢[PRAAx] radius a b A B :=
  radius_of_upper a b A B
    (vb_upper_unnegate_both (upper_of_radius (negate b) (negate a) A B (radius_symmetric (negate a) (negate b) A B h)))
    (vb_upper_unnegate_both (upper_of_radius (negate a) (negate b) A B h))

end KernelHelpers

/-! ## Section 2: MetaM Infrastructure (Opaque-Safe) -/

open Lean Elab Tactic Meta

private def isDefEqFast (a b : Expr) : MetaM Bool := do
  let a ← instantiateMVars a
  let b ← instantiateMVars b
  if a == b then return true
  withTransparency .reducible (withNewMCtxDepth (isDefEq a b))

private partial def zetaReduceFast (e : Expr) : MetaM Expr := do
  let e ← instantiateMVars e
  match e with
  | .fvar fv =>
    if let some val ← fv.getValue? then zetaReduceFast val else return e
  | .app f a => return mkApp (← zetaReduceFast f) (← zetaReduceFast a)
  | .proj nm idx s => return .proj nm idx (← zetaReduceFast s)
  | .letE _ _ val body _ => zetaReduceFast (body.instantiate1 val)
  | _ => return e

private def matchTermFast (a b : Expr) : MetaM Bool := do
  if ← isDefEqFast a b then return true
  let a' ← zetaReduceFast a
  let b' ← zetaReduceFast b
  if a' == b' then return true
  withTransparency .reducible (withNewMCtxDepth (isDefEq a' b'))

private def parsePrfExpr? (ty : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  let tyW ← instantiateMVars (← withTransparency .reducible (whnf ty))
  match tyW.getAppFn.constName?, tyW.getAppArgs with
  | some ``LeanProofs.ConciseIPRA.Prf, #[_, _, ax, n, Γ, φ] =>
    if ← withNewMCtxDepth (isDefEq ax (mkConst ``LeanProofs.ConciseIPRA.PRAAx)) then
      return some (n, Γ, ← instantiateMVars φ)
    return none
  | _, _ => return none

private def parsePrfGoal (goal : MVarId) : MetaM (Expr × Expr × Expr) :=
  goal.withContext do
    let ty ← instantiateMVars (← withTransparency .reducible (whnf (← goal.getType)))
    match ty.getAppFn.constName?, ty.getAppArgs with
    | some ``LeanProofs.ConciseIPRA.Prf, #[_, _, ax, n, Γ, φ] =>
      unless ← withNewMCtxDepth (isDefEq ax (mkConst ``LeanProofs.ConciseIPRA.PRAAx)) do
        throwError "expected a `PRAAx` derivation goal, got theory `{ax}`"
      return (n, Γ, ← instantiateMVars φ)
    | _, _ => throwError "expected a `Prf` goal, got `{ty}`"

private def mkPrfTy (n Γ φ : Expr) : MetaM Expr :=
  mkAppOptM ``LeanProofs.ConciseIPRA.Prf
    #[some (mkConst ``LeanProofs.ConciseIPRA.PTm), none, some (mkConst ``LeanProofs.ConciseIPRA.PRAAx),
      some n, some Γ, some φ]

private def checkPrfExpr? (e n Γ : Expr) : MetaM (Option Expr) := do
  let ty ← inferType e
  let some (n', Γ', φ) ← parsePrfExpr? ty | return none
  if !(← isDefEqFast n' n) then return none
  if !(← isDefEqFast Γ' Γ) then return none
  return some φ

private def checkPrfExprStrict (label : MessageData) (e n Γ : Expr) : MetaM Expr := do
  let ty ← inferType e
  let some (n', Γ', φ) ← parsePrfExpr? ty
    | throwError "{label} is not a `PRAAx` derivation (`Prf`), got `{ty}`"
  unless ← withTransparency .reducible (isDefEq n' n) do
    throwError "{label} has variable context `{n'}`, expected `{n}`"
  unless ← withTransparency .reducible (isDefEq Γ' Γ) do
    throwError "{label} has sequent context `{Γ'}`, expected `{Γ}`"
  instantiateMVars φ

private def elabPrfTerm (label : MessageData) (stx : Term) (n Γ : Expr) : TacticM (Expr × Expr) := do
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
  let h ← instantiateMVars h
  let hφ ← checkPrfExprStrict label h n Γ
  return (h, hφ)

private def matchFmEq? (φ : Expr) : Option (Expr × Expr) :=
  if φ.isAppOfArity ``LeanProofs.ConciseIPRA.Fm.eq 4 then
    let a := φ.getAppArgs; some (a[2]!, a[3]!)
  else none

private def matchLe? (φ : Expr) : Option (Expr × Expr) :=
  if φ.isAppOfArity ``LeanProofs.IPRA.le 3 then
    let a := φ.getAppArgs; some (a[1]!, a[2]!)
  else none

private def matchLt? (φ : Expr) : Option (Expr × Expr) :=
  if φ.isAppOfArity ``LeanProofs.IPRA.lt 3 then
    let a := φ.getAppArgs; some (a[1]!, a[2]!)
  else none

private def matchUpper? (φ : Expr) : Option (Expr × Expr × Expr × Expr) :=
  if φ.isAppOfArity ``LeanProofs.IPRA.Analysis.RationalValueBounds.upper 5 then
    let a := φ.getAppArgs; some (a[1]!, a[2]!, a[3]!, a[4]!)
  else none

private def matchRadius? (φ : Expr) : Option (Expr × Expr × Expr × Expr) :=
  if φ.isAppOfArity ``LeanProofs.IPRA.Analysis.RationalValueBounds.radius 5 then
    let a := φ.getAppArgs; some (a[1]!, a[2]!, a[3]!, a[4]!)
  else none

private def matchCrossLeftOrder? (φ : Expr) : Option (Expr × Expr) :=
  if let some (l, r) := matchLe? φ then
    if l.isAppOfArity ``LeanProofs.IPRA.Analysis.RationalValueBounds.crossLeft 3 &&
       r.isAppOfArity ``LeanProofs.IPRA.Analysis.RationalValueBounds.crossLeft 3 then
      let la := l.getAppArgs
      let ra := r.getAppArgs
      if la[1]! == ra[2]! && la[2]! == ra[1]! then some (la[1]!, la[2]!) else none
    else none
  else none

private def matchAdd? (e : Expr) : Option (Expr × Expr) :=
  if e.isAppOfArity ``LeanProofs.IPRA.Analysis.RationalArithmetic.add 3 then
    let a := e.getAppArgs; some (a[1]!, a[2]!)
  else none

private def matchNegate? (e : Expr) : Option Expr :=
  if e.isAppOfArity ``LeanProofs.IPRA.Analysis.RationalValueBounds.negate 2 then
    some e.getAppArgs[1]!
  else none

private partial def natLitVal? : Expr → Option Nat
  | .lit (.natVal k) => some k
  | .const ``Nat.zero _ => some 0
  | .app (.const ``Nat.succ _) k => (natLitVal? k).map (· + 1)
  | e =>
    if e.isAppOfArity ``OfNat.ofNat 3 then natLitVal? e.getAppArgs[1]! else none

private partial def ptmNumVal? (t : Expr) : Option Nat :=
  if t.isAppOfArity ``LeanProofs.IPRA.one 1 then some 1
  else if t.isAppOfArity ``LeanProofs.IPRA.two 1 then some 2
  else if t.isAppOfArity ``LeanProofs.ConciseIPRA.PTm.zero 1 then some 0
  else if t.isAppOfArity ``LeanProofs.ConciseIPRA.PTm.succ 2 then
    (ptmNumVal? t.getAppArgs[1]!).map (· + 1)
  else if t.isAppOfArity ``LeanProofs.IPRA.PTm.num 2 then
    natLitVal? t.getAppArgs[1]!
  else none

private def userLsToSet (ls : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) : MetaM NameSet := do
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

private partial def peelLetE : Expr → Expr
  | .letE _ _ val body _ => peelLetE (body.instantiate1 val)
  | e => e

private partial def unfoldStepUser? (e : Expr) (userSet : NameSet) : MetaM (Option Expr) := do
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
    if e.isAppOfArity ``Prod.fst 3 then
      let s := e.getAppArgs[2]!
      let rw1 ← Meta.whnfCore e
      if rw1 != e then return some rw1
      if let some s' ← Meta.unfoldDefinition? s then
        return some (← Meta.whnfCore (mkAppN e.getAppFn (e.getAppArgs.set! 2 s')))
    if e.isAppOfArity ``Prod.snd 3 then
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

private def isOpaqueValueDef (nm : Name) : Bool :=
  nm == ``LeanProofs.IPRA.Analysis.RationalValueBounds.upper ||
  nm == ``LeanProofs.IPRA.Analysis.RationalValueBounds.radius ||
  nm == ``LeanProofs.IPRA.Analysis.RationalValueBounds.crossLeft ||
  nm == ``LeanProofs.IPRA.Analysis.RationalValueBounds.cross ||
  nm == ``LeanProofs.IPRA.Analysis.RationalValueBounds.negate ||
  nm == ``LeanProofs.IPRA.Analysis.RationalArithmetic.add ||
  nm == ``LeanProofs.IPRA.Analysis.RationalArithmetic.multiply ||
  nm == ``LeanProofs.IPRA.Analysis.RationalArithmetic.negative ||
  nm == ``LeanProofs.IPRA.le ||
  nm == ``LeanProofs.IPRA.lt ||
  nm == ``LeanProofs.ConciseIPRA.Fm.eq ||
  nm == ``LeanProofs.ConciseIPRA.Fm.and

private partial def peelValueDef (φ : Expr) (userSet : NameSet) (fuel : Nat := 10) : MetaM Expr := do
  let cur ← instantiateMVars φ
  if (matchUpper? cur).isSome || (matchRadius? cur).isSome || (matchCrossLeftOrder? cur).isSome ||
     (matchFmEq? cur).isSome then
    return cur
  if fuel == 0 then return cur
  let curW ← withTransparency .reducible (whnfCore cur)
  if curW != cur then
    return ← peelValueDef curW userSet (fuel - 1)
  if cur.isApp then
    if let some c := cur.getAppFn.constName? then
      if !isOpaqueValueDef c && (userSet.contains c || cur.isApp) then
        if let some cur' ← Meta.unfoldDefinition? cur then
          return ← peelValueDef cur' userSet (fuel - 1)
  if let some cur' ← unfoldStepUser? cur userSet then
    return ← peelValueDef cur' userSet (fuel - 1)
  return cur

private inductive ValueForm where
  | upper (a b A B : Expr)
  | radius (a b A B : Expr)
  | order (a b : Expr)

private def asValueForm? (φ : Expr) (userSet : NameSet) : MetaM (Option ValueForm) := do
  let p ← peelValueDef φ userSet
  if let some (a, b, A, B) := matchUpper? p then
    return some (.upper a b A B)
  if let some (a, b, A, B) := matchRadius? p then
    return some (.radius a b A B)
  if let some (a, b) := matchCrossLeftOrder? p then
    return some (.order a b)
  return none

private def assertExtraHints (extraHints : Array Expr) (tac : TacticM Bool) : TacticM Bool := do
  if extraHints.isEmpty then return ← tac
  let goal ← getMainGoal
  let st ← saveState
  let mut curG := goal
  let mut added := false
  for h in extraHints do
    let ty ← curG.withContext (instantiateMVars (← inferType h))
    let nm ← mkFreshUserName `_vb_hint
    let g1 ← curG.assert nm ty h
    let (_, g2) ← g1.intro1P
    curG := g2
    added := true
  if added then setGoals [curG]
  let ok ← tac
  unless ok do restoreState st
  return ok

private def runSubgoalTactic (m : MVarId) (tac : TacticM Unit) : TacticM Bool := do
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

private partial def unpackAndHints (h hφ : Expr) (depth : Nat := 6) (budget : Nat := 24)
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

private def collectHints (n Γ : Expr) (withTerms? : Option (Array Term)) :
    TacticM (Array (Expr × Expr) × Array Expr) := do
  let goal ← getMainGoal
  goal.withContext do
    let mut allHints : Array (Expr × Expr) := #[]
    let mut extras : Array Expr := #[]
    if let some terms := withTerms? then
      for tStx in terms do
        let (h, hφ) ← elabPrfTerm m!"hypothesis `{tStx}`" tStx n Γ
        extras := extras.push h
        let unpacked ← unpackAndHints h hφ
        for (uh, uhφ) in unpacked do
          allHints := allHints.push (uh, uhφ)
          if uh != h then
            if (matchLe? uhφ).isSome || (matchLt? uhφ).isSome || (matchFmEq? uhφ).isSome then
              extras := extras.push uh
    let lctx ← getLCtx
    for ldecl in lctx do
      if !ldecl.isImplementationDetail then
        if let some hφ ← checkPrfExpr? ldecl.toExpr n Γ then
          let unpacked ← unpackAndHints ldecl.toExpr hφ
          for (uh, uhφ) in unpacked do
            allHints := allHints.push (uh, uhφ)
            if uh != ldecl.toExpr then
              if (matchLe? uhφ).isSome || (matchLt? uhφ).isSome || (matchFmEq? uhφ).isSome then
                if extras.size < 16 then
                  extras := extras.push uh
    return (allHints, extras)

/-! ## Section 3: Positivity (`ipra_val_pos`) -/

private structure PosHints where
  leOne : Array (Expr × Expr) := #[]
  leAny : Array (Expr × Expr × Expr) := #[]
  ltAny : Array (Expr × Expr × Expr) := #[]
  eqSucc : Array (Expr × Expr × Expr) := #[]
  eqAny : Array (Expr × Expr × Expr) := #[]

private def buildPosHints (n Γ : Expr) (allHints : Array (Expr × Expr)) : MetaM PosHints := do
  let mut res : PosHints := {}
  for (h, hφ) in allHints do
    if let some (a, b) := matchLe? hφ then
      if (ptmNumVal? a) == some 1 then
        res := { res with leOne := res.leOne.push (b, h) }
      else
        if let some k := ptmNumVal? a then
          if k ≥ 1 && a.isAppOfArity ``LeanProofs.IPRA.PTm.num 2 then
            let hk ← mkAppOptM ``Nat.le_of_ble_eq_true #[some (mkNatLit 1), some (mkNatLit k), some (← mkEqRefl (mkConst ``Bool.true))]
            let h1 ← mkAppOptM ``vb_one_le_num #[some n, some Γ, some (mkNatLit k), some hk]
            let hPos ← mkAppOptM ``vb_pos_trans #[some n, some Γ, some a, some b, some h1, some h]
            res := { res with leOne := res.leOne.push (b, hPos) }
          else
            res := { res with leAny := res.leAny.push (a, b, h) }
        else
          res := { res with leAny := res.leAny.push (a, b, h) }
    else if let some (a, b) := matchLt? hφ then
      res := { res with ltAny := res.ltAny.push (a, b, h) }
    else if let some (a, b) := matchFmEq? hφ then
      if b.isAppOfArity ``LeanProofs.ConciseIPRA.PTm.succ 2 then
        res := { res with eqSucc := res.eqSucc.push (a, b.getAppArgs[1]!, h) }
      else
        res := { res with eqAny := res.eqAny.push (a, b, h) }
  return res

private partial def proveValPos? (n Γ target : Expr) (hints : PosHints) (userSet : NameSet)
    (visited : Array Expr := #[]) (fuel : Nat := 16) : MetaM (Option Expr) := do
  let t ← instantiateMVars target
  if fuel == 0 then return none
  if visited.any (· == t) then return none
  let vis := visited.push t

  for (b, pf) in hints.leOne do
    if ← matchTermFast b t then return some pf

  if let some k := ptmNumVal? t then
    if k == 1 && t.isAppOfArity ``LeanProofs.IPRA.one 1 then
      return some (← mkAppOptM ``vb_le_refl_one #[some n, some Γ])
    if k == 2 && t.isAppOfArity ``LeanProofs.IPRA.two 1 then
      return some (← mkAppOptM ``vb_one_le_two #[some n, some Γ])
    if k ≥ 1 && t.isAppOfArity ``LeanProofs.IPRA.PTm.num 2 then
      let hk ← mkAppOptM ``Nat.le_of_ble_eq_true #[some (mkNatLit 1), some (mkNatLit k), some (← mkEqRefl (mkConst ``Bool.true))]
      return some (← mkAppOptM ``vb_one_le_num #[some n, some Γ, some (mkNatLit k), some hk])
  if t.isAppOfArity ``LeanProofs.ConciseIPRA.PTm.succ 2 then
    return some (← mkAppOptM ``vb_one_le_succ #[some n, some Γ, some t.getAppArgs[1]!])
  if t.isAppOfArity ``LeanProofs.IPRA.Analysis.RationalSupMetric.denominatorOf 2 then
    return some (← mkAppOptM ``vb_den_pos #[some n, some Γ, some t.getAppArgs[1]!])
  if t.isAppOfArity ``LeanProofs.IPRA.Analysis.RationalArithmetic.productDenominator 3 then
    let args := t.getAppArgs
    return some (← mkAppOptM ``vb_prod_den_pos #[some n, some Γ, some args[1]!, some args[2]!])

  if t.isApp && t.getAppNumArgs == 2 then
    if let some (.str _ nm) := t.getAppFn.constName? then
      if nm == "unit" || nm == "scale" then
        if let some t' ← Meta.unfoldDefinition? t then
          if let some pf ← proveValPos? n Γ t' hints userSet vis (fuel - 1) then
            return some pf

  for (a, b, pf) in hints.ltAny do
    if ← matchTermFast b t then
      return some (← mkAppOptM ``vb_pos_of_lt #[some n, some Γ, some a, some t, some pf])
  for (a, y, pf) in hints.eqSucc do
    if ← matchTermFast a t then
      return some (← mkAppOptM ``vb_pos_of_eq_succ #[some n, some Γ, some t, some y, some pf])

  if t.isAppOfArity ``HMul.hMul 6 then
    let (a, b) := (t.getAppArgs[4]!, t.getAppArgs[5]!)
    if let some pa ← proveValPos? n Γ a hints userSet vis (fuel - 1) then
      if let some pb ← proveValPos? n Γ b hints userSet vis (fuel - 1) then
        return some (← mkAppOptM ``vb_pos_prod #[some n, some Γ, some a, some b, some pa, some pb])
  if t.isAppOfArity ``HAdd.hAdd 6 then
    let (a, b) := (t.getAppArgs[4]!, t.getAppArgs[5]!)
    if let some pa ← proveValPos? n Γ a hints userSet vis (fuel - 1) then
      return some (← mkAppOptM ``vb_pos_add_l #[some n, some Γ, some a, some b, some pa])
    if let some pb ← proveValPos? n Γ b hints userSet vis (fuel - 1) then
      return some (← mkAppOptM ``vb_pos_add_r #[some n, some Γ, some a, some b, some pb])
  if t.isAppOfArity ``LeanProofs.IPRA.pw 3 then
    let (a, k) := (t.getAppArgs[1]!, t.getAppArgs[2]!)
    if let some pa ← proveValPos? n Γ a hints userSet vis (fuel - 1) then
      return some (← mkAppOptM ``vb_pw_pos #[some n, some Γ, some a, some k, some pa])
  if t.isAppOfArity ``LeanProofs.IPRA.ap2 4 then
    let args := t.getAppArgs
    if args[1]!.isAppOfArity ``LeanProofs.IPRA.powF 0 then
      if let some pa ← proveValPos? n Γ args[3]! hints userSet vis (fuel - 1) then
        return some (← mkAppOptM ``vb_pw_pos #[some n, some Γ, some args[3]!, some args[2]!, some pa])

  for (a, b, pf) in hints.leAny do
    if ← matchTermFast b t then
      if let some pa ← proveValPos? n Γ a hints userSet vis (fuel - 1) then
        return some (← mkAppOptM ``vb_pos_trans #[some n, some Γ, some a, some t, some pa, some pf])
  for (a, b, pf) in hints.eqAny do
    if ← matchTermFast a t then
      if let some pb ← proveValPos? n Γ b hints userSet vis (fuel - 1) then
        return some (← mkAppOptM ``vb_pos_of_eq #[some n, some Γ, some t, some b, some pf, some pb])
    else if ← matchTermFast b t then
      if let some pa ← proveValPos? n Γ a hints userSet vis (fuel - 1) then
        let sym ← mkAppOptM ``vb_eq_symm #[some n, some Γ, some a, some t, some pf]
        return some (← mkAppOptM ``vb_pos_of_eq #[some n, some Γ, some t, some a, some sym, some pa])

  if let some t' ← unfoldStepUser? t userSet then
    if let some pf ← proveValPos? n Γ t' hints userSet vis (fuel - 1) then
      return some pf
  return none

private def proveValPosWithFallback (goal : MVarId) (posHints : PosHints) (extras : Array Expr)
    (userLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) (userSet : NameSet) : TacticM Bool := do
  let (n, Γ, φ) ← parsePrfGoal goal
  let (target, isLt) ← do
    if let some (a, t) := matchLe? φ then
      unless (ptmNumVal? a) == some 1 do return false
      pure (t, false)
    else if let some (a, t) := matchLt? φ then
      unless (ptmNumVal? a) == some 0 do return false
      pure (t, true)
    else
      return false
  if let some pfLe ← goal.withContext (proveValPos? n Γ target posHints userSet) then
    let pf ← if isLt then mkAppOptM ``vb_lt_zero_of_le_one #[some n, some Γ, some target, some pfLe] else pure pfLe
    goal.assign pf
    return true
  runSubgoalTactic goal do
    let ok ← assertExtraHints extras do
      try
        if userLs.isEmpty then evalTactic (← `(tactic| ipra_pos))
        else evalTactic (← `(tactic| ipra_pos using [$userLs,*]))
        return (← getGoals).isEmpty
      catch _ => return false
    if ok then return
    let ok2 ← assertExtraHints extras do
      try
        if userLs.isEmpty then evalTactic (← `(tactic| ipra_le!))
        else evalTactic (← `(tactic| ipra_le! using [$userLs,*]))
        return (← getGoals).isEmpty
      catch _ => return false
    unless ok2 do throwError "value positivity fallback failed"

/-! ## Section 4: Congruence, Monotonicity, Chaining, and Composition -/

private structure ValCtx where
  n : Expr
  Γ : Expr
  allHints : Array (Expr × Expr)
  posHints : PosHints
  eqHints : Array (Expr × Expr × Expr)
  extras : Array Expr
  userLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)
  userSet : NameSet
  subgoals : IO.Ref (Array MVarId)

private def mkFmEq (n a b : Expr) : MetaM Expr :=
  mkAppOptM ``LeanProofs.ConciseIPRA.Fm.eq #[some (mkConst ``LeanProofs.ConciseIPRA.PTm), some n, some a, some b]

private def mkEqMVar (n Γ a b : Expr) : MetaM Expr := do
  mkFreshExprMVar (← mkPrfTy n Γ (← mkFmEq n a b))

private def mkLeMVar (n Γ L R : Expr) : MetaM Expr := do
  mkFreshExprMVar (← mkPrfTy n Γ (← mkAppOptM ``LeanProofs.IPRA.le #[some n, some L, some R]))

private def mkPAdd (a b : Expr) : MetaM Expr := mkAppM ``HAdd.hAdd #[a, b]
private def mkPMul (a b : Expr) : MetaM Expr := mkAppM ``HMul.hMul #[a, b]
private def mkEqRefl (n Γ a : Expr) : MetaM Expr := mkAppOptM ``vb_eq_refl #[some n, some Γ, some a]
private def mkEqSymm (n Γ a b pf : Expr) : MetaM Expr := mkAppOptM ``vb_eq_symm #[some n, some Γ, some a, some b, some pf]
private def mkEqTrans (n Γ a b c p1 p2 : Expr) : MetaM Expr :=
  mkAppOptM ``vb_eq_trans #[some n, some Γ, some a, some b, some c, some p1, some p2]

private def mkUpperCongr (n Γ a a' b b' A A' B B' ea eb eA eB pf : Expr) : MetaM Expr :=
  mkAppOptM ``upper_congr
    #[some n, some Γ, some a, some a', some b, some b', some A, some A', some B, some B',
      some ea, some eb, some eA, some eB, some pf]

private def mkRadiusCongr (n Γ a a' b b' A A' B B' ea eb eA eB pf : Expr) : MetaM Expr :=
  mkAppOptM ``radius_congr
    #[some n, some Γ, some a, some a', some b, some b', some A, some A', some B, some B',
      some ea, some eb, some eA, some eB, some pf]

private def mkRadiusSymm (n Γ a b A B pf : Expr) : MetaM Expr :=
  mkAppOptM ``radius_symmetric #[some n, some Γ, some a, some b, some A, some B, some pf]

private def mkUpperOfRadius (n Γ a b A B pf : Expr) : MetaM Expr :=
  mkAppOptM ``upper_of_radius #[some n, some Γ, some a, some b, some A, some B, some pf]

private def mkOrderCongr (n Γ a a' b b' ea eb pf : Expr) : MetaM Expr :=
  mkAppOptM ``vb_order_congr #[some n, some Γ, some a, some a', some b, some b', some ea, some eb, some pf]

private def extractEqHints (allHints : Array (Expr × Expr)) : MetaM (Array (Expr × Expr × Expr)) := do
  let mut eqs : Array (Expr × Expr × Expr) := #[]
  for (h, hφ) in allHints do
    if let some (u, v) := matchFmEq? hφ then
      eqs := eqs.push (u, v, h)
  return eqs

private def evalAlg (userLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) : TacticM Unit := do
  if userLs.isEmpty then evalTactic (← `(tactic| ipra_alg with [*]))
  else evalTactic (← `(tactic| ipra_alg with [*] using [$userLs,*]))

private def evalLeBang (userLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) : TacticM Unit := do
  if userLs.isEmpty then evalTactic (← `(tactic| ipra_le!))
  else evalTactic (← `(tactic| ipra_le! using [$userLs,*]))

private def tryCloseBranch (extras : Array Expr) (tac : TacticM Unit) : TacticM Bool :=
  assertExtraHints extras do
    try
      tac
      return (← getGoals).isEmpty
    catch _ => return false

private def matchAp1? (e : Expr) : Option (Expr × Expr) :=
  if e.isAppOfArity ``LeanProofs.IPRA.ap1 3 then
    let a := e.getAppArgs; some (a[1]!, a[2]!)
  else none

private def matchAp2? (e : Expr) : Option (Expr × Expr × Expr) :=
  if e.isAppOfArity ``LeanProofs.IPRA.ap2 4 then
    let a := e.getAppArgs; some (a[1]!, a[2]!, a[3]!)
  else none

private def matchAp3? (e : Expr) : Option (Expr × Expr × Expr × Expr) :=
  if e.isAppOfArity ``LeanProofs.IPRA.ap3 5 then
    let a := e.getAppArgs; some (a[1]!, a[2]!, a[3]!, a[4]!)
  else none

private partial def congrGo (eqHints : Array (Expr × Expr × Expr)) (extras : Array Expr)
    (userLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) (emitLeafSubgoal : Bool)
    (g : MVarId) (fuel : Nat := 12) (useAlgFallback : Bool := true) : TacticM (Array MVarId) := do
  let some (n, Γ, φ) ← parsePrfExpr? (← g.getType) | return #[g]
  let some (lhs, rhs) := matchFmEq? φ | return #[g]
  let lhs ← instantiateMVars lhs
  let rhs ← instantiateMVars rhs
  if ← isDefEqFast lhs rhs then
    g.assign (← mkEqRefl n Γ lhs)
    return #[]
  for (u, v, pf) in eqHints do
    if (← matchTermFast u lhs) && (← matchTermFast v rhs) then
      g.assign pf; return #[]
    if (← matchTermFast v lhs) && (← matchTermFast u rhs) then
      g.assign (← mkEqSymm n Γ u v pf); return #[]
  if fuel == 0 then return #[g]

  let split2 (thm : Name) (l1 l2 r1 r2 : Expr) : TacticM (Array MVarId) := do
    let g1 ← mkEqMVar n Γ l1 r1
    let g2 ← mkEqMVar n Γ l2 r2
    g.assign (← mkAppOptM thm #[some n, some Γ, some l1, some r1, some l2, some r2, some g1, some g2])
    return (← congrGo eqHints extras userLs emitLeafSubgoal g1.mvarId! (fuel - 1) useAlgFallback) ++
      (← congrGo eqHints extras userLs emitLeafSubgoal g2.mvarId! (fuel - 1) useAlgFallback)

  let split1 (thm : Name) (l1 r1 : Expr) : TacticM (Array MVarId) := do
    let g1 ← mkEqMVar n Γ l1 r1
    g.assign (← mkAppOptM thm #[some n, some Γ, some l1, some r1, some g1])
    congrGo eqHints extras userLs emitLeafSubgoal g1.mvarId! (fuel - 1) useAlgFallback

  if lhs.isAppOfArity ``LeanProofs.IPRA.Analysis.RationalArithmetic.add 3 &&
     rhs.isAppOfArity ``LeanProofs.IPRA.Analysis.RationalArithmetic.add 3 then
    return ← split2 ``RationalAlgebra.add_congr lhs.getAppArgs[1]! lhs.getAppArgs[2]! rhs.getAppArgs[1]! rhs.getAppArgs[2]!
  if lhs.isAppOfArity ``LeanProofs.IPRA.Analysis.RationalArithmetic.multiply 3 &&
     rhs.isAppOfArity ``LeanProofs.IPRA.Analysis.RationalArithmetic.multiply 3 then
    return ← split2 ``RationalAlgebra.multiply_congr lhs.getAppArgs[1]! lhs.getAppArgs[2]! rhs.getAppArgs[1]! rhs.getAppArgs[2]!
  if lhs.isAppOfArity ``LeanProofs.IPRA.Analysis.RationalArithmetic.negative 2 &&
     rhs.isAppOfArity ``LeanProofs.IPRA.Analysis.RationalArithmetic.negative 2 then
    return ← split1 ``RationalAlgebra.negative_congr lhs.getAppArgs[1]! rhs.getAppArgs[1]!
  if lhs.isAppOfArity ``LeanProofs.IPRA.Analysis.RationalValueBounds.negate 2 &&
     rhs.isAppOfArity ``LeanProofs.IPRA.Analysis.RationalValueBounds.negate 2 then
    return ← split1 ``negate_congr lhs.getAppArgs[1]! rhs.getAppArgs[1]!
  if lhs.isAppOfArity ``HAdd.hAdd 6 && rhs.isAppOfArity ``HAdd.hAdd 6 then
    return ← split2 ``vb_congr_add lhs.getAppArgs[4]! lhs.getAppArgs[5]! rhs.getAppArgs[4]! rhs.getAppArgs[5]!
  if lhs.isAppOfArity ``HMul.hMul 6 && rhs.isAppOfArity ``HMul.hMul 6 then
    return ← split2 ``vb_congr_mul lhs.getAppArgs[4]! lhs.getAppArgs[5]! rhs.getAppArgs[4]! rhs.getAppArgs[5]!
  if lhs.isAppOfArity ``LeanProofs.ConciseIPRA.PTm.succ 2 && rhs.isAppOfArity ``LeanProofs.ConciseIPRA.PTm.succ 2 then
    return ← split1 ``vb_congr_succ lhs.getAppArgs[1]! rhs.getAppArgs[1]!
  if lhs.isAppOfArity ``LeanProofs.IPRA.PTm.pred 2 && rhs.isAppOfArity ``LeanProofs.IPRA.PTm.pred 2 then
    return ← split1 ``vb_congr_pred lhs.getAppArgs[1]! rhs.getAppArgs[1]!
  if lhs.isAppOfArity ``LeanProofs.IPRA.PTm.monus 3 && rhs.isAppOfArity ``LeanProofs.IPRA.PTm.monus 3 then
    return ← split2 ``vb_congr_monus lhs.getAppArgs[1]! lhs.getAppArgs[2]! rhs.getAppArgs[1]! rhs.getAppArgs[2]!
  if lhs.isAppOfArity ``LeanProofs.IPRA.pairT 3 && rhs.isAppOfArity ``LeanProofs.IPRA.pairT 3 then
    return ← split2 ``vb_congr_pair lhs.getAppArgs[1]! lhs.getAppArgs[2]! rhs.getAppArgs[1]! rhs.getAppArgs[2]!
  if lhs.isAppOfArity ``LeanProofs.IPRA.fstT 2 && rhs.isAppOfArity ``LeanProofs.IPRA.fstT 2 then
    return ← split1 ``vb_congr_fst lhs.getAppArgs[1]! rhs.getAppArgs[1]!
  if lhs.isAppOfArity ``LeanProofs.IPRA.sndT 2 && rhs.isAppOfArity ``LeanProofs.IPRA.sndT 2 then
    return ← split1 ``vb_congr_snd lhs.getAppArgs[1]! rhs.getAppArgs[1]!
  if let some (f1, a1) := matchAp1? lhs then
    if let some (f2, a2) := matchAp1? rhs then
      if ← isDefEqFast f1 f2 then
        let g1 ← mkEqMVar n Γ a1 a2
        g.assign (← mkAppOptM ``vb_congr_ap1 #[some n, some Γ, some f1, some a1, some a2, some g1])
        return ← congrGo eqHints extras userLs emitLeafSubgoal g1.mvarId! (fuel - 1) useAlgFallback
  if let some (f1, a1, b1) := matchAp2? lhs then
    if let some (f2, a2, b2) := matchAp2? rhs then
      if ← isDefEqFast f1 f2 then
        let g1 ← mkEqMVar n Γ a1 a2
        let g2 ← mkEqMVar n Γ b1 b2
        g.assign (← mkAppOptM ``vb_congr_ap2 #[some n, some Γ, some f1, some a1, some a2, some b1, some b2, some g1, some g2])
        return (← congrGo eqHints extras userLs emitLeafSubgoal g1.mvarId! (fuel - 1) useAlgFallback) ++
          (← congrGo eqHints extras userLs emitLeafSubgoal g2.mvarId! (fuel - 1) useAlgFallback)
  if let some (f1, a1, b1, c1) := matchAp3? lhs then
    if let some (f2, a2, b2, c2) := matchAp3? rhs then
      if ← isDefEqFast f1 f2 then
        let g1 ← mkEqMVar n Γ a1 a2
        let g2 ← mkEqMVar n Γ b1 b2
        let g3 ← mkEqMVar n Γ c1 c2
        g.assign (← mkAppOptM ``vb_congr_ap3 #[some n, some Γ, some f1, some a1, some a2, some b1, some b2, some c1, some c2, some g1, some g2, some g3])
        return (← congrGo eqHints extras userLs emitLeafSubgoal g1.mvarId! (fuel - 1) useAlgFallback) ++
          (← congrGo eqHints extras userLs emitLeafSubgoal g2.mvarId! (fuel - 1) useAlgFallback) ++
          (← congrGo eqHints extras userLs emitLeafSubgoal g3.mvarId! (fuel - 1) useAlgFallback)

  if useAlgFallback then
    let closed ← runSubgoalTactic g do
      if ← tryCloseBranch extras (evalTactic (← `(tactic| ipra_ring))) then return
      if ← tryCloseBranch extras (evalAlg userLs) then return
      throwError "alg fallback failed"
    if closed then return #[]
  if emitLeafSubgoal then return #[g]
  throwError "ipra_val_congr: could not prove `{lhs} ≐ {rhs}`"

private def proveEqPure? (ctx : ValCtx) (a b : Expr) (useAlgFallback : Bool := true) : TacticM (Option Expr) := do
  if ← isDefEqFast a b then return some (← mkEqRefl ctx.n ctx.Γ a)
  let m ← mkEqMVar ctx.n ctx.Γ a b
  let st ← saveState
  try
    let rem ← congrGo ctx.eqHints ctx.extras ctx.userLs false m.mvarId! 12 useAlgFallback
    if rem.isEmpty then return some (← instantiateMVars m)
    restoreState st; return none
  catch _ => restoreState st; return none

private def solveSideEqGoal (ctx : ValCtx) (a b : Expr) : TacticM Expr := do
  let m ← mkEqMVar ctx.n ctx.Γ a b
  let rem ← congrGo ctx.eqHints ctx.extras ctx.userLs true m.mvarId! 12
  for r in rem do ctx.subgoals.modify (·.push r)
  return m

private def solveBudgetEqGoal (ctx : ValCtx) (a b : Expr) : TacticM Expr := do
  if ← isDefEqFast a b then return ← mkEqRefl ctx.n ctx.Γ a
  let m ← mkEqMVar ctx.n ctx.Γ a b
  let st ← saveState
  let ok ← runSubgoalTactic m.mvarId! do
    if ← tryCloseBranch ctx.extras (evalTactic (← `(tactic| ipra_ring))) then return
    if ← tryCloseBranch ctx.extras (evalAlg ctx.userLs) then return
    throwError "budget eq fast failed"
  if ok then return ← instantiateMVars m
  restoreState st
  solveSideEqGoal ctx a b

private def solvePosGoal (ctx : ValCtx) (target : Expr) : TacticM Expr := do
  if let some pf ← proveValPos? ctx.n ctx.Γ target ctx.posHints ctx.userSet then
    return pf
  let m ← mkLeMVar ctx.n ctx.Γ (mkApp (mkConst ``LeanProofs.IPRA.one) ctx.n) target
  let ok ← proveValPosWithFallback m.mvarId! ctx.posHints ctx.extras ctx.userLs ctx.userSet
  unless ok do ctx.subgoals.modify (·.push m.mvarId!)
  return m

private def tryEqPure? (ctx : ValCtx) (L R : Expr) : TacticM (Option Expr) := do
  let m ← mkEqMVar ctx.n ctx.Γ L R
  let st ← saveState
  let ok ← runSubgoalTactic m.mvarId! do
    if ← tryCloseBranch ctx.extras (evalTactic (← `(tactic| ipra_ring))) then return
    if ← tryCloseBranch ctx.extras (evalAlg ctx.userLs) then return
    throwError "eq failed"
  if ok then return some (← instantiateMVars m)
  restoreState st
  return none

private def solveLeGoal (ctx : ValCtx) (L R : Expr) : TacticM Expr := do
  for (h, hφ) in ctx.allHints do
    if let some (a, b) := matchLe? hφ then
      if (← matchTermFast a L) && (← matchTermFast b R) then
        return h
  let Lz ← zetaReduceFast L
  let Rz ← zetaReduceFast R
  let hasLet := (Lz != L) || (Rz != R)
  let zetaMain : TacticM Unit := do
    try
      let gCur ← getMainGoal
      let tyZ ← gCur.withContext (zetaReduceFast (← gCur.getType))
      replaceMainGoal [← gCur.change tyZ]
    catch _ => pure ()
  let mEq ← mkLeMVar ctx.n ctx.Γ L R
  let st ← saveState
  let okEq ← runSubgoalTactic mEq.mvarId! do
    evalTactic (← `(tactic| refine LeanProofs.IPRA.le_congr ?_ (.eqRefl _) (LeanProofs.IPRA.Order.le_refl _)))
    if ← tryCloseBranch ctx.extras (evalTactic (← `(tactic| ipra_ring))) then return
    if hasLet then
      if ← tryCloseBranch ctx.extras (do zetaMain; evalTactic (← `(tactic| ipra_ring))) then return
    if ← tryCloseBranch ctx.extras (evalAlg ctx.userLs) then return
    if hasLet then
      if ← tryCloseBranch ctx.extras (do zetaMain; evalAlg ctx.userLs) then return
    throwError "eq le failed"
  if okEq then return ← instantiateMVars mEq
  restoreState st
  let mLe ← mkLeMVar ctx.n ctx.Γ L R
  let okLe ← runSubgoalTactic mLe.mvarId! do
    if ← tryCloseBranch ctx.extras (evalLeBang ctx.userLs) then return
    if hasLet then
      if ← tryCloseBranch ctx.extras (do zetaMain; evalLeBang ctx.userLs) then return
    throwError "le! failed"
  if okLe then return ← instantiateMVars mLe
  restoreState st
  let mFail ← mkLeMVar ctx.n ctx.Γ L R
  ctx.subgoals.modify (·.push mFail.mvarId!)
  return mFail

private def mkValCtx (goal : MVarId) (n Γ : Expr) (withTerms? : Option (Array Term))
    (userLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) : TacticM ValCtx := do
  let userSet ← userLsToSet userLs
  let (allHints, extras) ← collectHints n Γ withTerms?
  let (posHints, eqHints) ← goal.withContext do
    pure (← buildPosHints n Γ allHints, ← extractEqHints allHints)
  let subgoals ← IO.mkRef (#[] : Array MVarId)
  return { n, Γ, allHints, posHints, eqHints, extras, userLs, userSet, subgoals }

private def sameTermOrEq? (ctx : ValCtx) (a b : Expr) : TacticM Bool := do
  if ← matchTermFast a b then return true
  return (← proveEqPure? ctx a b false).isSome

private def alignNegateUpper (ctx : ValCtx) (curPf a1 b1 A B a2 b2 : Expr) :
    TacticM (Option (Expr × Expr × Expr)) := do
  let (n, Γ) := (ctx.n, ctx.Γ)
  if let (some na1, some nb1) := (matchNegate? a1, matchNegate? b1) then
    if (← sameTermOrEq? ctx nb1 a2) && (← sameTermOrEq? ctx na1 b2) then
      return some (nb1, na1, ← mkAppOptM ``vb_upper_unnegate_both #[some n, some Γ, some na1, some nb1, some A, some B, some curPf])
  if let (some na2, some nb2) := (matchNegate? a2, matchNegate? b2) then
    if (← sameTermOrEq? ctx a1 nb2) && (← sameTermOrEq? ctx b1 na2) then
      let na' := mkApp (mkApp (mkConst ``LeanProofs.IPRA.Analysis.RationalValueBounds.negate) n) b1
      let nb' := mkApp (mkApp (mkConst ``LeanProofs.IPRA.Analysis.RationalValueBounds.negate) n) a1
      return some (na', nb', ← mkAppOptM ``upper_negate #[some n, some Γ, some a1, some b1, some A, some B, some curPf])
  if let (some na1, some na2) := (matchNegate? a1, matchNegate? a2) then
    if (← sameTermOrEq? ctx b1 na2) && (← sameTermOrEq? ctx na1 b2) then
      let na' := mkApp (mkApp (mkConst ``LeanProofs.IPRA.Analysis.RationalValueBounds.negate) n) b1
      return some (na', na1, ← mkAppOptM ``upper_negate_elim #[some n, some Γ, some na1, some b1, some A, some B, some curPf])
  if let (some nb1, some nb2) := (matchNegate? b1, matchNegate? b2) then
    if (← sameTermOrEq? ctx nb1 a2) && (← sameTermOrEq? ctx a1 nb2) then
      let nb' := mkApp (mkApp (mkConst ``LeanProofs.IPRA.Analysis.RationalValueBounds.negate) n) a1
      return some (nb1, nb', ← mkAppOptM ``vb_upper_negate_elim_right #[some n, some Γ, some a1, some nb1, some A, some B, some curPf])
  if let (some nna1, some nnb1) := (matchNegate? a1 >>= matchNegate?, matchNegate? b1 >>= matchNegate?) then
    if (← sameTermOrEq? ctx nna1 a2) && (← sameTermOrEq? ctx nnb1 b2) then
      let p1 ← mkAppOptM ``upper_unnegate_left #[some n, some Γ, some nna1, some b1, some A, some B, some curPf]
      let p2 ← mkAppOptM ``upper_unnegate_right #[some n, some Γ, some nna1, some nnb1, some A, some B, some p1]
      return some (nna1, nnb1, p2)
  if let some nna1 := matchNegate? a1 >>= matchNegate? then
    if (← sameTermOrEq? ctx nna1 a2) && (← sameTermOrEq? ctx b1 b2) then
      return some (nna1, b1, ← mkAppOptM ``upper_unnegate_left #[some n, some Γ, some nna1, some b1, some A, some B, some curPf])
  if let some nnb1 := matchNegate? b1 >>= matchNegate? then
    if (← sameTermOrEq? ctx a1 a2) && (← sameTermOrEq? ctx nnb1 b2) then
      return some (a1, nnb1, ← mkAppOptM ``upper_unnegate_right #[some n, some Γ, some a1, some nnb1, some A, some B, some curPf])
  return none

private partial def coerceFinish (ctx : ValCtx) (gForm : ValueForm) (allowMono : Bool)
    (curPf : Expr) (curForm : ValueForm) (fuel : Nat := 4) : TacticM Expr := do
  if fuel == 0 then throwError "unexpected recursion limit aligning scalar value bounds"
  let (n, Γ) := (ctx.n, ctx.Γ)
  match curForm, gForm with
  | .radius a1 b1 A B, .upper a2 b2 _ _ =>
    let direct ← (sameTermOrEq? ctx a1 a2) <&&> (sameTermOrEq? ctx b1 b2)
    let swapped ← (sameTermOrEq? ctx b1 a2) <&&> (sameTermOrEq? ctx a1 b2)
    let negSame ← match matchNegate? a2, matchNegate? b2 with
      | some na2, some nb2 => (sameTermOrEq? ctx a1 na2) <&&> (sameTermOrEq? ctx b1 nb2)
      | _, _ => pure false
    let (sa, sb, rPf) ← if (swapped && !direct) || negSame then
        pure (b1, a1, ← mkRadiusSymm n Γ a1 b1 A B curPf)
      else pure (a1, b1, curPf)
    let up ← mkUpperOfRadius n Γ sa sb A B rPf
    coerceFinish ctx gForm allowMono up (.upper sa sb A B) (fuel - 1)

  | .radius a1 b1 A B, .order _ _ =>
    let up ← mkUpperOfRadius n Γ a1 b1 A B curPf
    coerceFinish ctx gForm allowMono up (.upper a1 b1 A B) (fuel - 1)

  | .order a1 b1, .upper _ _ C D =>
    let up ← mkAppOptM ``upper_of_order #[some n, some Γ, some a1, some b1, some C, some D, some curPf]
    coerceFinish ctx gForm allowMono up (.upper a1 b1 C D) (fuel - 1)

  | .upper a1 b1 A B, .order a2 b2 =>
    let pZero := mkApp (mkConst ``LeanProofs.ConciseIPRA.PTm.zero) n
    if let some eqZero ← proveEqPure? ctx A pZero true then
      let u0 ← mkUpperCongr n Γ a1 a1 b1 b1 A pZero B B
        (← mkEqRefl n Γ a1) (← mkEqRefl n Γ b1) eqZero (← mkEqRefl n Γ B) curPf
      let hB ← solvePosGoal ctx B
      let ord ← mkAppOptM ``order_of_upper_zero #[some n, some Γ, some a1, some b1, some B, some hB, some u0]
      if (← matchTermFast a1 a2) && (← matchTermFast b1 b2) then return ord
      return ← mkOrderCongr n Γ a1 a2 b1 b2 (← solveSideEqGoal ctx a1 a2) (← solveSideEqGoal ctx b1 b2) ord
    throwError "ipra_val_mono: expected zero numerator on `upper {a1} {b1} {A} {B}` to derive `le (crossLeft _ _)`"

  | .order a1 b1, .order a2 b2 =>
    if (← matchTermFast a1 a2) && (← matchTermFast b1 b2) then return curPf
    mkOrderCongr n Γ a1 a2 b1 b2 (← solveSideEqGoal ctx a1 a2) (← solveSideEqGoal ctx b1 b2) curPf

  | .upper a1 b1 A B, .upper a2 b2 C D =>
    let (aCur, bCur, pf0) ← do
      if (← matchTermFast a1 a2) && (← matchTermFast b1 b2) then pure (a1, b1, curPf)
      else if let some res ← alignNegateUpper ctx curPf a1 b1 A B a2 b2 then pure res
      else pure (a1, b1, curPf)
    let pfAligned ← do
      if (← matchTermFast aCur a2) && (← matchTermFast bCur b2) then pure pf0
      else
        let ea ← solveSideEqGoal ctx aCur a2
        let eb ← solveSideEqGoal ctx bCur b2
        mkUpperCongr n Γ aCur a2 bCur b2 A A B B ea eb (← mkEqRefl n Γ A) (← mkEqRefl n Γ B) pf0
    if (← isDefEqFast A C) && (← isDefEqFast B D) then return pfAligned
    let eqA? ← proveEqPure? ctx A C true
    let eqB? ← proveEqPure? ctx B D true
    if let (some eA, some eB) := (eqA?, eqB?) then
      return ← mkUpperCongr n Γ a2 a2 b2 b2 A C B D
        (← mkEqRefl n Γ a2) (← mkEqRefl n Γ b2) eA eB pfAligned
    if !allowMono then
      let lhsCross ← mkPMul A D
      let rhsCross ← mkPMul C B
      if let some heq ← tryEqPure? ctx lhsCross rhsCross then
        let hB ← solvePosGoal ctx B
        return ← mkAppOptM ``vb_upper_equiv #[some n, some Γ, some a2, some b2, some A, some B, some C, some D, some hB, some heq, some pfAligned]
      let eA ← solveBudgetEqGoal ctx A C
      let eB ← solveBudgetEqGoal ctx B D
      return ← mkUpperCongr n Γ a2 a2 b2 b2 A C B D
        (← mkEqRefl n Γ a2) (← mkEqRefl n Γ b2) eA eB pfAligned
    if ← isDefEqFast B D then
      let hB ← solvePosGoal ctx B
      let hAC ← solveLeGoal ctx A C
      return ← mkAppOptM ``vb_upper_mono_same #[some n, some Γ, some a2, some b2, some A, some C, some B, some hB, some hAC, some pfAligned]
    if ← isDefEqFast A C then
      let hB ← solvePosGoal ctx B
      let hDB ← solveLeGoal ctx D B
      return ← mkAppOptM ``upper_mono_den #[some n, some Γ, some a2, some b2, some A, some B, some D, some hB, some hDB, some pfAligned]
    let hB ← solvePosGoal ctx B
    let hAD ← solveLeGoal ctx (← mkPMul A D) (← mkPMul C B)
    mkAppOptM ``upper_mono #[some n, some Γ, some a2, some b2, some A, some B, some C, some D, some hB, some pfAligned, some hAD]

  | .radius a1 b1 A B, .radius a2 b2 C D =>
    let dirF ← sameTermOrEq? ctx a1 a2
    let dirS ← sameTermOrEq? ctx b1 b2
    let pf0 ← do
      if dirF && dirS then pure curPf
      else if (← sameTermOrEq? ctx b1 a2) && (← sameTermOrEq? ctx a1 b2) then
        mkRadiusSymm n Γ a1 b1 A B curPf
      else if let (some na1, some nb1) := (matchNegate? a1, matchNegate? b1) then
        if (← sameTermOrEq? ctx na1 a2) && (← sameTermOrEq? ctx nb1 b2) then
          mkAppOptM ``vb_radius_unnegate #[some n, some Γ, some na1, some nb1, some A, some B, some curPf]
        else if (← sameTermOrEq? ctx nb1 a2) && (← sameTermOrEq? ctx na1 b2) then
          let sym1 ← mkRadiusSymm n Γ a1 b1 A B curPf
          mkAppOptM ``vb_radius_unnegate #[some n, some Γ, some nb1, some na1, some A, some B, some sym1]
        else pure curPf
      else if let (some na2, some nb2) := (matchNegate? a2, matchNegate? b2) then
        if (← sameTermOrEq? ctx a1 na2) && (← sameTermOrEq? ctx b1 nb2) then
          mkAppOptM ``radius_negate #[some n, some Γ, some a1, some b1, some A, some B, some curPf]
        else if (← sameTermOrEq? ctx b1 na2) && (← sameTermOrEq? ctx a1 nb2) then
          let sym1 ← mkRadiusSymm n Γ a1 b1 A B curPf
          mkAppOptM ``radius_negate #[some n, some Γ, some b1, some a1, some A, some B, some sym1]
        else pure curPf
      else pure curPf
    let pTy ← checkPrfExprStrict m!"aligned radius" pf0 n Γ
    let some (ca, cb, _, _) := matchRadius? (← peelValueDef pTy ctx.userSet)
      | throwError "internal error aligning radius"
    let pfAligned ← do
      if (← matchTermFast ca a2) && (← matchTermFast cb b2) then pure pf0
      else
        let ea ← solveSideEqGoal ctx ca a2
        let eb ← solveSideEqGoal ctx cb b2
        mkRadiusCongr n Γ ca a2 cb b2 A A B B ea eb (← mkEqRefl n Γ A) (← mkEqRefl n Γ B) pf0
    if (← isDefEqFast A C) && (← isDefEqFast B D) then return pfAligned
    let eqA? ← proveEqPure? ctx A C true
    let eqB? ← proveEqPure? ctx B D true
    if let (some eA, some eB) := (eqA?, eqB?) then
      return ← mkRadiusCongr n Γ a2 a2 b2 b2 A C B D
        (← mkEqRefl n Γ a2) (← mkEqRefl n Γ b2) eA eB pfAligned
    if !allowMono then
      let lhsCross ← mkPMul A D
      let rhsCross ← mkPMul C B
      if let some heq ← tryEqPure? ctx lhsCross rhsCross then
        let hB ← solvePosGoal ctx B
        return ← mkAppOptM ``vb_radius_equiv #[some n, some Γ, some a2, some b2, some A, some B, some C, some D, some hB, some heq, some pfAligned]
      let eA ← solveBudgetEqGoal ctx A C
      let eB ← solveBudgetEqGoal ctx B D
      return ← mkRadiusCongr n Γ a2 a2 b2 b2 A C B D
        (← mkEqRefl n Γ a2) (← mkEqRefl n Γ b2) eA eB pfAligned
    if ← isDefEqFast B D then
      let hB ← solvePosGoal ctx B
      let hAC ← solveLeGoal ctx A C
      return ← mkAppOptM ``vb_radius_mono_same #[some n, some Γ, some a2, some b2, some A, some C, some B, some hB, some hAC, some pfAligned]
    if ← isDefEqFast A C then
      let hB ← solvePosGoal ctx B
      let hDB ← solveLeGoal ctx D B
      return ← mkAppOptM ``vb_radius_mono_den #[some n, some Γ, some a2, some b2, some A, some B, some D, some hB, some hDB, some pfAligned]
    let hB ← solvePosGoal ctx B
    let hAD ← solveLeGoal ctx (← mkPMul A D) (← mkPMul C B)
    mkAppOptM ``radius_mono #[some n, some Γ, some a2, some b2, some A, some B, some C, some D, some hB, some pfAligned, some hAD]

  | _, .radius _ _ _ _ =>
    throwError "ipra_val_mono/congr: cannot coerce non-`radius` bound to `radius` (use `ipra_val_bound` with two opposing `upper` bounds)"

private def coerceValueToGoal (ctx : ValCtx) (goal : MVarId) (goalφ srcPf srcTy : Expr)
    (allowMono : Bool) : TacticM Unit := do
  goal.withContext do
    let some gForm ← asValueForm? goalφ ctx.userSet
      | throwError "expected `upper`, `radius`, or `le (crossLeft _ _)` goal, got `{goalφ}`"
    let some sForm ← asValueForm? srcTy ctx.userSet
      | throwError "expected `upper`, `radius`, or `le (crossLeft _ _)` derivation, got `{srcTy}`"
    let resPf ← coerceFinish ctx gForm allowMono srcPf sForm 4
    goal.assign resPf

/-! ## Tactic 4: `ipra_val_chain` -/

private inductive ValChainLink where
  | upper (pf a b A B : Expr)
  | radius (pf a b A B : Expr)
  | order (pf a b : Expr)
  | eqv (pf u v : Expr)

private def parseValChainLink (e ty : Expr) (userSet : NameSet) : TacticM ValChainLink := do
  let peeled ← peelValueDef ty userSet
  if let some (a, b, A, B) := matchUpper? peeled then return .upper e a b A B
  if let some (a, b, A, B) := matchRadius? peeled then return .radius e a b A B
  if let some (a, b) := matchCrossLeftOrder? peeled then return .order e a b
  if let some (u, v) := matchFmEq? peeled then return .eqv e u v
  throwError "ipra_val_chain: expected `upper`, `radius`, `le (crossLeft _ _)`, or `≐` link, got `{ty}`"

private def runValChainEmpty (ctx : ValCtx) (goal : MVarId) (gForm : ValueForm) : TacticM (Array MVarId) := do
  let (n, Γ) := (ctx.n, ctx.Γ)
  match gForm with
  | .radius a b C D =>
    let pf0 ← mkAppOptM ``radius_diagonal #[some n, some Γ, some a, some C, some D]
    let pf ← if ← matchTermFast a b then pure pf0 else
      mkRadiusCongr n Γ a a a b C C D D (← mkEqRefl n Γ a) (← solveSideEqGoal ctx a b) (← mkEqRefl n Γ C) (← mkEqRefl n Γ D) pf0
    goal.assign pf
    ctx.subgoals.get
  | .upper a b C D =>
    let pf0 ← mkAppOptM ``vb_upper_diag #[some n, some Γ, some a, some C, some D]
    let pf ← if ← matchTermFast a b then pure pf0 else
      mkUpperCongr n Γ a a a b C C D D (← mkEqRefl n Γ a) (← solveSideEqGoal ctx a b) (← mkEqRefl n Γ C) (← mkEqRefl n Γ D) pf0
    goal.assign pf
    ctx.subgoals.get
  | .order _ _ =>
    throwError "ipra_val_chain: empty chain requires `upper` or `radius` goal"

private def alignEqRight (ctx : ValCtx) (curB u v eqPf : Expr) : TacticM (Expr × Expr) := do
  let (n, Γ) := (ctx.n, ctx.Γ)
  if ← matchTermFast curB u then return (v, eqPf)
  if ← matchTermFast curB v then return (u, ← mkEqSymm n Γ u v eqPf)
  if let some bridge ← proveEqPure? ctx curB u then return (v, ← mkEqTrans n Γ curB u v bridge eqPf)
  if let some bridge ← proveEqPure? ctx curB v then
    return (u, ← mkEqTrans n Γ curB v u bridge (← mkEqSymm n Γ u v eqPf))
  throwError "ipra_val_chain: equality `{u} ≐ {v}` does not match frontier `{curB}`"

private def alignUpperStart (ctx : ValCtx) (target a b A B pf : Expr) (strict : Bool) :
    TacticM (Expr × Expr × Expr) := do
  let (n, Γ) := (ctx.n, ctx.Γ)
  if ← matchTermFast a target then return (a, b, pf)
  if let some bridge ← proveEqPure? ctx a target then
    let pf' ← mkUpperCongr n Γ a target b b A A B B bridge (← mkEqRefl n Γ b) (← mkEqRefl n Γ A) (← mkEqRefl n Γ B) pf
    return (target, b, pf')
  if strict then
    throwError "ipra_val_chain: `upper {a} {b}` does not start at frontier `{target}`"
  return (a, b, pf)

private def alignRadiusStart (ctx : ValCtx) (target a b A B pf : Expr) (strict : Bool) :
    TacticM (Expr × Expr × Expr) := do
  let (n, Γ) := (ctx.n, ctx.Γ)
  if ← matchTermFast a target then return (a, b, pf)
  if ← matchTermFast b target then
    return (b, a, ← mkRadiusSymm n Γ a b A B pf)
  if let some bridge ← proveEqPure? ctx a target then
    let pf' ← mkRadiusCongr n Γ a target b b A A B B bridge (← mkEqRefl n Γ b) (← mkEqRefl n Γ A) (← mkEqRefl n Γ B) pf
    return (target, b, pf')
  if let some bridge ← proveEqPure? ctx b target then
    let sym ← mkRadiusSymm n Γ a b A B pf
    let pf' ← mkRadiusCongr n Γ b target a a A A B B bridge (← mkEqRefl n Γ a) (← mkEqRefl n Γ A) (← mkEqRefl n Γ B) sym
    return (target, a, pf')
  if strict then
    throwError "ipra_val_chain: `radius {a} {b}` does not connect to frontier `{target}`"
  return (a, b, pf)

private def alignOrderStart (ctx : ValCtx) (target x y pf : Expr) : TacticM (Expr × Expr × Expr) := do
  let (n, Γ) := (ctx.n, ctx.Γ)
  if ← matchTermFast x target then return (x, y, pf)
  if let some bridge ← proveEqPure? ctx x target then
    return (target, y, ← mkOrderCongr n Γ x target y y bridge (← mkEqRefl n Γ y) pf)
  throwError "ipra_val_chain: exact order `crossLeft {x} {y}` does not match frontier `{target}`"

private def combineUpperLinks (ctx : ValCtx) (a b c A B C D pf1 pf2 : Expr) :
    TacticM (ValueForm × Expr) := do
  let (n, Γ) := (ctx.n, ctx.Γ)
  if ← isDefEqFast B D then
    if let some hB ← proveValPos? n Γ B ctx.posHints ctx.userSet then
      let pf ← mkAppOptM ``upper_triangle_same
        #[some n, some Γ, some a, some b, some c, some A, some C, some B, some hB, some pf1, some pf2]
      return (.upper a c (← mkPAdd A C) B, pf)
  let pf ← mkAppOptM ``upper_triangle
    #[some n, some Γ, some a, some b, some c, some A, some B, some C, some D, some pf1, some pf2]
  return (.upper a c (← mkPAdd (← mkPMul A D) (← mkPMul C B)) (← mkPMul B D), pf)

private def combineRadiusLinks (ctx : ValCtx) (a b c A B C D pf1 pf2 : Expr) :
    TacticM (ValueForm × Expr) := do
  let (n, Γ) := (ctx.n, ctx.Γ)
  if ← isDefEqFast B D then
    if let some hB ← proveValPos? n Γ B ctx.posHints ctx.userSet then
      let pf ← mkAppOptM ``radius_triangle_same
        #[some n, some Γ, some a, some b, some c, some A, some C, some B, some hB, some pf1, some pf2]
      return (.radius a c (← mkPAdd A C) B, pf)
  let pf ← mkAppOptM ``radius_triangle
    #[some n, some Γ, some a, some b, some c, some A, some B, some C, some D, some pf1, some pf2]
  return (.radius a c (← mkPAdd (← mkPMul A D) (← mkPMul C B)) (← mkPMul B D), pf)

private def runValChain (goal : MVarId) (linkTerms : Array Term) (withTerms? : Option (Array Term))
    (userLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) : TacticM (Array MVarId) := do
  let (n, Γ, goalφ) ← parsePrfGoal goal
  let ctx ← mkValCtx goal n Γ withTerms? userLs
  goal.withContext do
    let some gForm ← asValueForm? goalφ ctx.userSet
      | throwError "ipra_val_chain: expected `upper`, `radius`, or `le (crossLeft _ _)` goal, got `{goalφ}`"
    if linkTerms.isEmpty then return ← runValChainEmpty ctx goal gForm
    let links ← linkTerms.mapM fun stx => do
      let (e, ty) ← elabPrfTerm m!"chain link `{stx}`" stx n Γ
      parseValChainLink e ty ctx.userSet
    let goalStart := match gForm with
      | .upper a _ _ _ => a
      | .radius a _ _ _ => a
      | .order a _ => a
    let wantUpper := match gForm with | .radius _ _ _ _ => false | _ => true
    let mut leadEq? : Option (Expr × Expr × Expr) := none
    let mut leadOrders : Array (Expr × Expr × Expr) := #[]
    let mut state? : Option ValueForm := none
    let mut statePf : Expr := Expr.sort Level.zero
    for link in links do
      match state?, link with
      | none, .eqv pf u v =>
        if !leadOrders.isEmpty then
          let (ordPf, oX, oY) := leadOrders.back!
          let (nextPt, stepEq) ← alignEqRight ctx oY u v pf
          let ordPf' ← mkOrderCongr n Γ oX oX oY nextPt (← mkEqRefl n Γ oX) stepEq ordPf
          leadOrders := leadOrders.pop.push (ordPf', oX, nextPt)
        else
          let curPt := match leadEq? with | some (_, cur, _) => cur | none => goalStart
          let (nextPt, stepEq) ← alignEqRight ctx curPt u v pf
          leadEq? ← match leadEq? with
            | none => pure (some (goalStart, nextPt, stepEq))
            | some (s, _, prev) => pure (some (s, nextPt, ← mkEqTrans n Γ s curPt nextPt prev stepEq))
      | none, .order pf x y =>
        let curPt := if leadOrders.isEmpty then
            match leadEq? with | some (_, cur, _) => cur | none => goalStart
          else
            let (_, _, yPrev) := leadOrders.back!
            yPrev
        let (x', y', pf') ← alignOrderStart ctx curPt x y pf
        let pfL ← if leadOrders.isEmpty then
            match leadEq? with
            | none => pure pf'
            | some (s, _, eqL) => mkOrderCongr n Γ x' s y' y' (← mkEqSymm n Γ s x' eqL) (← mkEqRefl n Γ y') pf'
          else pure pf'
        let startX := if leadOrders.isEmpty then
            match leadEq? with | some (s, _, _) => s | none => x'
          else x'
        leadEq? := none
        leadOrders := leadOrders.push (pfL, startX, y')
      | none, .upper pf a b A B =>
        let mut curPf := pf
        let mut curA := a
        let mut curB := b
        if !leadOrders.isEmpty then
          let (_, _, ordEnd) := leadOrders.back!
          (curA, curB, curPf) ← alignUpperStart ctx ordEnd curA curB A B curPf false
          for (ordPf, oX, _) in leadOrders.reverse do
            curPf ← mkAppOptM ``upper_order_left #[some n, some Γ, some oX, some curA, some curB, some A, some B, some ordPf, some curPf]
            curA := oX
          leadOrders := #[]
        if let some (s, curPt, eqL) := leadEq? then
          (curA, curB, curPf) ← alignUpperStart ctx curPt curA curB A B curPf false
          curPf ← mkUpperCongr n Γ curA s curB curB A A B B (← mkEqSymm n Γ s curA eqL)
            (← mkEqRefl n Γ curB) (← mkEqRefl n Γ A) (← mkEqRefl n Γ B) curPf
          curA := s
          leadEq? := none
        state? := some (.upper curA curB A B)
        statePf := curPf
      | none, .radius pf a b A B =>
        if !leadOrders.isEmpty || wantUpper then
          let mut curPf ← mkUpperOfRadius n Γ a b A B pf
          let mut curA := a
          let mut curB := b
          if !leadOrders.isEmpty then
            let (_, _, ordEnd) := leadOrders.back!
            (curA, curB, curPf) ← alignUpperStart ctx ordEnd curA curB A B curPf false
            for (ordPf, oX, _) in leadOrders.reverse do
              curPf ← mkAppOptM ``upper_order_left #[some n, some Γ, some oX, some curA, some curB, some A, some B, some ordPf, some curPf]
              curA := oX
            leadOrders := #[]
          if let some (s, curPt, eqL) := leadEq? then
            (curA, curB, curPf) ← alignUpperStart ctx curPt curA curB A B curPf false
            curPf ← mkUpperCongr n Γ curA s curB curB A A B B (← mkEqSymm n Γ s curA eqL)
              (← mkEqRefl n Γ curB) (← mkEqRefl n Γ A) (← mkEqRefl n Γ B) curPf
            curA := s
            leadEq? := none
          state? := some (.upper curA curB A B)
          statePf := curPf
        else
          let (curA, curB, curPf) ← match leadEq? with
            | none => alignRadiusStart ctx goalStart a b A B pf false
            | some (s, curPt, eqL) =>
              let (a', b', pf') ← alignRadiusStart ctx curPt a b A B pf false
              let pf'' ← mkRadiusCongr n Γ a' s b' b' A A B B (← mkEqSymm n Γ s a' eqL)
                (← mkEqRefl n Γ b') (← mkEqRefl n Γ A) (← mkEqRefl n Γ B) pf'
              pure (s, b', pf'')
          leadEq? := none
          state? := some (.radius curA curB A B)
          statePf := curPf
      | some (.upper a b A B), .eqv pf u v =>
        let (b', stepEq) ← alignEqRight ctx b u v pf
        state? := some (.upper a b' A B)
        statePf ← mkUpperCongr n Γ a a b b' A A B B (← mkEqRefl n Γ a) stepEq (← mkEqRefl n Γ A) (← mkEqRefl n Γ B) statePf
      | some (.radius a b A B), .eqv pf u v =>
        let (b', stepEq) ← alignEqRight ctx b u v pf
        state? := some (.radius a b' A B)
        statePf ← mkRadiusCongr n Γ a a b b' A A B B (← mkEqRefl n Γ a) stepEq (← mkEqRefl n Γ A) (← mkEqRefl n Γ B) statePf
      | some (.upper a b A B), .order pf x y =>
        let (_, c, ordPf) ← alignOrderStart ctx b x y pf
        state? := some (.upper a c A B)
        statePf ← mkAppOptM ``upper_order_right #[some n, some Γ, some a, some b, some c, some A, some B, some statePf, some ordPf]
      | some (.radius a b A B), .order pf x y =>
        let up1 ← mkUpperOfRadius n Γ a b A B statePf
        let (_, c, ordPf) ← alignOrderStart ctx b x y pf
        state? := some (.upper a c A B)
        statePf ← mkAppOptM ``upper_order_right #[some n, some Γ, some a, some b, some c, some A, some B, some up1, some ordPf]
      | some (.upper a b A B), .upper pf2 a2 b2 C D =>
        let (_, c, pf2') ← alignUpperStart ctx b a2 b2 C D pf2 true
        let (nf, npf) ← combineUpperLinks ctx a b c A B C D statePf pf2'
        state? := some nf
        statePf := npf
      | some (.upper a b A B), .radius pf2 a2 b2 C D =>
        let up2 ← mkUpperOfRadius n Γ a2 b2 C D pf2
        let (_, c, pf2') ← alignUpperStart ctx b a2 b2 C D up2 true
        let (nf, npf) ← combineUpperLinks ctx a b c A B C D statePf pf2'
        state? := some nf
        statePf := npf
      | some (.radius a b A B), .upper pf2 a2 b2 C D =>
        let up1 ← mkUpperOfRadius n Γ a b A B statePf
        let (_, c, pf2') ← alignUpperStart ctx b a2 b2 C D pf2 true
        let (nf, npf) ← combineUpperLinks ctx a b c A B C D up1 pf2'
        state? := some nf
        statePf := npf
      | some (.radius a b A B), .radius pf2 a2 b2 C D =>
        let (_, c, pf2') ← alignRadiusStart ctx b a2 b2 C D pf2 true
        let (nf, npf) ← combineRadiusLinks ctx a b c A B C D statePf pf2'
        state? := some nf
        statePf := npf
      | some (.order _ _), _ =>
        throwError "internal error: unexpected order state"
    let finalForm ← match state? with
      | some sf => pure sf
      | none =>
        if !leadOrders.isEmpty then
          let pZero := mkApp (mkConst ``LeanProofs.ConciseIPRA.PTm.zero) n
          let pOne := mkApp (mkConst ``LeanProofs.IPRA.one) n
          let mut curPf := statePf
          let mut curA := goalStart
          let mut curB := goalStart
          for i in [:leadOrders.size] do
            let (ordPf, oX, oY) := leadOrders[i]!
            if i == 0 then
              curA := oX
              curB := oY
              curPf ← mkAppOptM ``upper_of_order #[some n, some Γ, some oX, some oY, some pZero, some pOne, some ordPf]
            else
              curPf ← mkAppOptM ``upper_order_right #[some n, some Γ, some curA, some oX, some oY, some pZero, some pOne, some curPf, some ordPf]
              curB := oY
          statePf := curPf
          pure (.upper curA curB pZero pOne)
        else
          throwError "ipra_val_chain: chain must include at least one `upper`, `radius`, or `order` link"
    let resPf ← coerceFinish ctx gForm true statePf finalForm 4
    goal.assign resPf
    ctx.subgoals.get

/-! ## Tactic 5: `ipra_val_bound` -/

private def solveValBound (ctx : ValCtx) (goal : MVarId) (goalφ : Expr) : TacticM Bool := do
  let (n, Γ) := (ctx.n, ctx.Γ)
  goal.withContext do
    let some gForm ← asValueForm? goalφ ctx.userSet
      | throwError "ipra_val_bound: expected `upper` or `radius` goal, got `{goalφ}`"

    -- Collect candidate source facts from context + `with`
    let mut sources : Array (Expr × ValueForm) := #[]
    for (h, hφ) in ctx.allHints do
      let peeled ← peelValueDef hφ ctx.userSet
      if let some (a, b, A, B) := matchUpper? peeled then
        sources := sources.push (h, .upper a b A B)
      else if let some (a, b, A, B) := matchRadius? peeled then
        sources := sources.push (h, .radius a b A B)
      else if let some (a, b) := matchCrossLeftOrder? peeled then
        sources := sources.push (h, .order a b)

    let findSingle? (tA tB : Expr) (needRadius : Bool := false) : TacticM (Option (Expr × ValueForm)) := do
      for (h, sf) in sources do
        match sf with
        | .upper sa sb _ _ =>
          if !needRadius && (← sameTermOrEq? ctx sa tA) && (← sameTermOrEq? ctx sb tB) then return some (h, sf)
        | .radius sa sb _ _ =>
          if ((← sameTermOrEq? ctx sa tA) && (← sameTermOrEq? ctx sb tB)) ||
             ((← sameTermOrEq? ctx sb tA) && (← sameTermOrEq? ctx sa tB)) then return some (h, sf)
        | .order sa sb =>
          if !needRadius && (← sameTermOrEq? ctx sa tA) && (← sameTermOrEq? ctx sb tB) then return some (h, sf)
      for (h, sf) in sources do
        match sf with
        | .upper sa sb _ _ =>
          if !needRadius then
            if let (some ntA, some ntB) := (matchNegate? tA, matchNegate? tB) then
              if (← sameTermOrEq? ctx sa ntB) && (← sameTermOrEq? ctx sb ntA) then return some (h, sf)
            if let some nsa := matchNegate? sa then
              if let some ntA := matchNegate? tA then
                if (← sameTermOrEq? ctx sb ntA) && (← sameTermOrEq? ctx nsa tB) then return some (h, sf)
            if let some nnsa := matchNegate? sa >>= matchNegate? then
              if (← sameTermOrEq? ctx nnsa tA) && (← sameTermOrEq? ctx sb tB) then return some (h, sf)
            if let some nnsb := matchNegate? sb >>= matchNegate? then
              if (← sameTermOrEq? ctx sa tA) && (← sameTermOrEq? ctx nnsb tB) then return some (h, sf)
        | .radius sa sb _ _ =>
          if let (some na, some nb) := (matchNegate? sa, matchNegate? sb) then
            if ((← sameTermOrEq? ctx na tA) && (← sameTermOrEq? ctx nb tB)) ||
               ((← sameTermOrEq? ctx nb tA) && (← sameTermOrEq? ctx na tB)) then return some (h, sf)
          if let (some na, some nb) := (matchNegate? tA, matchNegate? tB) then
            if ((← sameTermOrEq? ctx sa na) && (← sameTermOrEq? ctx sb nb)) ||
               ((← sameTermOrEq? ctx sb na) && (← sameTermOrEq? ctx sa nb)) then return some (h, sf)
        | _ => pure ()
      return none

    let findUpperOrRadius? (tA tB : Expr) : TacticM (Option (Expr × ValueForm)) := do
      for (h, sf) in sources do
        match sf with
        | .upper sa sb _ _ =>
          if (← sameTermOrEq? ctx sa tA) && (← sameTermOrEq? ctx sb tB) then return some (h, sf)
        | .radius sa sb _ _ =>
          if ((← sameTermOrEq? ctx sa tA) && (← sameTermOrEq? ctx sb tB)) ||
             ((← sameTermOrEq? ctx sb tA) && (← sameTermOrEq? ctx sa tB)) then return some (h, sf)
        | _ => pure ()
      return none

    match gForm with
    | .radius a b C D =>
      if ← sameTermOrEq? ctx a b then
        let pf ← mkAppOptM ``radius_diagonal #[some n, some Γ, some a, some C, some D]
        goal.assign pf; return true
      if let some (h, sf) ← findSingle? a b true then
        let pf ← coerceFinish ctx gForm true h sf 4
        goal.assign pf; return true
      if let (some (h1, sf1), some (h2, sf2)) := (← findUpperOrRadius? a b, ← findUpperOrRadius? b a) then
        let u1 ← coerceFinish ctx (.upper a b C D) true h1 sf1 4
        let u2 ← coerceFinish ctx (.upper b a C D) true h2 sf2 4
        let pf ← mkAppOptM ``radius_of_upper #[some n, some Γ, some a, some b, some C, some D, some u1, some u2]
        goal.assign pf; return true
      return false

    | .upper a b C D =>
      if ← matchTermFast a b then
        let pf ← mkAppOptM ``vb_upper_diag #[some n, some Γ, some a, some C, some D]
        goal.assign pf; return true
      if let (some (a1, c1), some (b1, d1)) := (matchAdd? a, matchAdd? b) then
        if let (some (h1, sf1), some (h2, sf2)) := (← findSingle? a1 b1, ← findSingle? c1 d1) then
          match sf1, sf2 with
          | .order .., .upper _ _ C2 D2 =>
            let pfSum ← mkAppOptM ``vb_add_upper_order_left #[some n, some Γ, some a1, some b1, some c1, some d1, some C2, some D2, some h1, some h2]
            let res ← coerceFinish ctx gForm true pfSum (.upper a b C2 D2) 4
            goal.assign res; return true
          | .upper _ _ A1 B1, .order .. =>
            let pfSum ← mkAppOptM ``add_upper_order_right #[some n, some Γ, some a1, some b1, some c1, some d1, some A1, some B1, some h1, some h2]
            let res ← coerceFinish ctx gForm true pfSum (.upper a b A1 B1) 4
            goal.assign res; return true
          | _, _ =>
            let (u1, A1, B1) ← match sf1 with
              | .upper _ _ A B => pure (h1, A, B)
              | .radius u v A B =>
                let h1' ← if ← matchTermFast u a1 then pure h1 else mkRadiusSymm n Γ u v A B h1
                pure (← mkUpperOfRadius n Γ a1 b1 A B h1', A, B)
              | .order u v =>
                let z := mkApp (mkConst ``LeanProofs.ConciseIPRA.PTm.zero) n
                let p1 := mkApp (mkConst ``LeanProofs.IPRA.one) n
                pure (← mkAppOptM ``upper_of_order #[some n, some Γ, some u, some v, some z, some p1, some h1], z, p1)
            let (u2, A2, B2) ← match sf2 with
              | .upper _ _ A B => pure (h2, A, B)
              | .radius u v A B =>
                let h2' ← if ← matchTermFast u c1 then pure h2 else mkRadiusSymm n Γ u v A B h2
                pure (← mkUpperOfRadius n Γ c1 d1 A B h2', A, B)
              | .order u v =>
                let z := mkApp (mkConst ``LeanProofs.ConciseIPRA.PTm.zero) n
                let p1 := mkApp (mkConst ``LeanProofs.IPRA.one) n
                pure (← mkAppOptM ``upper_of_order #[some n, some Γ, some u, some v, some z, some p1, some h2], z, p1)
            let (pfSum, sumForm) ← do
              if ← isDefEqFast B1 B2 then
                if let some hB1 ← proveValPos? n Γ B1 ctx.posHints ctx.userSet then
                  pure (← mkAppOptM ``add_upper_same #[some n, some Γ, some a1, some b1, some c1, some d1, some A1, some A2, some B1, some hB1, some u1, some u2],
                    ValueForm.upper a b (← mkPAdd A1 A2) B1)
                else
                  pure (← mkAppOptM ``add_upper #[some n, some Γ, some a1, some b1, some c1, some d1, some A1, some B1, some A2, some B2, some u1, some u2],
                    ValueForm.upper a b (← mkPAdd (← mkPMul A1 B2) (← mkPMul A2 B1)) (← mkPMul B1 B2))
              else
                pure (← mkAppOptM ``add_upper #[some n, some Γ, some a1, some b1, some c1, some d1, some A1, some B1, some A2, some B2, some u1, some u2],
                  ValueForm.upper a b (← mkPAdd (← mkPMul A1 B2) (← mkPMul A2 B1)) (← mkPMul B1 B2))
            let res ← coerceFinish ctx gForm true pfSum sumForm 4
            goal.assign res; return true
      if let some (h, sf) ← findSingle? a b then
        let res ← coerceFinish ctx gForm true h sf 4
        goal.assign res; return true
      return false

    | .order a b =>
      if let some (h, sf) ← findSingle? a b then
        let res ← coerceFinish ctx gForm true h sf 4
        goal.assign res; return true
      return false

end LeanProofs.IPRA.Analysis.ValueBoundTactics

/-! ## Section 5: Public User-Facing Tactics -/

open Lean Elab Tactic Meta
open LeanProofs.IPRA.Analysis.ValueBoundTactics

/-- `ipra_val_pos (with [h₁, …])? (using [d₁, …])?`:
prove `Γ ⊢[PRAAx] le one t` or `Γ ⊢[PRAAx] lt zero t` over literals, `succ`, `denominatorOf`,
`productDenominator`, `pw`, `unit`/`scale`, `*`, `+`, context hints, and `using [...]` definitions. -/
syntax "ipra_val_pos" (" with " "[" term,* "]")? (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

/-- `ipra_val_congr term (with [e₁, …])? (using [d₁, …])?`:
transport an `upper` or `radius` derivation across endpoint/budget equalities, symmetry,
`negate`, `radius → upper`, and exact factor cancellation (`A * D ≐ C * B`). -/
syntax "ipra_val_congr " term (" with " "[" term,* "]")? (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

/-- `ipra_val_mono term (with [p₁, …])? (using [d₁, …])?`:
relax `upper` / `radius` budgets via `upper_mono` / `radius_mono`, or convert between
`le (crossLeft a b) (crossLeft b a)` and `upper`. -/
syntax "ipra_val_mono " term (" with " "[" term,* "]")? (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

/-- `ipra_val_chain [h₁, …, hₖ] (with [p₁, …])? (using [d₁, …])?`:
chain `upper`, `radius`, `le (crossLeft _ _)`, and `≐` links into `upper` or `radius`,
finishing with monotonicity relaxation. -/
syntax "ipra_val_chain " "[" term,* "]" (" with " "[" term,* "]")? (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

/-- `ipra_val_bound (with [p₁, …])? (using [d₁, …])?`:
synthesize `radius` from opposing `upper`s, `upper (add _ _) (add _ _)`, `negate` bounds,
or single-hypothesis relaxation from the context and `with [...]`. -/
syntax "ipra_val_bound" (" with " "[" term,* "]")? (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

elab_rules : tactic
  | `(tactic| ipra_val_pos $[with [$hs,*]]? $[using [$ls,*]]?) => do
    let w := hs.map (·.getElems)
    let simpLs := match ls with | some ls => ls.getElems | none => #[]
    let userSet ← userLsToSet simpLs
    let goal :: rest ← getGoals | throwNoGoalsToBeSolved
    let (n, Γ, _) ← parsePrfGoal goal
    let (allHints, extras) ← collectHints n Γ w
    let posHints ← goal.withContext (buildPosHints n Γ allHints)
    let ok ← proveValPosWithFallback goal posHints extras simpLs userSet
    unless ok do
      goal.withContext do
        throwError "ipra_val_pos: could not prove positivity for `{← goal.getType}`"
    setGoals rest

  | `(tactic| ipra_val_congr $src $[with [$hs,*]]? $[using [$ls,*]]?) => do
    let simpLs := match ls with | some ls => ls.getElems | none => #[]
    let goal :: rest ← getGoals | throwNoGoalsToBeSolved
    let (n, Γ, goalφ) ← parsePrfGoal goal
    let ctx ← mkValCtx goal n Γ (hs.map (·.getElems)) simpLs
    let (srcPf, srcTy) ← goal.withContext (elabPrfTerm m!"source `{src}`" src n Γ)
    coerceValueToGoal ctx goal goalφ srcPf srcTy false
    setGoals ((← ctx.subgoals.get).toList ++ rest)

  | `(tactic| ipra_val_mono $src $[with [$hs,*]]? $[using [$ls,*]]?) => do
    let simpLs := match ls with | some ls => ls.getElems | none => #[]
    let goal :: rest ← getGoals | throwNoGoalsToBeSolved
    let (n, Γ, goalφ) ← parsePrfGoal goal
    let ctx ← mkValCtx goal n Γ (hs.map (·.getElems)) simpLs
    let (srcPf, srcTy) ← goal.withContext (elabPrfTerm m!"source `{src}`" src n Γ)
    coerceValueToGoal ctx goal goalφ srcPf srcTy true
    setGoals ((← ctx.subgoals.get).toList ++ rest)

  | `(tactic| ipra_val_chain [$links,*] $[with [$hs,*]]? $[using [$ls,*]]?) => do
    let w := hs.map (·.getElems)
    let simpLs := match ls with | some ls => ls.getElems | none => #[]
    let goal :: rest ← getGoals | throwNoGoalsToBeSolved
    let rem ← runValChain goal links.getElems w simpLs
    setGoals (rem.toList ++ rest)

  | `(tactic| ipra_val_bound $[with [$hs,*]]? $[using [$ls,*]]?) => do
    let simpLs := match ls with | some ls => ls.getElems | none => #[]
    let goal :: rest ← getGoals | throwNoGoalsToBeSolved
    let (n, Γ, goalφ) ← parsePrfGoal goal
    let ctx ← mkValCtx goal n Γ (hs.map (·.getElems)) simpLs
    let ok ← solveValBound ctx goal goalφ
    unless ok do
      goal.withContext do
        throwError "ipra_val_bound: could not synthesize scalar value bound for `{goalφ}`"
    setGoals ((← ctx.subgoals.get).toList ++ rest)
