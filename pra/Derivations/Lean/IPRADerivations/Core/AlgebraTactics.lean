import IPRADerivations.Core.OrderTactics
import IPRADerivations.Core.IntCancel

/-!
# Automated Gröbner / Ring Equation Solver and Factor Cancellation Tactics

This zero-fan-out leaf tactic module extends `Core/OrderTactics` and `Core/IntCancel` with
two high-leverage automation tactics for equality derivations and multiplicative cancellation:

* `instNoNatZeroDivisorsGroth`: equips `Groth (Q Γ)` with `Lean.Grind.NoNatZeroDivisors`
  in every context `Γ` (without assuming consistency), allowing Lean's built-in Gröbner-basis
  ring solver in `grind` to cancel nonzero natural constant factors automatically;
* `ipra_alg (with [h₁, …] | with [*, h₁, …])? (using [d₁, …])?`:
  automatically derives `s ≐ t`, `ZT.eq u v`, nested object/meta conjunctions of equations
  (such as `φ₁ ⋏ φ₂` and `P₁ ∧ P₂`), and direct `Groth (Q Γ)` / `Q Γ` / `[CommRing R]`
  equalities by harvesting equations from sequent hypotheses (`Prf.hyp0`/`Prf.wk`), local
  context (with suffix, `[]`, and `Fm.shift` auto-weakening), and `[h₁, …]` (with dual
  `natEq`/`eq_add_of_le` lifting for `monus` goals), normalizing via `ipra_norm` / guarded
  `Finset.sum` linearity / `push_cast` / `toZ_def`, and closing via Gröbner-basis `grind`;
* `ipra_cancel c (with [h₁, …] | with [*, h₁, …])? (using [d₁, …])?`:
  cancels a positive natural factor `c : PTm n` or nonzero/positive integer factor `c : ZT n`
  from `a ≐ b`, `le a b`, `lt a b`, `ZT.eq x y`, or `zle x y`, automatically discharging the
  positivity/nonzeroness side obligation (`ipra_pos`, signed/neg/mul/abs-value integer rules,
  sequent/conjunction unpacking, `using` definition unfolding, and `ipra_zle!` fallbacks)
  and trying to close the scaled goal cleanly (`ipra_alg`, `ipra_le!`, or `ipra_zle!`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs true
set_option linter.unusedVariables true

namespace LeanProofs.IPRA.AlgebraTactics

/-! ## Kernel Cancellation Helpers and `NoNatZeroDivisors` for `Groth (Q Γ)` -/

section KernelHelpers

open LeanProofs.ConciseIPRA
open Syn
open scoped Fm
open LeanProofs.ConciseIPRA.PTm (zero succ)
open LeanProofs.IPRA.PTm (monus pred num)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Left cancellation by a nonzero natural numeral in `Groth (Q Γ)`. -/
theorem groth_nat_cancel {k : ℕ} (hk : k ≠ 0) {a b : Groth (Q Γ)}
    (h : (k : Groth (Q Γ)) * a = (k : Groth (Q Γ)) * b) : a = b := by
  induction a using Groth.ind with | h a₁ a₂ =>
  induction b using Groth.ind with | h b₁ b₂ =>
  induction a₁ using Q.ind with | h p₁ =>
  induction a₂ using Q.ind with | h p₂ =>
  induction b₁ using Q.ind with | h q₁ =>
  induction b₂ using Q.ind with | h q₂ =>
  have hmk : ∀ x y : Q Γ, Groth.mk x y = Groth.ι x - Groth.ι y := fun x y => by
    change Groth.mk x y = Groth.mk x 0 + Groth.mk 0 y
    simp [Groth.mk_add]
  have h1 : Γ ⊢[PRAAx] num k * (p₁ + q₂) ≐ num k * (q₁ + p₂) := by
    apply deriveNat
    simp only [Q.mk_mul, Q.mk_add, Q.mk_num, map_mul, map_add, map_natCast]
    have h' : (k : Groth (Q Γ)) * (Groth.ι (Q.mk Γ p₁) - Groth.ι (Q.mk Γ p₂)) =
        (k : Groth (Q Γ)) * (Groth.ι (Q.mk Γ q₁) - Groth.ι (Q.mk Γ q₂)) := by
      simpa only [hmk] using h
    linear_combination h'
  have h2 := natEq (Common.mul_cancel_eq
    (Common.pos_of_one_le (OrderTactics.one_le_num (Nat.pos_of_ne_zero hk))) h1)
  simp only [Q.mk_add, map_add] at h2
  rw [hmk, hmk]
  linear_combination h2

/-- Cancellation of nonzero natural scalar multiples in `Groth (Q Γ)`, valid in every
context `Γ` and enabling Lean's Gröbner ring solver without assuming consistency. -/
instance instNoNatZeroDivisorsGroth : Lean.Grind.NoNatZeroDivisors (Groth (Q Γ)) where
  no_nat_zero_divisors := fun {k a b} hk h =>
    groth_nat_cancel hk (by simpa only [nsmul_eq_mul] using h)

/-- Cancellation of a positive natural factor in a strict inequality `lt`. -/
theorem mul_cancel_lt {c a b : PTm n}
    (h : Γ ⊢[PRAAx] lt (c * a) (c * b)) : Γ ⊢[PRAAx] lt a b :=
  .orE (lt_or_le a b) Prf.hyp0
    (le_lt_absurd _ (Common.mul_le_mul (le_refl c) Prf.hyp0) h.wk)

/-- Every positive integer literal `k ≥ 1` is nonzero. -/
theorem zt_ne_zero_of_natLit {k : ℕ} (hk : 1 ≤ k) :
    Γ ⊢[PRAAx] neg (ZT.eq (ZT.natLit k) (ZT.natLit 0)) :=
  zt_ofNat_nonzero (OrderTactics.one_le_num hk)

/-- An integer term `≥ 1` is nonzero. -/
theorem zt_ne_zero_of_one_le {r : ZT n} (hr : Γ ⊢[PRAAx] zle (ZT.natLit 1) r) :
    Γ ⊢[PRAAx] neg (ZT.eq r (ZT.natLit 0)) := by
  refine .impI (false_of_comb (zsl hr.wk) ?_ (nn_zsl _) _)
  have e := ZT.toZ_eq (Prf.hyp0 : (ZT.eq r (ZT.natLit 0) :: Γ) ⊢[PRAAx] _)
  simp only [zsl_def, ZT.toZ_natLit, Nat.cast_zero, Nat.cast_one] at e ⊢
  linear_combination e

/-- An integer term `≤ -1` is nonzero. -/
theorem zt_ne_zero_of_le_neg_one {r : ZT n} (hr : Γ ⊢[PRAAx] zle r (-ZT.natLit 1)) :
    Γ ⊢[PRAAx] neg (ZT.eq r (ZT.natLit 0)) := by
  refine .impI (false_of_comb (zsl hr.wk) ?_ (nn_zsl _) _)
  have e := ZT.toZ_eq (Prf.hyp0 : (ZT.eq r (ZT.natLit 0) :: Γ) ⊢[PRAAx] _)
  simp only [zsl_def, ZT.toZ_neg, ZT.toZ_natLit, Nat.cast_zero, Nat.cast_one] at e ⊢
  linear_combination -e

/-- `X ≠ Y` implies `X - Y ≠ 0`. -/
theorem zt_ne_zero_sub_of_ne {X Y : ZT n} (hXY : Γ ⊢[PRAAx] neg (ZT.eq X Y)) :
    Γ ⊢[PRAAx] neg (ZT.eq (X - Y) (ZT.natLit 0)) := by
  refine .impI (.impE hXY.wk ?_)
  ipra_lc ZT.toZ_eq (Prf.hyp0 : (ZT.eq (X - Y) (ZT.natLit 0) :: Γ) ⊢[PRAAx] _)

/-- `0 ≠ r` implies `r ≠ 0`. -/
theorem zt_ne_zero_symm {r : ZT n} (hr : Γ ⊢[PRAAx] neg (ZT.eq (ZT.natLit 0) r)) :
    Γ ⊢[PRAAx] neg (ZT.eq r (ZT.natLit 0)) := by
  refine .impI (.impE hr.wk ?_)
  ipra_lc -ZT.toZ_eq (Prf.hyp0 : (ZT.eq r (ZT.natLit 0) :: Γ) ⊢[PRAAx] _)

/-- `Y ≠ X` implies `X - Y ≠ 0`. -/
theorem zt_ne_zero_sub_of_ne_symm {X Y : ZT n} (hYX : Γ ⊢[PRAAx] neg (ZT.eq Y X)) :
    Γ ⊢[PRAAx] neg (ZT.eq (X - Y) (ZT.natLit 0)) := by
  refine .impI (.impE hYX.wk ?_)
  ipra_lc -ZT.toZ_eq (Prf.hyp0 : (ZT.eq (X - Y) (ZT.natLit 0) :: Γ) ⊢[PRAAx] _)

/-- `r ≠ 0` implies `-r ≠ 0`. -/
theorem zt_ne_zero_neg {r : ZT n} (hr : Γ ⊢[PRAAx] neg (ZT.eq r (ZT.natLit 0))) :
    Γ ⊢[PRAAx] neg (ZT.eq (-r) (ZT.natLit 0)) := by
  refine .impI (.impE hr.wk ?_)
  ipra_lc -ZT.toZ_eq (Prf.hyp0 : (ZT.eq (-r) (ZT.natLit 0) :: Γ) ⊢[PRAAx] _)

/-- `r ≠ 0` and `s ≠ 0` imply `r * s ≠ 0`. -/
theorem zt_ne_zero_mul {r s : ZT n}
    (hr : Γ ⊢[PRAAx] neg (ZT.eq r (ZT.natLit 0)))
    (hs : Γ ⊢[PRAAx] neg (ZT.eq s (ZT.natLit 0))) :
    Γ ⊢[PRAAx] neg (ZT.eq (r * s) (ZT.natLit 0)) :=
  .impI (.impE hs.wk (zt_mul_cancel_left hr.wk Prf.hyp0))

/-- `1 ≤ |r|` (expressed via `monus`) implies `r ≠ 0`. -/
theorem zt_ne_zero_of_abs_ge_one {r : ZT n}
    (hr : Γ ⊢[PRAAx] le one (monus r.pos r.neg + monus r.neg r.pos)) :
    Γ ⊢[PRAAx] neg (ZT.eq r (ZT.natLit 0)) := by
  refine .impI ?_
  have hpn : (ZT.eq r (ZT.natLit 0) :: Γ) ⊢[PRAAx] r.pos ≐ r.neg := by
    have e := ZT.toZ_eq (Prf.hyp0 : (ZT.eq r (ZT.natLit 0) :: Γ) ⊢[PRAAx] _)
    apply deriveNat
    rw [toZ_def, ZT.toZ_natLit, Nat.cast_zero] at e
    linear_combination e
  have h1 : (ZT.eq r (ZT.natLit 0) :: Γ) ⊢[PRAAx] monus r.pos r.neg ≐ zero :=
    le_congr (.eqRefl _) hpn (le_refl r.pos)
  have h2 : (ZT.eq r (ZT.natLit 0) :: Γ) ⊢[PRAAx] monus r.neg r.pos ≐ zero :=
    le_congr (.eqRefl _) hpn.eqSymm (le_refl r.neg)
  refine false_of_comb (sl hr.wk) ?_ (nn_sl _) _
  have e1 := natEq h1; have e2 := natEq h2
  simp only [Q.mk_zero, map_zero] at e1 e2
  simp only [sl_def, Q.mk_add, Q.mk_one, map_add, map_one]
  linear_combination e1 + e2

/-- Cancel a positive natural factor in an integer inequality `zle`. -/
theorem zt_mul_le_cancel_nat_left {d : PTm n} {x y : ZT n} (hd : Γ ⊢[PRAAx] le one d)
    (h : Γ ⊢[PRAAx] zle (ZT.ofNat d * x) (ZT.ofNat d * y)) : Γ ⊢[PRAAx] zle x y := by
  refine Common.mul_cancel_le hd (le_of_comb (zsl h) ?_ (nn_zsl h))
  simp only [zsl_def, ZT.toZ_mul, ZT.toZ_ofNat]
  simp only [toZ_def, Q.mk_add, Q.mk_mul, map_add, map_mul]
  ring

/-- Cancel an integer factor `r ≥ 1` in an integer inequality `zle`. -/
theorem zt_mul_le_cancel_pos_left {r x y : ZT n} (hr : Γ ⊢[PRAAx] zle (ZT.natLit 1) r)
    (h : Γ ⊢[PRAAx] zle (r * x) (r * y)) : Γ ⊢[PRAAx] zle x y := by
  have hpos : Γ ⊢[PRAAx] le (r.neg + one) r.pos := by
    refine le_of_comb (zsl hr) ?_ (nn_zsl hr)
    simp only [zsl_def, ZT.toZ_natLit, Nat.cast_one]
    simp only [toZ_def, Q.mk_add, Q.mk_one, map_add, map_one]
    ring
  let d : PTm n := monus r.pos r.neg
  have hrd : Γ ⊢[PRAAx] r.pos ≐ r.neg + d :=
    eq_add_of_le (le_trans (le_add_right r.neg one) hpos)
  have hd1 : Γ ⊢[PRAAx] le one d := by
    refine le_of_comb (sl hpos) ?_ (nn_sl hpos)
    have e := natEq hrd
    simp only [sl_def, Q.mk_add, Q.mk_one, map_add, map_one] at e ⊢
    linear_combination -e
  have hd_le : Γ ⊢[PRAAx] zle (ZT.ofNat d * x) (ZT.ofNat d * y) := by
    refine zle_of_comb (zsl h) ?_ (nn_zsl h)
    have e := natEq hrd
    simp only [zsl_def, ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_add, map_add] at e ⊢
    rw [toZ_def (u := r)]
    linear_combination -(ZT.toZ Γ y - ZT.toZ Γ x) * e
  exact zt_mul_le_cancel_nat_left hd1 hd_le

end KernelHelpers

/-! ## MetaM Infrastructure: Pattern Matchers, Context Weakening, and Solvers -/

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
  mkAppOptM ``Nat.le_of_ble_eq_true
    #[some (mkNatLit 1), some (mkNatLit k), some (← mkEqRefl (mkConst ``Bool.true))]

private def matchZtEq? (φ : Expr) : Option (Expr × Expr) :=
  if φ.isAppOfArity ``LeanProofs.IPRA.ZT.eq 3 then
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

private def matchFmAnd? (φ : Expr) : Option (Expr × Expr) :=
  if φ.isAppOfArity ``LeanProofs.ConciseIPRA.Fm.and 4 then
    let a := φ.getAppArgs
    some (a[2]!, a[3]!)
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

private def matchNeg? (φ : Expr) : Option Expr :=
  if φ.isAppOfArity ``LeanProofs.IPRA.neg 2 then
    some φ.getAppArgs[1]!
  else if φ.isAppOfArity ``LeanProofs.ConciseIPRA.Fm.imp 4 then
    let a := φ.getAppArgs
    if a[3]!.isAppOfArity ``LeanProofs.ConciseIPRA.Fm.bot 2 then some a[2]! else none
  else
    none

private def matchZTOfNat? (e : Expr) : Option Expr :=
  if e.isAppOfArity ``LeanProofs.IPRA.ZT.ofNat 2 then
    some e.getAppArgs[1]!
  else
    none

private def matchZTNatLit? (e : Expr) : Option Nat :=
  if e.isAppOfArity ``LeanProofs.IPRA.ZT.natLit 2 then
    natLitOf? e.getAppArgs[1]!
  else
    none

private def matchZTMul? (e : Expr) : Option (Expr × Expr) :=
  if e.isAppOfArity ``HMul.hMul 6 then
    let a := e.getAppArgs
    some (a[4]!, a[5]!)
  else if e.isAppOfArity ``Mul.mul 4 then
    let a := e.getAppArgs
    some (a[2]!, a[3]!)
  else
    none

private def matchZTNeg? (e : Expr) : Option Expr :=
  if e.isAppOfArity ``Neg.neg 3 then
    some e.getAppArgs[2]!
  else
    none

private def matchZTSub? (e : Expr) : Option (Expr × Expr) :=
  if e.isAppOfArity ``HSub.hSub 6 then
    let a := e.getAppArgs
    some (a[4]!, a[5]!)
  else if e.isAppOfArity ``Sub.sub 4 then
    let a := e.getAppArgs
    some (a[2]!, a[3]!)
  else
    none

private def exprMentionsConst (e : Expr) (nm : Name) : Bool :=
  (e.find? (·.isConstOf nm)).isSome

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

private def parseGrothTy? (ty : Expr) : MetaM (Option (Expr × Expr)) := do
  let tyW ← instantiateMVars (← whnfR ty)
  if tyW.isAppOfArity ``LeanProofs.IPRA.Groth 3 then
    let qW ← instantiateMVars (← whnfR tyW.getAppArgs[0]!)
    if qW.isAppOfArity ``LeanProofs.IPRA.Q 2 then
      let qa := qW.getAppArgs
      return some (qa[0]!, qa[1]!)
  return none

private def peelListCons? (Γ : Expr) : MetaM (Option (Expr × Expr)) := do
  let ΓW ← instantiateMVars (← whnfR Γ)
  if ΓW.isAppOfArity ``List.cons 3 then
    let a := ΓW.getAppArgs
    return some (a[1]!, a[2]!)
  return none

/-- Harvest leading hypotheses `(pfᵢ : Γ ⊢[PRAAx] ψᵢ, whnfR ψᵢ)` from a concrete sequent
context `Γ = ψ₀ :: ψ₁ :: ...` using `Prf.hyp0` and `Prf.wk`. -/
private def harvestSeqHyps (n Γ : Expr) (maxDepth : Nat := 8) :
    MetaM (Array (Expr × Expr)) := do
  let mut out : Array (Expr × Expr) := #[]
  let mut curΓ := Γ
  let mut wrappers : Array Expr := #[]
  for _ in [:maxDepth] do
    let some (psi, tail) ← peelListCons? curΓ | break
    let mut pf ← mkAppOptM ``LeanProofs.ConciseIPRA.Prf.hyp0
      #[none, none, some (mkConst ``LeanProofs.ConciseIPRA.PRAAx), some n, some tail, some psi]
    for w in wrappers.reverse do
      pf ← mkAppOptM ``LeanProofs.ConciseIPRA.Prf.wk
        #[none, none, none, none, none, none, some w, some pf]
    out := out.push (pf, ← instantiateMVars (← whnfR psi))
    wrappers := wrappers.push psi
    curΓ := tail
  return out

private def extractFormulaFromPrf (prfH : Expr) : MetaM Expr := do
  let prfTy ← instantiateMVars (← whnfR (← inferType prfH))
  let φS := prfTy.getAppArgs[5]!
  let φSW ← instantiateMVars (← whnfR φS)
  if φSW.getAppFn.constName? == some ``LeanProofs.ConciseIPRA.Fm.shift then
    if let some u ← Meta.unfoldDefinition? φSW then
      return ← instantiateMVars (← whnfR u)
  return φSW

private def shiftPrfClean (h φ : Expr) : MetaM Expr := do
  let φW ← instantiateMVars (← whnfR φ)
  if (matchFmEq? φW).isSome then
    return ← mkAppM ``LeanProofs.IPRA.Order.shift_eq #[h]
  if let some (a, _) := matchLe? φW then
    let aW ← instantiateMVars (← whnfR a)
    let isSuccZero :=
      aW.isAppOfArity ``LeanProofs.IPRA.one 1 ||
      (aW.isAppOfArity ``LeanProofs.ConciseIPRA.PTm.succ 2 &&
       aW.getAppArgs[1]!.isAppOfArity ``LeanProofs.ConciseIPRA.PTm.zero 1)
    if isSuccZero then
      try return ← mkAppM ``LeanProofs.IPRA.Order.shift_one_le #[h]
      catch _ => pure ()
    return ← mkAppM ``LeanProofs.IPRA.Order.shift_le #[h]
  if (matchLt? φW).isSome then
    return ← mkAppM ``LeanProofs.IPRA.Order.shift_lt #[h]
  mkAppM ``LeanProofs.ConciseIPRA.Prf.shift #[h]

/-- Try matching `h : Prf PRAAx n' Γ' φ` to `(nTarget, ΓTarget)` via `0..maxDepth` prefix
weakening steps (`Prf.wk`), `[]` subset weakening (`Prf.weaken`), or single `Fm.shift` mapping
(`Prf.shift`), returning `(weakenedH, whnfR φ)` on match. -/
private def weakenPrfTo? (h nTarget ΓTarget : Expr) (allowAssign : Bool := false)
    (maxDepth : Nat := 8) (allowNilAndShift : Bool := true) :
    MetaM (Option (Expr × Expr)) := do
  let ty ← instantiateMVars (← whnfR (← inferType h))
  let some (ax', n', Γ', φ) := (match ty.getAppFn.constName?, ty.getAppArgs with
    | some ``LeanProofs.ConciseIPRA.Prf, #[_, _, ax', n', Γ', φ] => some (ax', n', Γ', φ)
    | _, _ => none) | return none
  let checkEq (a b : Expr) : MetaM Bool := do
    if allowAssign then
      let mctx ← getMCtx
      if ← isDefEq a b then return true
      setMCtx mctx
      return false
    else
      withNewMCtxDepth (isDefEq a b)
  let mctxSame ← getMCtx
  try
    if (← checkEq ax' (mkConst ``LeanProofs.ConciseIPRA.PRAAx)) && (← checkEq n' nTarget) then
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
        return some (curH, ← instantiateMVars (← whnfR φ))
      if allowNilAndShift then
        let Γ'W ← instantiateMVars (← whnfR Γ')
        if Γ'W.isAppOfArity ``List.nil 1 then
          let sub ← mkAppM ``List.nil_subset #[ΓTarget]
          let curH ← mkAppM ``LeanProofs.ConciseIPRA.Prf.weaken #[h, sub]
          return some (curH, ← instantiateMVars (← whnfR φ))
  catch _ => pure ()
  setMCtx mctxSame
  if allowNilAndShift then
    let mctxShift ← getMCtx
    try
      let nSucc ← mkAppM ``Nat.succ #[n']
      if (← checkEq ax' (mkConst ``LeanProofs.ConciseIPRA.PRAAx)) && (← checkEq nSucc nTarget) then
        let peelShiftMap? (e : Expr) : MetaM (Option Expr) := do
          let eInst ← instantiateMVars e
          let eMap ← if eInst.isAppOfArity ``List.map 4 then pure eInst else whnfR eInst
          if eMap.isAppOfArity ``List.map 4 then
            let args := eMap.getAppArgs
            let shiftFn ← mkAppOptM ``LeanProofs.ConciseIPRA.Fm.shift
              #[some (mkConst ``LeanProofs.ConciseIPRA.PTm), none, some n']
            if ← withNewMCtxDepth (isDefEq args[2]! shiftFn) then
              return some args[3]!
          return none
        let mut curΓ := ΓTarget
        let mut psis? : Option (Array Expr) := none
        let mut peeled : Array Expr := #[]
        for _ in [:maxDepth + 1] do
          if let some ΓBase ← peelShiftMap? curΓ then
            if ← checkEq Γ' ΓBase then
              psis? := some peeled
              break
          let some (psi, tail) ← peelListCons? curΓ | break
          peeled := peeled.push psi
          curΓ := tail
        if let some psis := psis? then
          let mut curH ← shiftPrfClean h φ
          for psi in psis.reverse do
            curH ← mkAppOptM ``LeanProofs.ConciseIPRA.Prf.wk
              #[none, none, none, none, none, none, some psi, some curH]
          return some (curH, ← extractFormulaFromPrf curH)
        let Γ'W ← instantiateMVars (← whnfR Γ')
        if Γ'W.isAppOfArity ``List.nil 1 then
          let hShift ← shiftPrfClean h φ
          let sub ← mkAppM ``List.nil_subset #[ΓTarget]
          let curH ← mkAppM ``LeanProofs.ConciseIPRA.Prf.weaken #[hShift, sub]
          return some (curH, ← extractFormulaFromPrf curH)
    catch _ => pure ()
    setMCtx mctxShift
  return none

private def isProtectedAlgHead (fn : Name) : Bool :=
  fn == ``LeanProofs.IPRA.ZT.eq ||
  fn == ``LeanProofs.ConciseIPRA.Fm.eq ||
  fn == ``LeanProofs.ConciseIPRA.Fm.and ||
  fn == ``LeanProofs.IPRA.le ||
  fn == ``LeanProofs.IPRA.lt ||
  fn == ``LeanProofs.IPRA.zle ||
  fn == ``LeanProofs.IPRA.neg ||
  fn == ``LeanProofs.ConciseIPRA.Fm.imp ||
  fn == ``LeanProofs.ConciseIPRA.Fm.all ||
  fn == ``LeanProofs.ConciseIPRA.Fm.ex ||
  fn == ``LeanProofs.ConciseIPRA.Fm.or

private def isAlgFormulaHead (φ : Expr) : Bool :=
  (matchZtEq? φ).isSome || (matchFmEq? φ).isSome || (matchFmAnd? φ).isSome

private partial def unfoldToAlgHead? (φ : Expr) (fuel : Nat := 4) : MetaM (Option Expr) := do
  let mut cur ← instantiateMVars (← whnfR φ)
  if isAlgFormulaHead cur then return some cur
  for _ in [:fuel] do
    let some fn := cur.getAppFn.constName? | return none
    if isProtectedAlgHead fn then return none
    let some nxt ← Meta.unfoldDefinition? cur | return none
    cur ← instantiateMVars (← whnfR nxt)
    if isAlgFormulaHead cur then return some cur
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

/-! ## `ipra_alg`: Automated Algebraic & Gröbner Equation Prover -/

private def isEqInRing? (ringTy h : Expr) (allowAssign : Bool := false) : MetaM Bool := do
  let hTy ← instantiateMVars (← whnfR (← inferType h))
  if hTy.isAppOfArity ``Eq 3 then
    let rTy := hTy.getAppArgs[0]!
    if allowAssign then
      let mctx ← getMCtx
      if ← isDefEq rTy ringTy then return true
      setMCtx mctx
      return false
    else
      withNewMCtxDepth (isDefEq rTy ringTy)
  else
    return false

private partial def unpackCandidateEqs (ringTy : Expr) (grothCtx? : Option (Expr × Expr))
    (explicit goalMentionsMonus : Bool) (h : Expr) (depth : Nat := 4) :
    MetaM (Array Expr) := do
  let hTy ← instantiateMVars (← whnfR (← inferType h))
  if ← isEqInRing? ringTy h explicit then
    return #[h]
  if depth == 0 then
    return #[]
  if hTy.isAppOfArity ``And 2 then
    let e1 ← unpackCandidateEqs ringTy grothCtx? explicit goalMentionsMonus
      (← mkAppM ``And.left #[h]) (depth - 1)
    let e2 ← unpackCandidateEqs ringTy grothCtx? explicit goalMentionsMonus
      (← mkAppM ``And.right #[h]) (depth - 1)
    return e1 ++ e2
  let some (n, Γ) := grothCtx? | return #[]
  let some (hW, φ0) ← weakenPrfTo? h n Γ explicit | return #[]
  let mut φ := φ0
  if (matchZtEq? φ).isNone && (matchFmEq? φ).isNone && (matchFmAnd? φ).isNone &&
     (matchZle? φ).isNone && (matchLe? φ).isNone && (matchLt? φ).isNone then
    if explicit then
      if let some φ' ← unfoldToAlgHead? φ then
        φ := φ'
  if (matchZtEq? φ).isSome then
    return #[← mkAppM ``LeanProofs.IPRA.ZT.toZ_eq #[hW]]
  if (matchFmEq? φ).isSome then
    return #[← mkAppM ``LeanProofs.IPRA.natEq #[hW]]
  if (matchFmAnd? φ).isSome then
    let e1 ← unpackCandidateEqs ringTy grothCtx? explicit goalMentionsMonus
      (← mkAppM ``LeanProofs.ConciseIPRA.Prf.andE₁ #[hW]) (depth - 1)
    let e2 ← unpackCandidateEqs ringTy grothCtx? explicit goalMentionsMonus
      (← mkAppM ``LeanProofs.ConciseIPRA.Prf.andE₂ #[hW]) (depth - 1)
    return e1 ++ e2
  if (explicit || goalMentionsMonus) && (matchLe? φ).isSome then
    let eqZero ← mkAppM ``LeanProofs.IPRA.natEq #[hW]
    let eqAdd ← mkAppM ``LeanProofs.IPRA.natEq #[← mkAppM ``LeanProofs.IPRA.eq_add_of_le #[hW]]
    return #[eqZero, eqAdd]
  if (explicit || goalMentionsMonus) && (matchLt? φ).isSome then
    let eq1 ← mkAppM ``LeanProofs.IPRA.natEq #[← mkAppM ``LeanProofs.IPRA.eq_add_of_le #[hW]]
    let leW ← mkAppM ``LeanProofs.IPRA.le_of_lt #[hW]
    let eq2 ← mkAppM ``LeanProofs.IPRA.natEq #[← mkAppM ``LeanProofs.IPRA.eq_add_of_le #[leW]]
    return #[eq1, eq2]
  return #[]

private def harvestAlgEqs (ringTy : Expr) (grothCtx? : Option (Expr × Expr))
    (goalMentionsMonus : Bool) (withTerms? : Option (Array Term))
    (strictWith : Bool := true) (includeCtx : Bool := true) : TacticM (Array Expr) := do
  let mut out : Array Expr := #[]
  if let some terms := withTerms? then
    for tStx in terms do
      let h ← elabTerm tStx none
      let eqs ← unpackCandidateEqs ringTy grothCtx? true goalMentionsMonus h
      if eqs.isEmpty && strictWith then
        throwError "ipra_alg: hypothesis `{tStx}` is not an equality or object-language equation derivation in `{ringTy}`"
      for eq in eqs do
        out := out.push eq
    if !includeCtx && strictWith then
      return out
  if let some (n, Γ) := grothCtx? then
    for (seqH, _) in ← harvestSeqHyps n Γ do
      let eqs ← unpackCandidateEqs ringTy grothCtx? false goalMentionsMonus seqH
      for eq in eqs do
        out := out.push eq
  let lctx ← getLCtx
  for ldecl in lctx do
    if !ldecl.isImplementationDetail && !ldecl.binderInfo.isInstImplicit then
      let eqs ← unpackCandidateEqs ringTy grothCtx? false goalMentionsMonus ldecl.toExpr
      for eq in eqs do
        out := out.push eq
  return out

private def assertFreshAlgEqs (eqExprs : Array Expr) : TacticM (Array Name) := do
  let mut eqNames : Array Name := #[]
  let mut g ← getMainGoal
  let mut counter : Nat := 0
  for e in eqExprs do
    let lctx ← g.withContext getLCtx
    let mut name := Name.mkSimple s!"_alg_eq_{counter}"
    counter := counter + 1
    while (lctx.findFromUserName? name).isSome || eqNames.contains name do
      name := Name.mkSimple s!"_alg_eq_{counter}"
      counter := counter + 1
    let ty ← g.withContext (inferType e)
    let g1 ← g.assert name ty e
    let (_, g2) ← g1.intro1P
    eqNames := eqNames.push name
    g := g2
  setGoals [g]
  return eqNames

private def eqIdentsOf (eqNames : Array Name) : TacticM (Array Ident) := do
  if (← getGoals).isEmpty then return #[]
  let g ← getMainGoal
  g.withContext do
    let lctx ← getLCtx
    let mut idents : Array Ident := #[]
    for nm in eqNames do
      if (lctx.findFromUserName? nm).isSome then
        idents := idents.push (mkIdent nm)
    return idents

private def normShiftIfPresent (eqNames : Array Name) : TacticM Unit := do
  if (← getGoals).isEmpty then return
  let g ← getMainGoal
  let anyShift ← g.withContext do
    let tgt ← instantiateMVars (← g.getType)
    if exprMentionsConst tgt ``LeanProofs.ConciseIPRA.Syn.shift ||
       exprMentionsConst tgt ``LeanProofs.ConciseIPRA.Fm.shift then
      return true
    let lctx ← getLCtx
    for nm in eqNames do
      if let some decl := lctx.findFromUserName? nm then
        let dt ← instantiateMVars decl.type
        if exprMentionsConst dt ``LeanProofs.ConciseIPRA.Syn.shift ||
           exprMentionsConst dt ``LeanProofs.ConciseIPRA.Fm.shift then
          return true
    return false
  unless anyShift do return
  let eqIds ← eqIdentsOf eqNames
  withOptions (fun o => o.setBool `linter.unusedSimpArgs false) do
    if eqIds.isEmpty then
      try
        evalTactic (← `(tactic| simp only [
          LeanProofs.ConciseIPRA.Syn.shift, LeanProofs.ConciseIPRA.Fm.shift,
          LeanProofs.IPRA.PTm.subst_add, LeanProofs.IPRA.PTm.subst_mul,
          LeanProofs.IPRA.PTm.subst_num, LeanProofs.IPRA.PTm.subst_monus,
          LeanProofs.IPRA.PTm.subst_pred, LeanProofs.ConciseIPRA.PTm.subst_succ,
          LeanProofs.ConciseIPRA.PTm.subst_zero]))
      catch _ => pure ()
    else
      try
        evalTactic (← `(tactic| simp only [
          LeanProofs.ConciseIPRA.Syn.shift, LeanProofs.ConciseIPRA.Fm.shift,
          LeanProofs.IPRA.PTm.subst_add, LeanProofs.IPRA.PTm.subst_mul,
          LeanProofs.IPRA.PTm.subst_num, LeanProofs.IPRA.PTm.subst_monus,
          LeanProofs.IPRA.PTm.subst_pred, LeanProofs.ConciseIPRA.PTm.subst_succ,
          LeanProofs.ConciseIPRA.PTm.subst_zero] at $eqIds* ⊢))
      catch _ => pure ()

private def normAlgGoalAndEqs (isGroth : Bool) (eqNames : Array Name)
    (extraLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) (doPushCast : Bool) :
    TacticM Unit := do
  if (← getGoals).isEmpty then return
  normShiftIfPresent eqNames
  let eqIds ← eqIdentsOf eqNames
  withOptions (fun o => o.setBool `linter.unusedSimpArgs false) do
    if isGroth then
      if eqIds.isEmpty then
        try
          evalTactic (← `(tactic| simp only [
            ipra_defs,
            LeanProofs.IPRA.zsl_def, LeanProofs.IPRA.sl_def,
            LeanProofs.IPRA.Q.mk_add, LeanProofs.IPRA.Q.mk_mul, LeanProofs.IPRA.Q.mk_succ,
            LeanProofs.IPRA.Q.mk_zero, LeanProofs.IPRA.Q.mk_one, LeanProofs.IPRA.Q.mk_num,
            map_add, map_mul, map_one, map_zero, map_natCast, map_ofNat,
            LeanProofs.IPRA.ZT.toZ_add, LeanProofs.IPRA.ZT.toZ_mul, LeanProofs.IPRA.ZT.toZ_neg,
            LeanProofs.IPRA.ZT.toZ_sub, LeanProofs.IPRA.ZT.toZ_sq, LeanProofs.IPRA.ZT.toZ_ofNat,
            LeanProofs.IPRA.ZT.toZ_natLit, LeanProofs.IPRA.ZT.toZ_var2, LeanProofs.IPRA.ZT.toZ_sumFin,
            LeanProofs.IPRA.ZT.toZ_signPow,
            Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one,
            $extraLs,*]))
        catch _ => pure ()
      else
        try
          evalTactic (← `(tactic| simp only [
            ipra_defs,
            LeanProofs.IPRA.zsl_def, LeanProofs.IPRA.sl_def,
            LeanProofs.IPRA.Q.mk_add, LeanProofs.IPRA.Q.mk_mul, LeanProofs.IPRA.Q.mk_succ,
            LeanProofs.IPRA.Q.mk_zero, LeanProofs.IPRA.Q.mk_one, LeanProofs.IPRA.Q.mk_num,
            map_add, map_mul, map_one, map_zero, map_natCast, map_ofNat,
            LeanProofs.IPRA.ZT.toZ_add, LeanProofs.IPRA.ZT.toZ_mul, LeanProofs.IPRA.ZT.toZ_neg,
            LeanProofs.IPRA.ZT.toZ_sub, LeanProofs.IPRA.ZT.toZ_sq, LeanProofs.IPRA.ZT.toZ_ofNat,
            LeanProofs.IPRA.ZT.toZ_natLit, LeanProofs.IPRA.ZT.toZ_var2, LeanProofs.IPRA.ZT.toZ_sumFin,
            LeanProofs.IPRA.ZT.toZ_signPow,
            Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one,
            $extraLs,*] at $eqIds* ⊢))
        catch _ => pure ()
    else if !extraLs.isEmpty then
      if eqIds.isEmpty then
        try evalTactic (← `(tactic| simp only [$extraLs,*])) catch _ => pure ()
      else
        try evalTactic (← `(tactic| simp only [$extraLs,*] at $eqIds* ⊢)) catch _ => pure ()
    if (← getGoals).isEmpty then return
    if doPushCast then
      let eqIds' ← eqIdentsOf eqNames
      if eqIds'.isEmpty then
        try evalTactic (← `(tactic| push_cast)) catch _ => pure ()
      else
        try evalTactic (← `(tactic| push_cast at $eqIds'* ⊢)) catch _ => pure ()

private def normSumLinearity (eqNames : Array Name) : TacticM Bool := do
  if (← getGoals).isEmpty then return false
  let g ← getMainGoal
  let anySum ← g.withContext do
    let tgt ← instantiateMVars (← g.getType)
    if exprMentionsConst tgt ``Finset.sum then
      return true
    let lctx ← getLCtx
    for nm in eqNames do
      if let some decl := lctx.findFromUserName? nm then
        if exprMentionsConst (← instantiateMVars decl.type) ``Finset.sum then
          return true
    return false
  unless anySum do return false
  let eqIds ← eqIdentsOf eqNames
  withOptions (fun o => o.setBool `linter.unusedSimpArgs false) do
    if eqIds.isEmpty then
      try
        evalTactic (← `(tactic| simp only [
          mul_add, add_mul, mul_sub, sub_mul,
          Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_neg_distrib, Finset.sum_const_zero,
          _root_.mul_assoc, mul_left_comm, _root_.mul_comm,
          ← Finset.mul_sum, ← Finset.sum_mul]))
      catch _ => pure ()
    else
      try
        evalTactic (← `(tactic| simp only [
          mul_add, add_mul, mul_sub, sub_mul,
          Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_neg_distrib, Finset.sum_const_zero,
          _root_.mul_assoc, mul_left_comm, _root_.mul_comm,
          ← Finset.mul_sum, ← Finset.sum_mul] at $eqIds* ⊢))
      catch _ => pure ()
  return true

private def normToZDefAt (eqNames : Array Name) : TacticM Bool := do
  if (← getGoals).isEmpty then return true
  let g ← getMainGoal
  let anyToZ ← g.withContext do
    let tgt ← instantiateMVars (← g.getType)
    if exprMentionsConst tgt ``LeanProofs.IPRA.ZT.toZ then
      return true
    let lctx ← getLCtx
    for nm in eqNames do
      if let some decl := lctx.findFromUserName? nm then
        if exprMentionsConst (← instantiateMVars decl.type) ``LeanProofs.IPRA.ZT.toZ then
          return true
    return false
  unless anyToZ do return false
  let eqIds ← eqIdentsOf eqNames
  withOptions (fun o => o.setBool `linter.unusedSimpArgs false) do
    if eqIds.isEmpty then
      try
        evalTactic (← `(tactic| simp only [
          LeanProofs.IPRA.toZ_def,
          LeanProofs.IPRA.Q.mk_add, LeanProofs.IPRA.Q.mk_mul, LeanProofs.IPRA.Q.mk_succ,
          LeanProofs.IPRA.Q.mk_zero, LeanProofs.IPRA.Q.mk_one, LeanProofs.IPRA.Q.mk_num,
          map_add, map_mul, map_one, map_zero, map_natCast, map_ofNat]))
      catch _ => pure ()
    else
      try
        evalTactic (← `(tactic| simp only [
          LeanProofs.IPRA.toZ_def,
          LeanProofs.IPRA.Q.mk_add, LeanProofs.IPRA.Q.mk_mul, LeanProofs.IPRA.Q.mk_succ,
          LeanProofs.IPRA.Q.mk_zero, LeanProofs.IPRA.Q.mk_one, LeanProofs.IPRA.Q.mk_num,
          map_add, map_mul, map_one, map_zero, map_natCast, map_ofNat] at $eqIds* ⊢))
      catch _ => pure ()
  return true

private def tryCloseCleanGrind (eqNames : Array Name) : TacticM Bool := do
  if (← getGoals).isEmpty then return true
  if eqNames.isEmpty then
    try
      evalTactic (← `(tactic| with_reducible rfl))
      if (← getGoals).isEmpty then return true
    catch _ => pure ()
  try
    evalTactic (← `(tactic| rfl))
    if (← getGoals).isEmpty then return true
  catch _ => pure ()
  try
    evalTactic (← `(tactic| ring1))
    if (← getGoals).isEmpty then return true
  catch _ => pure ()
  let st ← saveState
  try
    let g ← getMainGoal
    let clearIds ← g.withContext do
      let lctx ← getLCtx
      let mut ids : Array FVarId := #[]
      for ldecl in lctx do
        if !ldecl.isImplementationDetail && !ldecl.binderInfo.isInstImplicit &&
           !eqNames.contains ldecl.userName then
          if (← isProp ldecl.type) && (← isClass? ldecl.type).isNone then
            ids := ids.push ldecl.fvarId
      return ids
    let gClean ← g.tryClearMany clearIds
    setGoals [gClean]
    evalTactic (← `(tactic|
      grind (ematch := 0) (splits := 0) (linarith := false) (lia := false)
        (order := false) (ac := false) (ringSteps := 20000)))
    if (← getGoals).isEmpty then
      return true
  catch _ => pure ()
  restoreState st
  return false

private def solveRingEqGoal (withTerms? : Option (Array Term))
    (simpLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma))
    (strictWith : Bool := true) (includeCtx : Bool := true) :
    TacticM Unit := do
  let stInit ← saveState
  let g0 ← getMainGoal
  let (ringTy, grothCtx?, mentionsMonus) ← g0.withContext do
    let ty ← instantiateMVars (← whnfR (← g0.getType))
    unless ty.isAppOfArity ``Eq 3 do
      throwError "ipra_alg: expected ring equality goal, got `{ty}`"
    let rTy := ty.getAppArgs[0]!
    let gCtx? ← parseGrothTy? rTy
    return (rTy, gCtx?, exprMentionsConst ty ``LeanProofs.IPRA.PTm.monus)
  let eqExprs ← g0.withContext
    (harvestAlgEqs ringTy grothCtx? mentionsMonus withTerms? strictWith includeCtx)
  let eqNames ← assertFreshAlgEqs eqExprs
  let isGroth := grothCtx?.isSome
  -- Stage 1: ipra_norm + extra simp lemmas + rfl / ring1 / Gröbner grind
  normAlgGoalAndEqs isGroth eqNames simpLs false
  if ← tryCloseCleanGrind eqNames then
    return
  -- Stage 1.5: guarded Finset.sum linearity normalization
  if ← normSumLinearity eqNames then
    if ← tryCloseCleanGrind eqNames then
      return
  -- Stage 2: push_cast fallback
  normAlgGoalAndEqs false eqNames #[] true
  if ← tryCloseCleanGrind eqNames then
    return
  -- Stage 3: ZT.toZ -> toZ_def bridge (after ZT.toZ_add/mul have expanded)
  if isGroth then
    if ← normToZDefAt eqNames then
      if ← tryCloseCleanGrind eqNames then
        return
  restoreState stInit
  throwError "ipra_alg: could not close algebraic goal `{← g0.getType}`"

private partial def runAlgGoal (withTerms? : Option (Array Term))
    (simpLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) (depth : Nat := 6)
    (strictWith : Bool := true) (includeCtx : Bool := true) : TacticM Unit := do
  if depth == 0 then
    throwError "ipra_alg: conjunction splitting depth exceeded"
  let goal ← getMainGoal
  let ty ← goal.withContext do instantiateMVars (← whnfR (← goal.getType))
  if ty.isAppOfArity ``And 2 then
    let gs ← goal.apply (mkConst ``And.intro)
    match gs with
    | [g1, g2] =>
      let rest ← getGoals
      setGoals [g1]
      runAlgGoal withTerms? simpLs (depth - 1) strictWith includeCtx
      let rem1 ← getGoals
      setGoals [g2]
      runAlgGoal withTerms? simpLs (depth - 1) strictWith includeCtx
      let rem2 ← getGoals
      setGoals (rem1 ++ rem2 ++ (rest.drop 1))
    | _ =>
      setGoals (gs ++ ((← getGoals).drop 1))
      throwError "ipra_alg: unexpected subgoals splitting `∧`"
    return
  if ty.isAppOfArity ``Eq 3 then
    let rTy ← goal.withContext do instantiateMVars (← whnfR ty.getAppArgs[0]!)
    if rTy.isAppOfArity ``LeanProofs.IPRA.Q 2 then
      let stQ ← saveState
      try
        let gs ← goal.apply (← mkConstWithFreshMVarLevels ``LeanProofs.IPRA.Groth.ι_injective)
        match gs with
        | [gGroth] =>
          let rest ← getGoals
          setGoals [gGroth]
          solveRingEqGoal withTerms? simpLs strictWith includeCtx
          setGoals (rest.drop 1)
          return
        | _ => restoreState stQ
      catch _ => restoreState stQ
    let rest ← getGoals
    setGoals [goal]
    solveRingEqGoal withTerms? simpLs strictWith includeCtx
    setGoals (rest.drop 1)
    return
  -- Check `Prf PRAAx` goal
  let prfParsed? ← goal.withContext do
    match ty.getAppFn.constName?, ty.getAppArgs with
    | some ``LeanProofs.ConciseIPRA.Prf, #[_, _, ax, _, _, φ] =>
      if ← withNewMCtxDepth (isDefEq ax (mkConst ``LeanProofs.ConciseIPRA.PRAAx)) then
        return some (← instantiateMVars (← whnfR φ))
      return none
    | _, _ => return none
  if let some φ := prfParsed? then
    let applyAndSolve (thmName : Name) : TacticM Unit := do
      let gs ← goal.apply (mkConst thmName)
      match gs with
      | [gRing] =>
        let rest ← getGoals
        setGoals [gRing]
        solveRingEqGoal withTerms? simpLs strictWith includeCtx
        setGoals (rest.drop 1)
      | _ => throwError "ipra_alg: unexpected subgoals applying `{thmName}`"
    let splitFmAnd : TacticM Unit := do
      let gs ← goal.apply (mkConst ``LeanProofs.ConciseIPRA.Prf.andI)
      match gs with
      | [g1, g2] =>
        let rest ← getGoals
        setGoals [g1]
        runAlgGoal withTerms? simpLs (depth - 1) strictWith includeCtx
        let rem1 ← getGoals
        setGoals [g2]
        runAlgGoal withTerms? simpLs (depth - 1) strictWith includeCtx
        let rem2 ← getGoals
        setGoals (rem1 ++ rem2 ++ (rest.drop 1))
      | _ => throwError "ipra_alg: unexpected subgoals splitting `⋏`"
    if (matchZtEq? φ).isSome then
      applyAndSolve ``LeanProofs.IPRA.ZT.derive
      return
    if (matchFmEq? φ).isSome then
      applyAndSolve ``LeanProofs.IPRA.deriveNat
      return
    if (matchFmAnd? φ).isSome then
      splitFmAnd
      return
    if let some φ' ← goal.withContext (unfoldToAlgHead? φ) then
      if (matchZtEq? φ').isSome then
        applyAndSolve ``LeanProofs.IPRA.ZT.derive
        return
      if (matchFmEq? φ').isSome then
        applyAndSolve ``LeanProofs.IPRA.deriveNat
        return
      if (matchFmAnd? φ').isSome then
        splitFmAnd
        return
    if !simpLs.isEmpty && depth == 6 then
      let defs ← goal.withContext (splitDefSimpLemmas simpLs)
      if !defs.isEmpty then
        let stBeforeDsimp ← saveState
        try
          withOptions (fun o => o.setBool `linter.unusedSimpArgs false) do
            try evalTactic (← `(tactic| dsimp only [$defs,*] at *))
            catch _ => evalTactic (← `(tactic| dsimp only [$defs,*]))
          runAlgGoal withTerms? simpLs (depth - 1) strictWith includeCtx
          return
        catch e =>
          restoreState stBeforeDsimp
          throw e
  throwError "ipra_alg: expected `s ≐ t`, `ZT.eq u v`, conjunction of equalities, or ring equality, got `{ty}`"

/-! ## `ipra_cancel`: Factor Cancellation in Equations and Inequalities -/

private inductive CancelFacKind where
  | ptm
  | zt
  deriving BEq

private partial def unfoldToCancelHead? (φ : Expr) (fuel : Nat := 2) : MetaM (Option Expr) := do
  let mut cur ← instantiateMVars (← whnfR φ)
  let isCancelHead (e : Expr) : Bool :=
    (matchNeg? e).isSome || (matchZle? e).isSome || (matchLe? e).isSome ||
    (matchFmAnd? e).isSome || (matchZtEq? e).isSome || (matchFmEq? e).isSome
  if isCancelHead cur then return some cur
  for _ in [:fuel] do
    let some fn := cur.getAppFn.constName? | return none
    if isProtectedAlgHead fn || fn == ``LeanProofs.ConciseIPRA.Fm.bot then
      return none
    let some nxt ← Meta.unfoldDefinition? cur | return none
    cur ← instantiateMVars (← whnfR nxt)
    if isCancelHead cur then return some cur
  return none

private partial def unpackCancelCands (n Γ : Expr) (explicit : Bool) (h : Expr)
    (depth : Nat := 4) : MetaM (Array (Expr × Expr)) := do
  if depth == 0 then return #[]
  let ty ← instantiateMVars (← whnfR (← inferType h))
  if ty.isAppOfArity ``And 2 then
    let c1 ← unpackCancelCands n Γ explicit (← mkAppM ``And.left #[h]) (depth - 1)
    let c2 ← unpackCancelCands n Γ explicit (← mkAppM ``And.right #[h]) (depth - 1)
    return c1 ++ c2
  let some (hW, φ0) ← weakenPrfTo? h n Γ explicit | return #[]
  let mut φ := φ0
  if (matchFmAnd? φ).isNone && (matchNeg? φ).isNone && (matchZle? φ).isNone &&
     (matchLe? φ).isNone then
    if let some φ' ← unfoldToCancelHead? φ (if explicit then 4 else 2) then
      φ := φ'
  if (matchFmAnd? φ).isSome then
    let c1 ← unpackCancelCands n Γ explicit
      (← mkAppM ``LeanProofs.ConciseIPRA.Prf.andE₁ #[hW]) (depth - 1)
    let c2 ← unpackCancelCands n Γ explicit
      (← mkAppM ``LeanProofs.ConciseIPRA.Prf.andE₂ #[hW]) (depth - 1)
    return #[(hW, φ)] ++ c1 ++ c2
  return #[(hW, φ)]

private def collectCancelCands (g : MVarId) (n Γ : Expr)
    (withTerms? : Option (Array Term)) : TacticM (Array (Expr × Expr)) := do
  let mut out : Array (Expr × Expr) := #[]
  if let some terms := withTerms? then
    for tStx in terms do
      let h ← g.withContext (elabTerm tStx none)
      out := out ++ (← g.withContext (unpackCancelCands n Γ true h))
  out := out ++ (← g.withContext do
    let mut cands : Array (Expr × Expr) := #[]
    for (seqH, seqφ) in ← harvestSeqHyps n Γ do
      if (matchFmAnd? seqφ).isSome then
        cands := cands ++ (← unpackCancelCands n Γ false seqH)
      else
        cands := cands.push (seqH, seqφ)
    let lctx ← getLCtx
    for ldecl in lctx do
      if !ldecl.isImplementationDetail && !ldecl.binderInfo.isInstImplicit then
        cands := cands ++ (← unpackCancelCands n Γ false ldecl.toExpr)
    return cands)
  return out

/-- Temporarily assert any weakened `Prf PRAAx n Γ _` hints (both from `withTerms?`,
leading sequent hypotheses, conjunction projections, and strict-suffix local context decls)
so `ipra_pos` / `ipra_le!` / `ipra_zle!` see them seamlessly. -/
private def assertWeakenedHints (n Γ : Expr) (withTerms? : Option (Array Term)) : TacticM Unit := do
  let g ← getMainGoal
  let mut termHints : Array Expr := #[]
  if let some terms := withTerms? then
    for tStx in terms do
      let h ← g.withContext (elabTerm tStx none)
      for (hW, _) in ← g.withContext (unpackCancelCands n Γ true h) do
        termHints := termHints.push hW
  let ctxHints ← g.withContext do
    let mut out : Array Expr := termHints
    for (seqH, seqφ) in ← harvestSeqHyps n Γ do
      if (matchFmAnd? seqφ).isSome then
        for (hW, _) in ← unpackCancelCands n Γ false seqH do
          out := out.push hW
      else
        out := out.push seqH
    let lctx ← getLCtx
    for ldecl in lctx do
      if !ldecl.isImplementationDetail && !ldecl.binderInfo.isInstImplicit then
        let lTy ← instantiateMVars (← whnfR ldecl.type)
        if lTy.isAppOfArity ``And 2 then
          for (hW, _) in ← unpackCancelCands n Γ false ldecl.toExpr do
            out := out.push hW
        else if let some (h0, φ0) ← weakenPrfTo? ldecl.toExpr n Γ false 0 false then
          if (matchFmAnd? φ0).isSome then
            for (hW, _) in ← unpackCancelCands n Γ false h0 do
              out := out.push hW
        else
          for (hW, _) in ← unpackCancelCands n Γ false ldecl.toExpr do
            out := out.push hW
    return out
  let mut gCur := g
  let mut idx := 0
  for h in ctxHints do
    let ty ← gCur.withContext (inferType h)
    let g1 ← gCur.assert (Name.mkSimple s!"_cancel_wk_{idx}") ty h
    let (_, g2) ← g1.intro1P
    gCur := g2
    idx := idx + 1
  setGoals [gCur]

private def dischargePositivity (n Γ : Expr) (withTerms? : Option (Array Term))
    (simpLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) : TacticM Unit := do
  -- First try `ipra_pos` directly (fast path when context already suffices)
  let st ← saveState
  try
    if simpLs.isEmpty then
      evalTactic (← `(tactic| ipra_pos))
    else
      evalTactic (← `(tactic| ipra_pos using [$simpLs,*]))
    if (← getGoals).isEmpty then return
  catch _ => pure ()
  restoreState st
  -- Next assert weakened hints (both `withTerms?` and suffix-context decls) and retry `ipra_pos`
  let st2 ← saveState
  try
    assertWeakenedHints n Γ withTerms?
    if simpLs.isEmpty then
      evalTactic (← `(tactic| ipra_pos))
    else
      evalTactic (← `(tactic| ipra_pos using [$simpLs,*]))
    if (← getGoals).isEmpty then return
  catch _ => pure ()
  restoreState st2
  throwError "ipra_cancel: could not prove positivity for cancellation factor `{← (← getMainGoal).getType}`"

private def isPTmZeroTerm (t : Expr) : MetaM Bool := do
  let t ← instantiateMVars t
  if t.isAppOfArity ``LeanProofs.ConciseIPRA.PTm.zero 1 then return true
  if t.isAppOfArity ``LeanProofs.IPRA.PTm.num 2 then
    return natLitOf? t.getAppArgs[1]! == some 0
  return false

private def isPTmOneTerm (t : Expr) : MetaM Bool := do
  let t ← instantiateMVars t
  if t.isAppOfArity ``LeanProofs.IPRA.one 1 then return true
  if t.isAppOfArity ``LeanProofs.ConciseIPRA.PTm.succ 2 then
    return ← isPTmZeroTerm t.getAppArgs[1]!
  if t.isAppOfArity ``LeanProofs.IPRA.PTm.num 2 then
    return natLitOf? t.getAppArgs[1]! == some 1
  return false

private def isZTZeroTerm (e : Expr) : MetaM Bool := do
  let e ← instantiateMVars e
  if matchZTNatLit? e == some 0 then return true
  if let some t := matchZTOfNat? e then
    if ← isPTmZeroTerm t then return true
  if e.isAppOfArity ``LeanProofs.IPRA.ZT.mk 3 then
    let a := e.getAppArgs
    if (← isPTmZeroTerm a[1]!) && (← isPTmZeroTerm a[2]!) then return true
  return false

private def isZTOneTerm (e : Expr) : MetaM Bool := do
  let e ← instantiateMVars e
  if matchZTNatLit? e == some 1 then return true
  if let some t := matchZTOfNat? e then
    if ← isPTmOneTerm t then return true
  if e.isAppOfArity ``LeanProofs.IPRA.ZT.mk 3 then
    let a := e.getAppArgs
    if (← isPTmOneTerm a[1]!) && (← isPTmZeroTerm a[2]!) then return true
  return false

private def deriveZTNonzeroFromFact (fac n Γ pf φ : Expr) : MetaM (Option Expr) := do
  let ztEqDef (a b : Expr) : MetaM Bool :=
    withTransparency .reducible (withNewMCtxDepth (isDefEq a b))
  if let some inner := matchNeg? φ then
    if let some (a, b) := matchZtEq? inner then
      if (← isZTZeroTerm b) && (← ztEqDef a fac) then
        return some pf
      if (← isZTZeroTerm a) && (← ztEqDef b fac) then
        return some (← mkAppOptM ``zt_ne_zero_symm #[some n, some Γ, some fac, some pf])
      if let some (x, y) := matchZTSub? fac then
        if (← ztEqDef a x) && (← ztEqDef b y) then
          return some (← mkAppOptM ``zt_ne_zero_sub_of_ne #[some n, some Γ, some x, some y, some pf])
        if (← ztEqDef a y) && (← ztEqDef b x) then
          return some (← mkAppOptM ``zt_ne_zero_sub_of_ne_symm #[some n, some Γ, some x, some y, some pf])
  if let some (a, b) := matchZle? φ then
    if (← isZTOneTerm a) && (← ztEqDef b fac) then
      return some (← mkAppOptM ``zt_ne_zero_of_one_le #[some n, some Γ, some fac, some pf])
    if (← ztEqDef a fac) then
      if let some inner := matchZTNeg? b then
        if ← isZTOneTerm inner then
          return some (← mkAppOptM ``zt_ne_zero_of_le_neg_one #[some n, some Γ, some fac, some pf])
  if let some (a, b) := matchLe? φ then
    if (← isPTmOneTerm a) && exprMentionsConst b ``LeanProofs.IPRA.PTm.monus then
      let facPos ← mkAppOptM ``LeanProofs.IPRA.ZT.pos #[some n, some fac]
      let facNeg ← mkAppOptM ``LeanProofs.IPRA.ZT.neg #[some n, some fac]
      let m1 ← mkAppOptM ``LeanProofs.IPRA.PTm.monus #[some n, some facPos, some facNeg]
      let m2 ← mkAppOptM ``LeanProofs.IPRA.PTm.monus #[some n, some facNeg, some facPos]
      let absFac ← mkAppM ``HAdd.hAdd #[m1, m2]
      if ← withNewMCtxDepth (isDefEq b absFac) then
        return some (← mkAppOptM ``zt_ne_zero_of_abs_ge_one #[some n, some Γ, some fac, some pf])
  return none

private partial def deriveZTNonzeroRec? (fac n Γ : Expr)
    (candidates : Array (Expr × Expr)) (fuel : Nat := 8) : MetaM (Option Expr) := do
  let fac ← instantiateMVars (← whnfR fac)
  if fuel == 0 then return none
  for (pf, φ) in candidates do
    if let some res ← deriveZTNonzeroFromFact fac n Γ pf φ then
      return some res
  if let some k := matchZTNatLit? fac then
    if k ≥ 1 then
      return some (← mkAppOptM ``zt_ne_zero_of_natLit
        #[some n, some Γ, some (mkNatLit k), some (← mkNatLe1 k)])
  if let some d := matchZTOfNat? fac then
    if ← isPTmOneTerm d then
      let oneExpr ← mkAppOptM ``LeanProofs.IPRA.one #[some n]
      if ← withNewMCtxDepth (isDefEq d oneExpr) then
        return some (← mkAppOptM ``LeanProofs.IPRA.zt_ofNat_nonzero
          #[some n, some Γ, some d, some (← mkAppOptM ``LeanProofs.IPRA.le_refl #[some n, some Γ, some oneExpr])])
    for (pf, φ) in candidates do
      if let some (a, b) := matchLe? φ then
        if (← isPTmOneTerm a) &&
           (← withTransparency .reducible (withNewMCtxDepth (isDefEq b d))) then
          return some (← mkAppOptM ``LeanProofs.IPRA.zt_ofNat_nonzero
            #[some n, some Γ, some d, some pf])
  if let some inner := matchZTNeg? fac then
    if let some pfInner ← deriveZTNonzeroRec? inner n Γ candidates (fuel - 1) then
      return some (← mkAppOptM ``zt_ne_zero_neg #[some n, some Γ, some inner, some pfInner])
  if let some (r, s) := matchZTMul? fac then
    if let some pfR ← deriveZTNonzeroRec? r n Γ candidates (fuel - 1) then
      if let some pfS ← deriveZTNonzeroRec? s n Γ candidates (fuel - 1) then
        return some (← mkAppOptM ``zt_ne_zero_mul #[some n, some Γ, some r, some s, some pfR, some pfS])
  return none

private def tryDsimpDefs (defs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) : TacticM Unit := do
  withOptions (fun o => o.setBool `linter.unusedSimpArgs false) do
    try evalTactic (← `(tactic| dsimp only [$defs,*] at *))
    catch _ => evalTactic (← `(tactic| dsimp only [$defs,*]))

private def dischargeZTNonzero (fac n Γ : Expr) (withTerms? : Option (Array Term))
    (simpLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) : TacticM Unit := do
  let tryDirectOn (gCur : MVarId) (facCur : Expr) : TacticM Bool := do
    let cands ← collectCancelCands gCur n Γ withTerms?
    let direct? ← gCur.withContext (deriveZTNonzeroRec? facCur n Γ cands)
    if let some pf := direct? then
      gCur.assign pf
      replaceMainGoal []
      return true
    return false
  let g0 ← getMainGoal
  if ← tryDirectOn g0 fac then
    return
  -- Unfold explicit `using [d, ...]` defs if present, then retry direct / `zt_ofNat_nonzero` / `ipra_zle!`
  if !simpLs.isEmpty then
    let defs ← g0.withContext (splitDefSimpLemmas simpLs)
    if !defs.isEmpty then
      try tryDsimpDefs defs
      catch _ => pure ()
  let g ← getMainGoal
  let facCur ← do
    let (_, _, φCur) ← parsePrfGoal g
    if let some inner := matchNeg? φCur then
      if let some (a, _) := matchZtEq? inner then pure a else pure fac
    else pure fac
  if ← tryDirectOn g facCur then
    return
  if let some _ := matchZTOfNat? facCur then
    let st ← saveState
    try
      let gs ← g.apply (mkConst ``LeanProofs.IPRA.zt_ofNat_nonzero)
      match gs with
      | [gPos] =>
        setGoals [gPos]
        dischargePositivity n Γ withTerms? simpLs
        return
      | _ => restoreState st
    catch _ => restoreState st
  -- `ipra_zle!` fallbacks for `1 ≤ fac` (e.g. `2 ≤ r`) and `fac ≤ -1` (e.g. `r ≤ -2`)
  for thmName in #[``zt_ne_zero_of_one_le, ``zt_ne_zero_of_le_neg_one] do
    let stZle ← saveState
    try
      let gs ← g.apply (mkConst thmName)
      match gs with
      | [gZle] =>
        setGoals [gZle]
        assertWeakenedHints n Γ withTerms?
        if simpLs.isEmpty then
          evalTactic (← `(tactic| ipra_zle!))
        else
          evalTactic (← `(tactic| ipra_zle! using [$simpLs,*]))
        if (← getGoals).isEmpty then return
        restoreState stZle
      | _ => restoreState stZle
    catch _ => restoreState stZle
  -- Last fallback: try `dischargePositivity` directly (e.g. defeq `ZT.ofNat`)
  let stFinal ← saveState
  try
    dischargePositivity n Γ withTerms? simpLs
    return
  catch _ =>
    restoreState stFinal
  throwError "ipra_cancel: could not prove `{fac}` is nonzero"

private def tryCloseScaledAlg (withTerms? : Option (Array Term))
    (simpLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) : TacticM Unit := do
  let st ← saveState
  try
    runAlgGoal withTerms? simpLs 6 false true
  catch _ =>
    restoreState st

private def tryCloseScaledOrder (isZle : Bool) (n Γ : Expr) (withTerms? : Option (Array Term))
    (simpLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) : TacticM Unit := do
  let st ← saveState
  try
    assertWeakenedHints n Γ withTerms?
    if isZle then
      if simpLs.isEmpty then
        evalTactic (← `(tactic| ipra_zle!))
      else
        evalTactic (← `(tactic| ipra_zle! using [$simpLs,*]))
    else
      if simpLs.isEmpty then
        evalTactic (← `(tactic| ipra_le!))
      else
        evalTactic (← `(tactic| ipra_le! using [$simpLs,*]))
    if !(← getGoals).isEmpty then
      restoreState st
  catch _ =>
    restoreState st

private def runCancelTactic (facStx : Term) (withTerms? : Option (Array Term))
    (simpLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) : TacticM Unit := do
  let g0 ← getMainGoal
  let (n, Γ, φ) ← parsePrfGoal g0
  let (fac, kind) ← g0.withContext do
    let ptmTy ← mkAppOptM ``LeanProofs.ConciseIPRA.PTm #[some n]
    let ztTy ← mkAppOptM ``LeanProofs.IPRA.ZT #[some n]
    let e ← elabTerm facStx none
    let eTy ← whnfR (← inferType e)
    let mctx ← getMCtx
    if ← isDefEq eTy ptmTy then
      Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
      return (← instantiateMVars e, CancelFacKind.ptm)
    setMCtx mctx
    if ← isDefEq eTy ztTy then
      Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
      return (← instantiateMVars e, CancelFacKind.zt)
    setMCtx mctx
    throwError "ipra_cancel: factor `{facStx}` has type `{eTy}`, expected `PTm {n}` or `ZT {n}`"
  let applyCancel (thmName : Name) (dischargeSide : TacticM Unit) (tryCloseScaled : TacticM Unit) :
      TacticM Unit := do
    let rest ← getGoals
    let gs ← g0.withContext do
      let lem ← mkAppOptM thmName #[some n, some Γ, some fac]
      g0.apply lem
    match gs with
    | [gScaled] =>
      setGoals [gScaled]
      tryCloseScaled
      let remScaled ← getGoals
      setGoals (remScaled ++ (rest.drop 1))
    | [gSide, gScaled] =>
      setGoals [gSide]
      dischargeSide
      let remSide ← getGoals
      unless remSide.isEmpty do
        throwError "ipra_cancel: failed to close side condition"
      setGoals [gScaled]
      tryCloseScaled
      let remScaled ← getGoals
      setGoals (remScaled ++ (rest.drop 1))
    | _ => throwError "ipra_cancel: unexpected subgoals applying `{thmName}`"
  -- Check `ZT.eq` and `zle` BEFORE `Fm.eq` and `le`!
  if (matchZtEq? φ).isSome then
    match kind with
    | .ptm =>
      applyCancel ``LeanProofs.IPRA.zt_mul_eq_cancel_nat_left
        (dischargePositivity n Γ withTerms? simpLs)
        (tryCloseScaledAlg withTerms? simpLs)
    | .zt =>
      applyCancel ``LeanProofs.IPRA.zt_mul_eq_cancel_left
        (dischargeZTNonzero fac n Γ withTerms? simpLs)
        (tryCloseScaledAlg withTerms? simpLs)
    return
  if (matchFmEq? φ).isSome then
    match kind with
    | .ptm =>
      applyCancel ``LeanProofs.IPRA.Common.mul_cancel_eq
        (dischargePositivity n Γ withTerms? simpLs)
        (tryCloseScaledAlg withTerms? simpLs)
      return
    | .zt =>
      throwError "ipra_cancel: cannot cancel `ZT` factor `{facStx}` from natural equality `{φ}`"
  if (matchZle? φ).isSome then
    match kind with
    | .ptm =>
      applyCancel ``LeanProofs.IPRA.AlgebraTactics.zt_mul_le_cancel_nat_left
        (dischargePositivity n Γ withTerms? simpLs)
        (tryCloseScaledOrder true n Γ withTerms? simpLs)
    | .zt =>
      applyCancel ``LeanProofs.IPRA.AlgebraTactics.zt_mul_le_cancel_pos_left
        (do
          let st ← saveState
          let gSide ← getMainGoal
          let cands ← collectCancelCands gSide n Γ withTerms?
          let direct? ← gSide.withContext do
            for (pf, pfφ) in cands do
              if let some (a, b) := matchZle? pfφ then
                if (← isZTOneTerm a) &&
                   (← withTransparency .reducible (withNewMCtxDepth (isDefEq b fac))) then
                  return some pf
            return none
          if let some pf := direct? then
            gSide.assign pf
            replaceMainGoal []
          else
            try
              assertWeakenedHints n Γ withTerms?
              if simpLs.isEmpty then evalTactic (← `(tactic| ipra_zle!))
              else evalTactic (← `(tactic| ipra_zle! using [$simpLs,*]))
              unless (← getGoals).isEmpty do
                restoreState st
                throwError "ipra_cancel: could not prove `zle (ZT.natLit 1) ({facStx})`"
            catch _ =>
              restoreState st
              throwError "ipra_cancel: could not prove `zle (ZT.natLit 1) ({facStx})`" )
        (tryCloseScaledOrder true n Γ withTerms? simpLs)
    return
  if (matchLt? φ).isSome then
    match kind with
    | .ptm =>
      applyCancel ``LeanProofs.IPRA.AlgebraTactics.mul_cancel_lt
        (dischargePositivity n Γ withTerms? simpLs)
        (tryCloseScaledOrder false n Γ withTerms? simpLs)
      return
    | .zt =>
      throwError "ipra_cancel: cannot cancel `ZT` factor `{facStx}` from `lt` goal `{φ}`"
  if (matchLe? φ).isSome then
    match kind with
    | .ptm =>
      applyCancel ``LeanProofs.IPRA.Common.mul_cancel_le
        (dischargePositivity n Γ withTerms? simpLs)
        (tryCloseScaledOrder false n Γ withTerms? simpLs)
      return
    | .zt =>
      throwError "ipra_cancel: cannot cancel `ZT` factor `{facStx}` from natural `le` goal `{φ}`"
  throwError "ipra_cancel: expected `a ≐ b`, `le a b`, `lt a b`, `ZT.eq u v`, or `zle u v`, got `{φ}`"

/-! ## User-Facing Tactic Frontend -/

declare_syntax_cat ipraWithClause
syntax "with " "[" "*" "]" : ipraWithClause
syntax "with " "[" "*" "," term,+ "]" : ipraWithClause
syntax "with " "[" term,* "]" : ipraWithClause

private def parseIpraWithClause (w? : Option (TSyntax `ipraWithClause)) :
    Option (Array Term) × Bool :=
  match w? with
  | none => (none, true)
  | some w =>
    match w with
    | `(ipraWithClause| with [*]) => (none, true)
    | `(ipraWithClause| with [*, $hs,*]) => (some hs.getElems, true)
    | `(ipraWithClause| with [$hs,*]) => (some hs.getElems, false)
    | _ => (none, true)

/-- `ipra_alg (with [h₁, …] | with [*, h₁, …])? (using [d₁, …])?`:
derive `s ≐ t`, `ZT.eq u v`, nested object/meta conjunctions of equations (`φ₁ ⋏ φ₂`, `P₁ ∧ P₂`),
or `Groth (Q Γ)` / `Q Γ` / `CommRing` equalities from context or `[h₁, …]` (or both via
`with [*, …]`) using `ipra_norm` and Lean's Gröbner-basis ring solver. -/
syntax "ipra_alg" (ipraWithClause)?
  (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

/-- `ipra_cancel c (with [h₁, …] | with [*, h₁, …])? (using [d₁, …])?`:
cancel a positive natural factor `c : PTm n` or nonzero/positive integer factor `c : ZT n` from
`a ≐ b`, `le a b`, `lt a b`, `ZT.eq x y`, or `zle x y`. Discharges the positivity/nonzeroness
obligation automatically and attempts to close the scaled goal via `ipra_alg` / `ipra_le!` / `ipra_zle!`. -/
syntax "ipra_cancel " term:max (ipraWithClause)?
  (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

elab_rules : tactic
  | `(tactic| ipra_alg $[$w?:ipraWithClause]? $[using [$ls,*]]?) => do
    let (w, includeCtx) := parseIpraWithClause w?
    let simpLs := match ls with | some ls => ls.getElems | none => #[]
    runAlgGoal w simpLs 6 true includeCtx
  | `(tactic| ipra_cancel $c $[$w?:ipraWithClause]? $[using [$ls,*]]?) => do
    let (w, _) := parseIpraWithClause w?
    let simpLs := match ls with | some ls => ls.getElems | none => #[]
    runCancelTactic c w simpLs

end LeanProofs.IPRA.AlgebraTactics
