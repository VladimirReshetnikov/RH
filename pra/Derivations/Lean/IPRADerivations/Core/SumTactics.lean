import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.SumSplit
import IPRADerivations.Core.Fubini
import IPRADerivations.Core.MultiSums
import IPRADerivations.Core.AlgebraTactics
import IPRADerivations.Core.RewriteTactics

/-!
# Automated bounded-sum, bounded-product, splitting, shifting, and Fubini tactics

Zero-fan-out leaf tactic module anchored at `Core/InductTactics`, `Core/SumSplit`, `Core/Fubini`,
`Core/MultiSums`, `Core/AlgebraTactics`, and `Core/RewriteTactics`.

Provides six tactic families for Core `sumF` / `prodF` / `sum2F` / `prod2F` derivations:

* `ipra_sum_lin (on N)? ([hi])? (with [c₁, …])? (using [l₁, …])?`:
  bounded linear sum-induction engine (`qfIndUpTo_of_eq`) that discharges zero base cases
  automatically, differentiates affine / monotone polynomial combinations of sums (`sum_succ'`,
  `sum_succ_mul_left`, `sum_mul_succ_right`, `sum2_succ`) and induction-variable factors in the
  successor step without unfolding user body abbreviations, closes the successor step via
  `le_of_comb` or `deriveNat`, and emits the resulting pointwise invariant subgoal for `i < N`
  via `ipra_enter`.
* `ipra_sum_unfold (at h)? (using [l₁, …])?` and `ipra_sum_unfold! (with [h₁, …])? (using [l₁, …])?`:
  single-pass unfolding of zero, singleton (`one`), two-term (`two`), zero-product (`zero * R` /
  `R * zero`), successor, zero-body, one-body, constant-parameter, and additive `sumF`/`prodF`/
  `sum2F`/`prod2F` redexes, pushing `inst2` through syntactic term constructors while keeping user
  body abbreviations folded unless explicitly passed in `using [...]`.
* `ipra_sum_split (with h | M K)? (at h)?`, `ipra_prod_split (with h | M K)? (at h)?`, and
  `ipra_sum_cut (from hMN)? ([hi])? (with [c₁, …])? (using [l₁, …])?`:
  split bounded sums/products at additive, inequality, or algebraically matched cut points, and drop
  vanishing suffixes.
* `ipra_sum_shift (with h)? (at h)? (using [l₁, …])?`:
  peel the `i = 0` term via `sum_shift` / `sum_shift_of_eq` without unfolding body abbreviations.
* `ipra_term_le (at i)? (with [h₁, …])? (using [l₁, …])?` and
  `ipra_sum_elim h at i (with [h₁, …])? (as r)? (using [l₁, …])?`:
  pointwise summand upper bounds (`sum_term_le`) and zero-sum elimination (`sum_zero_elim`).
* `ipra_prod_le`, `ipra_prod_const`, `ipra_sum_const`, `ipra_prod_pos`, `ipra_prod_one`,
  `ipra_fubini (at h)?`:
  bounded product order/constant/positivity/unit automation and double-sum swap (`Fubini.fubini`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs true
set_option linter.unusedVariables true

namespace LeanProofs.IPRA.SumTactics

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open Syn
open scoped Fm
open ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (num monus pred)

/-! ## Section 1: Pure Kernel Helper Lemmas -/

section KernelHelpers

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `∏_{i < succ N} body(i, x) ≐ (∏_{i < N} body(i, x)) * body(N, x)`. -/
theorem prod_succ' (body : PTm 2) (N x : PTm n) :
    Γ ⊢[PRAAx] ap2 (prodF body) (succ N) x ≐ ap2 (prodF body) N x * inst2 body N x :=
  prod_succ body N x

/-- A product with bound one consists of the single factor at zero. -/
theorem prod_singleton (body : PTm 2) (x : PTm n) :
    Γ ⊢[PRAAx] ap2 (prodF body) one x ≐ inst2 body zero x :=
  (prod_succ' body zero x).eqTrans
    ((congrMul (prod_zero body x) (.eqRefl _)).eqTrans (one_mul _))

/-- A product with bound two consists of the factors at zero and one. -/
theorem prod_two_terms (body : PTm 2) (x : PTm n) :
    Γ ⊢[PRAAx] ap2 (prodF body) two x ≐ inst2 body zero x * inst2 body one x :=
  (prod_succ' body one x).eqTrans (congrMul (prod_singleton body x) (.eqRefl _))

/-- Pointwise smaller product bodies below `N` give smaller products (with independent parameters). -/
theorem prod_le_params (f g : PTm 2) (x y N : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      le (inst2 f (var 0) (Syn.shift x)) (inst2 g (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] le (ap2 (prodF f) N x) (ap2 (prodF g) N y) := by
  let P : Fm PTm (n + 1) :=
    le (ap2 (prodF f) (var 0) (Syn.shift x)) (ap2 (prodF g) (var 0) (Syn.shift y))
  have atBound : Γ ⊢[PRAAx] P.subst (Syn.inst N) := by
    refine qfIndUpTo N (le_QF _ _) ?_ ?_
    · simpa [P] using le_congr (prod_zero (Γ := Γ) f x).eqSymm (prod_zero g y).eqSymm (le_refl one)
    · simp only [P, subst_le, subst_ap2, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
      exact .impI (le_congr (prod_succ' f (var 0) _).eqSymm (prod_succ' g (var 0) _).eqSymm
        (Common.mul_le_mul Prf.hyp1 (.impE h.allOpen.wk.wk Prf.hyp0)))
  simpa [P] using atBound

/-- If every factor below `N` equals `one`, the bounded product equals `one`. -/
theorem prod_one_of_bounded (f : PTm 2) (x N : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      (inst2 f (var 0) (Syn.shift x) ≐ one))) :
    Γ ⊢[PRAAx] ap2 (prodF f) N x ≐ one :=
  (prod_congr_bounded f (one : PTm 2) x x N (by simpa [inst2] using h)).eqTrans (prod_one N x)

/-- If `h(i, y) ≐ C` for all `i < N`, then `∑_{i < N} h(i, y) ≐ N * C`. -/
theorem sum_const_of (h : PTm 2) (N C y : PTm n)
    (hp : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      (inst2 h (var 0) (Syn.shift y) ≐ Syn.shift C))) :
    Γ ⊢[PRAAx] ap2 (sumF h) N y ≐ N * C :=
  (sum_congr_bounded h (var 1) y C N (by simpa [inst2] using hp)).eqTrans (sum_const_param N C)

/-- Split a bounded sum along `N ≐ M + K`. -/
theorem sum_split_of_eq (g : PTm 2) {N M K x : PTm n} (hN : Γ ⊢[PRAAx] N ≐ M + K) :
    Γ ⊢[PRAAx] ap2 (sumF g) N x ≐
      ap2 (sumF g) M x + ap2 (sumF (offB g)) K (pairT M x) :=
  (congrAp2 (sumF g) hN (.eqRefl x)).eqTrans (sum_split g M K x)

/-- Split a bounded sum along `le M N`. -/
theorem sum_split_of_le (g : PTm 2) {N M x : PTm n} (hMN : Γ ⊢[PRAAx] le M N) :
    Γ ⊢[PRAAx] ap2 (sumF g) N x ≐
      ap2 (sumF g) M x + ap2 (sumF (offB g)) (monus N M) (pairT M x) :=
  sum_split_of_eq g (eq_add_of_le hMN)

/-- Split a bounded product along `N ≐ M + K`. -/
theorem prod_split_of_eq (f : PTm 2) {N M K x : PTm n} (hN : Γ ⊢[PRAAx] N ≐ M + K) :
    Γ ⊢[PRAAx] ap2 (prodF f) N x ≐
      ap2 (prodF f) M x * ap2 (prodF (offB f)) K (pairT M x) :=
  (congrAp2 (prodF f) hN (.eqRefl x)).eqTrans (prod_split_at f M K x)

/-- Split a bounded product along `le M N`. -/
theorem prod_split_of_le (f : PTm 2) {N M x : PTm n} (hMN : Γ ⊢[PRAAx] le M N) :
    Γ ⊢[PRAAx] ap2 (prodF f) N x ≐
      ap2 (prodF f) M x * ap2 (prodF (offB f)) (monus N M) (pairT M x) :=
  prod_split_of_eq f (eq_add_of_le hMN)

/-- Terms vanishing on `M + i` for `i < N ∸ M` can be dropped from a sum with bound `N ≥ M`. -/
theorem sum_cut_at_bounded (g : PTm 2) {M N x : PTm n} (hMN : Γ ⊢[PRAAx] le M N)
    (hz : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (monus N M)) ⟶
      (inst2 g (Syn.shift M + var 0) (Syn.shift x) ≐ zero))) :
    Γ ⊢[PRAAx] ap2 (sumF g) N x ≐ ap2 (sumF g) M x := by
  refine (sum_split_of_le g hMN).eqTrans ((congrAdd (.eqRefl _) ?_).eqTrans (add_zero _))
  refine sum_zero_of_bounded _ _ _ (.allI (.impI ?_))
  have es : Syn.shift (pairT M x) = pairT (Syn.shift M) (Syn.shift x) := by
    simp [Syn.shift, subst_pairT]
  rw [es]
  exact (inst2_offB_pair g _ _ _).eqTrans (Prf.impE hz.allOpen.wk Prf.hyp0)

/-- Peel `i = 0` from a sum whose bound equals `succ M`. -/
theorem sum_shift_of_eq (f : PTm 2) {N M x : PTm n} (hN : Γ ⊢[PRAAx] N ≐ succ M) :
    Γ ⊢[PRAAx] ap2 (sumF f) N x ≐ inst2 f zero x + ap2 (sumF (shiftBody f)) M x :=
  (congrAp2 (sumF f) hN (.eqRefl x)).eqTrans (sum_shift f M x)

/-- Sum over `zero * R` vanishes. -/
theorem sum_zero_mul_left (body : PTm 2) (R x : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF body) (zero * R) x ≐ zero :=
  (congrAp2 (sumF body) (zero_mul R) (.eqRefl x)).eqTrans (sum_zero body x)

/-- Sum over `R * zero` vanishes. -/
theorem sum_zero_mul_right (body : PTm 2) (R x : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF body) (R * zero) x ≐ zero :=
  (congrAp2 (sumF body) (mul_zero R) (.eqRefl x)).eqTrans (sum_zero body x)

/-- Product over `zero * R` equals `one`. -/
theorem prod_zero_mul_left (body : PTm 2) (R x : PTm n) :
    Γ ⊢[PRAAx] ap2 (prodF body) (zero * R) x ≐ one :=
  (congrAp2 (prodF body) (zero_mul R) (.eqRefl x)).eqTrans (prod_zero body x)

/-- Product over `R * zero` equals `one`. -/
theorem prod_zero_mul_right (body : PTm 2) (R x : PTm n) :
    Γ ⊢[PRAAx] ap2 (prodF body) (R * zero) x ≐ one :=
  (congrAp2 (prodF body) (mul_zero R) (.eqRefl x)).eqTrans (prod_zero body x)

/-- Split one block of length `R` off `∑_{i < (succ j) * R} body(i, x)`. -/
theorem sum_succ_mul_left (body : PTm 2) (j R x : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF body) (succ j * R) x ≐
      ap2 (sumF body) (j * R) x + ap2 (sumF (offB body)) R (pairT (j * R) x) :=
  sum_split_of_eq body (by ipra_ring)

/-- Split one block of length `R` off `∑_{i < R * succ j} body(i, x)`. -/
theorem sum_mul_succ_right (body : PTm 2) (R j x : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF body) (R * succ j) x ≐
      ap2 (sumF body) (R * j) x + ap2 (sumF (offB body)) R (pairT (R * j) x) :=
  sum_split_of_eq body (by ipra_ring)

/-! ### Meta-level `inst2`, `shift`, and cast helpers (intentionally non-`@[simp]`) -/

theorem inst2_zero (i x : PTm n) : inst2 (zero : PTm 2) i x = zero := by simp [inst2]
theorem inst2_one (i x : PTm n) : inst2 (one : PTm 2) i x = one := by simp [inst2]
theorem inst2_two (i x : PTm n) : inst2 (two : PTm 2) i x = two := by simp [inst2]
theorem inst2_num (k : ℕ) (i x : PTm n) : inst2 (num k : PTm 2) i x = num k := PTm.subst_num ![i, x] k
theorem inst2_var0 (i x : PTm n) : inst2 (var 0) i x = i := rfl
theorem inst2_var1 (i x : PTm n) : inst2 (var 1) i x = x := rfl
theorem inst2_succ (a : PTm 2) (i x : PTm n) : inst2 (succ a) i x = succ (inst2 a i x) := rfl
theorem inst2_add (a b : PTm 2) (i x : PTm n) : inst2 (a + b) i x = inst2 a i x + inst2 b i x :=
  PTm.subst_add ![i, x] a b
theorem inst2_mul (a b : PTm 2) (i x : PTm n) : inst2 (a * b) i x = inst2 a i x * inst2 b i x :=
  PTm.subst_mul ![i, x] a b
theorem inst2_monus (a b : PTm 2) (i x : PTm n) :
    inst2 (monus a b) i x = monus (inst2 a i x) (inst2 b i x) := PTm.subst_monus ![i, x] a b
theorem inst2_pred (a : PTm 2) (i x : PTm n) : inst2 (pred a) i x = pred (inst2 a i x) :=
  PTm.subst_pred ![i, x] a
theorem inst2_pairT (a b : PTm 2) (i x : PTm n) :
    inst2 (pairT a b) i x = pairT (inst2 a i x) (inst2 b i x) := subst_pairT ![i, x] a b
theorem inst2_fstT (a : PTm 2) (i x : PTm n) : inst2 (fstT a) i x = fstT (inst2 a i x) :=
  subst_fstT ![i, x] a
theorem inst2_sndT (a : PTm 2) (i x : PTm n) : inst2 (sndT a) i x = sndT (inst2 a i x) :=
  subst_sndT ![i, x] a
theorem inst2_ap2 (f : PR 2) (a b : PTm 2) (i x : PTm n) :
    inst2 (ap2 f a b) i x = ap2 f (inst2 a i x) (inst2 b i x) := subst_ap2 ![i, x] f a b
theorem inst2_ap3 (f : PR 3) (a b c : PTm 2) (i x : PTm n) :
    inst2 (ap3 f a b c) i x = ap3 f (inst2 a i x) (inst2 b i x) (inst2 c i x) :=
  subst_ap3 ![i, x] f a b c

theorem shift_zero : Syn.shift (zero : PTm n) = zero := by simp [Syn.shift]
theorem shift_one : Syn.shift (one : PTm n) = one := by simp [Syn.shift]
theorem shift_two : Syn.shift (two : PTm n) = two := by simp [Syn.shift]
theorem shift_num (k : ℕ) : Syn.shift (num k : PTm n) = num k := PTm.subst_num _ k

theorem meta_succ_congr {a a' : PTm n} (ha : a = a') : succ a = succ a' := ha ▸ rfl
theorem meta_add_congr {a a' b b' : PTm n} (ha : a = a') (hb : b = b') : a + b = a' + b' := ha ▸ hb ▸ rfl
theorem meta_mul_congr {a a' b b' : PTm n} (ha : a = a') (hb : b = b') : a * b = a' * b' := ha ▸ hb ▸ rfl
theorem meta_monus_congr {a a' b b' : PTm n} (ha : a = a') (hb : b = b') : monus a b = monus a' b' :=
  ha ▸ hb ▸ rfl
theorem meta_pred_congr {a a' : PTm n} (ha : a = a') : pred a = pred a' := ha ▸ rfl
theorem meta_pairT_congr {a a' b b' : PTm n} (ha : a = a') (hb : b = b') : pairT a b = pairT a' b' :=
  ha ▸ hb ▸ rfl
theorem meta_fstT_congr {a a' : PTm n} (ha : a = a') : fstT a = fstT a' := ha ▸ rfl
theorem meta_sndT_congr {a a' : PTm n} (ha : a = a') : sndT a = sndT a' := ha ▸ rfl
theorem meta_inst2_congr (body : PTm 2) {i i' x x' : PTm n} (hi : i = i') (hx : x = x') :
    inst2 body i x = inst2 body i' x' := hi ▸ hx ▸ rfl
theorem meta_ap2_congr (f : PR 2) {a a' b b' : PTm n} (ha : a = a') (hb : b = b') :
    ap2 f a b = ap2 f a' b' := ha ▸ hb ▸ rfl
theorem meta_ap3_congr (f : PR 3) {a a' b b' c c' : PTm n} (ha : a = a') (hb : b = b')
    (hc : c = c') : ap3 f a b c = ap3 f a' b' c' := ha ▸ hb ▸ hc ▸ rfl

theorem cast_eq_lhs {a a' b : PTm n} (h : a = a') (p : Γ ⊢[PRAAx] a ≐ b) : Γ ⊢[PRAAx] a' ≐ b :=
  h ▸ p

theorem cast_eq_rhs {a b b' : PTm n} (h : b = b') (p : Γ ⊢[PRAAx] a ≐ b) : Γ ⊢[PRAAx] a ≐ b' :=
  h ▸ p

theorem cast_le_of_eq {a a' b b' : PTm n} (ha : a = a') (hb : b = b')
    (p : Γ ⊢[PRAAx] le a b) : Γ ⊢[PRAAx] le a' b' :=
  ha ▸ hb ▸ p

end KernelHelpers

end LeanProofs.IPRA.SumTactics

/-! ## Section 2: MetaM Shared Infrastructure and Tactic Engines -/

namespace LeanProofs.IPRA.SumTactics

open Lean Elab Tactic Meta
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA

/-! ### Safe Pattern Recognizers and Syntactic Normalizers -/

private def exprHasAnyNum (e : Expr) : Bool :=
  Option.isSome <| Expr.find? (fun sub => sub.isAppOfArity ``LeanProofs.IPRA.PTm.num 2) e

private def isDefEqSafeSum (a b : Expr) : MetaM Bool := do
  if a == b then return true
  let a ← if a.hasExprMVar then instantiateMVars a else pure a
  let b ← if b.hasExprMVar then instantiateMVars b else pure b
  if a == b then return true
  if exprHasAnyNum a || exprHasAnyNum b ||
     RewriteTactics.exprHasUnsafeNum a || RewriteTactics.exprHasUnsafeNum b then
    withTransparency .reducible (isDefEq a b)
  else
    isDefEq a b

private def natLitOf? (e : Expr) : Option Nat :=
  match e.nat? with
  | some k => some k
  | none =>
    if e.isAppOfArity ``OfNat.ofNat 3 then e.getAppArgs[1]!.nat?
    else none

private def finIdxOf? (e : Expr) : Option Nat :=
  if e.isAppOfArity ``Fin.mk 3 then
    natLitOf? e.getAppArgs[1]!
  else
    natLitOf? e

private partial def isZeroPTm? (e : Expr) : MetaM Bool := do
  if e.isAppOfArity ``LeanProofs.ConciseIPRA.PTm.zero 1 then
    return true
  if e.isAppOfArity ``LeanProofs.IPRA.PTm.num 2 then
    return natLitOf? e.getAppArgs[1]! == some 0
  if !e.isAppOf ``LeanProofs.IPRA.PTm.num then
    let ew ← whnfR e
    if ew != e then return (← isZeroPTm? ew)
  return false

private partial def isOnePTm? (e : Expr) : MetaM Bool := do
  if e.isAppOfArity ``LeanProofs.IPRA.one 1 then
    return true
  if e.isAppOfArity ``LeanProofs.ConciseIPRA.PTm.succ 2 then
    return ← isZeroPTm? e.getAppArgs[1]!
  if e.isAppOfArity ``LeanProofs.IPRA.PTm.num 2 then
    return natLitOf? e.getAppArgs[1]! == some 1
  if !e.isAppOf ``LeanProofs.IPRA.PTm.num then
    let ew ← whnfR e
    if ew != e then return (← isOnePTm? ew)
  return false

private partial def isTwoPTm? (e : Expr) : MetaM Bool := do
  if e.isAppOfArity ``LeanProofs.IPRA.two 1 then
    return true
  if e.isAppOfArity ``LeanProofs.ConciseIPRA.PTm.succ 2 then
    return ← isOnePTm? e.getAppArgs[1]!
  if e.isAppOfArity ``LeanProofs.IPRA.PTm.num 2 then
    return natLitOf? e.getAppArgs[1]! == some 2
  if !e.isAppOf ``LeanProofs.IPRA.PTm.num then
    let ew ← whnfR e
    if ew != e then return (← isTwoPTm? ew)
  return false

private def isConstBound? (e : Expr) : MetaM Bool := do
  if ← isZeroPTm? e then return true
  if ← isOnePTm? e then return true
  if ← isTwoPTm? e then return true
  if e.isAppOfArity ``LeanProofs.IPRA.PTm.num 2 then return true
  return false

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

private def matchPTmSucc? (e : Expr) : Option Expr :=
  if e.isAppOfArity ``LeanProofs.ConciseIPRA.PTm.succ 2 then some e.getAppArgs[1]! else none

private def matchPTmMonus? (e : Expr) : Option (Expr × Expr) :=
  if e.isAppOfArity ``LeanProofs.IPRA.PTm.monus 3 then
    some (e.getAppArgs[1]!, e.getAppArgs[2]!)
  else
    none

private def matchPTmPred? (e : Expr) : Option Expr :=
  if e.isAppOfArity ``LeanProofs.IPRA.PTm.pred 2 then some e.getAppArgs[1]! else none

private def matchLe? (φ : Expr) : Option (Expr × Expr) :=
  if φ.isAppOfArity ``LeanProofs.IPRA.le 3 then
    some (φ.getAppArgs[1]!, φ.getAppArgs[2]!)
  else
    none

private def matchLt? (φ : Expr) : Option (Expr × Expr) :=
  if φ.isAppOfArity ``LeanProofs.IPRA.lt 3 then
    some (φ.getAppArgs[1]!, φ.getAppArgs[2]!)
  else
    none

private def matchFmEq? (φ : Expr) : Option (Expr × Expr) :=
  if φ.isAppOfArity ``LeanProofs.ConciseIPRA.Fm.eq 4 then
    some (φ.getAppArgs[2]!, φ.getAppArgs[3]!)
  else
    none

private def isCanonicalFormulaHead (φ : Expr) : Bool :=
  match φ.getAppFn.constName? with
  | some ``LeanProofs.ConciseIPRA.Fm.eq => true
  | some ``LeanProofs.ConciseIPRA.Fm.bot => true
  | some ``LeanProofs.ConciseIPRA.Fm.and => true
  | some ``LeanProofs.ConciseIPRA.Fm.or => true
  | some ``LeanProofs.ConciseIPRA.Fm.imp => true
  | some ``LeanProofs.ConciseIPRA.Fm.all => true
  | some ``LeanProofs.ConciseIPRA.Fm.ex => true
  | some ``LeanProofs.IPRA.le => true
  | some ``LeanProofs.IPRA.lt => true
  | some ``LeanProofs.IPRA.neg => true
  | some ``LeanProofs.IPRA.ZT.eq => true
  | some ``LeanProofs.IPRA.zle => true
  | _ => false

/-- Match `ap2 (sumF body) bnd x` or `ap2 (prodF body) bnd x`, peeking through `abbrev` wrappers. -/
private def matchSumOrProdCore? (opConst : Name) (e : Expr) :
    MetaM (Option (Expr × Expr × Expr)) := do
  let checkAp2 (cand : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
    if cand.isAppOfArity ``LeanProofs.IPRA.ap2 4 then
      let f := cand.getAppArgs[1]!
      let fw ← if f.isAppOf opConst then pure f else whnfR f
      if fw.isAppOfArity opConst 1 then
        return some (fw.getAppArgs[0]!, cand.getAppArgs[2]!, cand.getAppArgs[3]!)
    return none
  if let some r ← checkAp2 e then
    return some r
  if !e.isAppOf ``LeanProofs.IPRA.PTm.num then
    let ew ← whnfR e
    if ew != e then
      if let some r ← checkAp2 ew then
        return some r
  return none

private def matchSumF? := matchSumOrProdCore? ``LeanProofs.IPRA.sumF
private def matchProdF? := matchSumOrProdCore? ``LeanProofs.IPRA.prodF

/-- Match `ap3 (sum2F body) bnd p q` or `ap3 (prod2F body) bnd p q`, peeking through `abbrev` wrappers. -/
private def matchSumOrProd2Core? (opConst : Name) (e : Expr) :
    MetaM (Option (Expr × Expr × Expr × Expr)) := do
  let checkAp3 (cand : Expr) : MetaM (Option (Expr × Expr × Expr × Expr)) := do
    if cand.isAppOfArity ``LeanProofs.IPRA.ap3 5 then
      let a := cand.getAppArgs
      let f := a[1]!
      let fw ← if f.isAppOf opConst then pure f else whnfR f
      if fw.isAppOfArity opConst 1 then
        return some (fw.getAppArgs[0]!, a[2]!, a[3]!, a[4]!)
    return none
  if let some r ← checkAp3 e then
    return some r
  if !e.isAppOf ``LeanProofs.IPRA.PTm.num then
    let ew ← whnfR e
    if ew != e then
      if let some r ← checkAp3 ew then
        return some r
  return none

private def matchSum2F? := matchSumOrProd2Core? ``LeanProofs.IPRA.sum2F
private def matchProd2F? := matchSumOrProd2Core? ``LeanProofs.IPRA.prod2F

/-- Match an order or equality goal/formula, unfolding a top-level `abbrev` via `whnfR` if needed. -/
private def exposeGoalFormula (goal : MVarId) : TacticM (MVarId × Expr × Expr × Expr) := do
  let (_, n, Γ, φ) ← RewriteTactics.parsePrfGoal goal
  if isCanonicalFormulaHead φ then
    return (goal, n, Γ, φ)
  let φW ← goal.withContext (instantiateMVars (← whnfR φ))
  if φW == φ then
    return (goal, n, Γ, φ)
  let newTy ← goal.withContext do
    mkAppOptM ``LeanProofs.ConciseIPRA.Prf
      #[some (mkConst ``LeanProofs.ConciseIPRA.PTm), none,
        some (mkConst ``LeanProofs.ConciseIPRA.PRAAx), some n, some Γ, some φW]
  let goal' ← goal.change newTy
  replaceMainGoal [goal']
  return (goal', n, Γ, φW)

private def exposeHypFormula (goal : MVarId) (hypId : Ident) (n Γ : Expr) :
    TacticM (MVarId × Expr) := do
  let φ ← goal.withContext do
    let ldecl ← getLocalDeclFromUserName hypId.getId
    RewriteTactics.checkPrfExpr m!"hypothesis `{hypId.getId}`" ldecl.toExpr n Γ
  if isCanonicalFormulaHead φ then
    return (goal, φ)
  let φW ← goal.withContext (instantiateMVars (← whnfR φ))
  if φW == φ then
    return (goal, φ)
  let (newPf, newTy, oldFVarId) ← goal.withContext do
    let ldecl ← getLocalDeclFromUserName hypId.getId
    let newTy ← mkAppOptM ``LeanProofs.ConciseIPRA.Prf
      #[some (mkConst ``LeanProofs.ConciseIPRA.PTm), none,
        some (mkConst ``LeanProofs.ConciseIPRA.PRAAx), some n, some Γ, some φW]
    return (ldecl.toExpr, newTy, ldecl.fvarId)
  let g1 ← goal.assert hypId.getId newTy newPf
  let (_, g2) ← g1.intro1P
  let g3 ← g2.tryClear oldFVarId
  replaceMainGoal [g3]
  return (g3, φW)

private def mkTransChain (e1 e2 : Expr) (h1? h2? : Option Expr) : MetaM (Option Expr) := do
  match h1?, h2? with
  | none, none => return none
  | some h1, none => return some h1
  | none, some h2 => return some h2
  | some h1, some h2 =>
    let eqPf ← mkEqTrans h1 h2
    let _ := (e1, e2)
    return some eqPf

/-- Syntactically push `inst2` and reduce `Syn.shift` on closed constants (`zero/one/two/num`)
WITHOUT unfolding user `body` abbreviations (`TAB`, `eB`, `DB`, etc.).
Returns `(e', some (e = e'))` if any simplification happened, else `(e, none)`. -/
private partial def normTermSyntactic (e : Expr) : MetaM (Expr × Option Expr) := do
  -- `Syn.shift` on closed syntactic constants
  if e.isAppOfArity ``LeanProofs.ConciseIPRA.Syn.shift 4 then
    let inner := e.getAppArgs[3]!
    if inner.isAppOfArity ``LeanProofs.ConciseIPRA.PTm.zero 1 then
      let n1 := inner.getAppArgs[0]!
      let e' ← mkAppOptM ``LeanProofs.ConciseIPRA.PTm.zero #[some (← mkAppM ``HAdd.hAdd #[n1, mkNatLit 1])]
      let pf ← mkAppOptM ``LeanProofs.IPRA.SumTactics.shift_zero #[some n1]
      return (e', some pf)
    if inner.isAppOfArity ``LeanProofs.IPRA.one 1 then
      let n1 := inner.getAppArgs[0]!
      let e' ← mkAppOptM ``LeanProofs.IPRA.one #[some (← mkAppM ``HAdd.hAdd #[n1, mkNatLit 1])]
      let pf ← mkAppOptM ``LeanProofs.IPRA.SumTactics.shift_one #[some n1]
      return (e', some pf)
    if inner.isAppOfArity ``LeanProofs.IPRA.two 1 then
      let n1 := inner.getAppArgs[0]!
      let e' ← mkAppOptM ``LeanProofs.IPRA.two #[some (← mkAppM ``HAdd.hAdd #[n1, mkNatLit 1])]
      let pf ← mkAppOptM ``LeanProofs.IPRA.SumTactics.shift_two #[some n1]
      return (e', some pf)
    if inner.isAppOfArity ``LeanProofs.IPRA.PTm.num 2 then
      let n1 := inner.getAppArgs[0]!
      let k := inner.getAppArgs[1]!
      let e' ← mkAppOptM ``LeanProofs.IPRA.PTm.num #[some (← mkAppM ``HAdd.hAdd #[n1, mkNatLit 1]), some k]
      let pf ← mkAppOptM ``LeanProofs.IPRA.SumTactics.shift_num #[some n1, some k]
      return (e', some pf)
    return (e, none)

  -- `inst2 body i x`: normalize `i` and `x` first, then match ONLY syntactic constructors of `body`
  if e.isAppOfArity ``LeanProofs.IPRA.inst2 4 then
    let a := e.getAppArgs
    let n := a[0]!
    let body := a[1]!
    let i := a[2]!
    let x := a[3]!
    let (i', hi?) ← normTermSyntactic i
    let (x', hx?) ← normTermSyntactic x
    let eArgs ← if hi?.isSome || hx?.isSome then
      mkAppM ``LeanProofs.IPRA.inst2 #[body, i', x'] else pure e
    let hArgs? ← if hi?.isSome || hx?.isSome then do
      let hi := hi?.getD (← mkEqRefl i)
      let hx := hx?.getD (← mkEqRefl x)
      pure (some (← mkAppM ``LeanProofs.IPRA.SumTactics.meta_inst2_congr #[body, hi, hx]))
    else pure none
    let stepHead (rhsExpr pfHead : Expr) : MetaM (Expr × Option Expr) := do
      let (rhs', hRec?) ← normTermSyntactic rhsExpr
      let h12 ← mkTransChain e eArgs hArgs? (some pfHead)
      let hAll ← mkTransChain e rhs' h12 hRec?
      return (rhs', hAll)
    if body.isAppOfArity ``LeanProofs.IPRA.addBody 2 then
      let ba := body.getAppArgs
      let t1 ← mkAppM ``LeanProofs.IPRA.inst2 #[ba[0]!, i', x']
      let t2 ← mkAppM ``LeanProofs.IPRA.inst2 #[ba[1]!, i', x']
      let rhs ← mkAppM ``HAdd.hAdd #[t1, t2]
      let pf ← mkAppM ``LeanProofs.IPRA.inst2_addBody #[ba[0]!, ba[1]!, i', x']
      return ← stepHead rhs pf
    if body.isAppOfArity ``LeanProofs.IPRA.shiftBody 1 then
      let b0 := body.getAppArgs[0]!
      let succI ← mkAppM ``LeanProofs.ConciseIPRA.PTm.succ #[i']
      let rhs ← mkAppM ``LeanProofs.IPRA.inst2 #[b0, succI, x']
      let pf ← mkAppM ``LeanProofs.IPRA.inst2_shiftBody #[b0, i', x']
      return ← stepHead rhs pf
    if let some (b1, b2) := matchPTmAdd? body then
      let t1 ← mkAppM ``LeanProofs.IPRA.inst2 #[b1, i', x']
      let t2 ← mkAppM ``LeanProofs.IPRA.inst2 #[b2, i', x']
      let rhs ← mkAppM ``HAdd.hAdd #[t1, t2]
      let pf ← mkAppM ``LeanProofs.IPRA.SumTactics.inst2_add #[b1, b2, i', x']
      return ← stepHead rhs pf
    if let some (b1, b2) := matchPTmMul? body then
      let t1 ← mkAppM ``LeanProofs.IPRA.inst2 #[b1, i', x']
      let t2 ← mkAppM ``LeanProofs.IPRA.inst2 #[b2, i', x']
      let rhs ← mkAppM ``HMul.hMul #[t1, t2]
      let pf ← mkAppM ``LeanProofs.IPRA.SumTactics.inst2_mul #[b1, b2, i', x']
      return ← stepHead rhs pf
    if let some (b1, b2) := matchPTmMonus? body then
      let t1 ← mkAppM ``LeanProofs.IPRA.inst2 #[b1, i', x']
      let t2 ← mkAppM ``LeanProofs.IPRA.inst2 #[b2, i', x']
      let rhs ← mkAppM ``LeanProofs.IPRA.PTm.monus #[t1, t2]
      let pf ← mkAppM ``LeanProofs.IPRA.SumTactics.inst2_monus #[b1, b2, i', x']
      return ← stepHead rhs pf
    if let some b0 := matchPTmPred? body then
      let t0 ← mkAppM ``LeanProofs.IPRA.inst2 #[b0, i', x']
      let rhs ← mkAppM ``LeanProofs.IPRA.PTm.pred #[t0]
      let pf ← mkAppM ``LeanProofs.IPRA.SumTactics.inst2_pred #[b0, i', x']
      return ← stepHead rhs pf
    if let some b0 := matchPTmSucc? body then
      let t0 ← mkAppM ``LeanProofs.IPRA.inst2 #[b0, i', x']
      let rhs ← mkAppM ``LeanProofs.ConciseIPRA.PTm.succ #[t0]
      let pf ← mkAppM ``LeanProofs.IPRA.SumTactics.inst2_succ #[b0, i', x']
      return ← stepHead rhs pf
    if body.isAppOfArity ``LeanProofs.ConciseIPRA.PTm.zero 1 then
      let rhs ← mkAppOptM ``LeanProofs.ConciseIPRA.PTm.zero #[some n]
      let pf ← mkAppM ``LeanProofs.IPRA.SumTactics.inst2_zero #[i', x']
      return (rhs, ← mkTransChain e rhs hArgs? (some pf))
    if body.isAppOfArity ``LeanProofs.IPRA.one 1 then
      let rhs ← mkAppOptM ``LeanProofs.IPRA.one #[some n]
      let pf ← mkAppM ``LeanProofs.IPRA.SumTactics.inst2_one #[i', x']
      return (rhs, ← mkTransChain e rhs hArgs? (some pf))
    if body.isAppOfArity ``LeanProofs.IPRA.two 1 then
      let rhs ← mkAppOptM ``LeanProofs.IPRA.two #[some n]
      let pf ← mkAppM ``LeanProofs.IPRA.SumTactics.inst2_two #[i', x']
      return (rhs, ← mkTransChain e rhs hArgs? (some pf))
    if body.isAppOfArity ``LeanProofs.IPRA.PTm.num 2 then
      let k := body.getAppArgs[1]!
      let rhs ← mkAppOptM ``LeanProofs.IPRA.PTm.num #[some n, some k]
      let pf ← mkAppM ``LeanProofs.IPRA.SumTactics.inst2_num #[k, i', x']
      return (rhs, ← mkTransChain e rhs hArgs? (some pf))
    if body.isAppOfArity ``LeanProofs.ConciseIPRA.Syn.var 4 then
      match finIdxOf? body.getAppArgs[3]! with
      | some 0 =>
        let pf ← mkAppM ``LeanProofs.IPRA.SumTactics.inst2_var0 #[i', x']
        return (i', ← mkTransChain e i' hArgs? (some pf))
      | some 1 =>
        let pf ← mkAppM ``LeanProofs.IPRA.SumTactics.inst2_var1 #[i', x']
        return (x', ← mkTransChain e x' hArgs? (some pf))
      | _ => return (eArgs, hArgs?)
    if body.isAppOfArity ``LeanProofs.IPRA.pairT 3 then
      let ba := body.getAppArgs
      let t1 ← mkAppM ``LeanProofs.IPRA.inst2 #[ba[1]!, i', x']
      let t2 ← mkAppM ``LeanProofs.IPRA.inst2 #[ba[2]!, i', x']
      let rhs ← mkAppM ``LeanProofs.IPRA.pairT #[t1, t2]
      let pf ← mkAppM ``LeanProofs.IPRA.SumTactics.inst2_pairT #[ba[1]!, ba[2]!, i', x']
      return ← stepHead rhs pf
    if body.isAppOfArity ``LeanProofs.IPRA.fstT 2 then
      let ba := body.getAppArgs
      let t0 ← mkAppM ``LeanProofs.IPRA.inst2 #[ba[1]!, i', x']
      let rhs ← mkAppM ``LeanProofs.IPRA.fstT #[t0]
      let pf ← mkAppM ``LeanProofs.IPRA.SumTactics.inst2_fstT #[ba[1]!, i', x']
      return ← stepHead rhs pf
    if body.isAppOfArity ``LeanProofs.IPRA.sndT 2 then
      let ba := body.getAppArgs
      let t0 ← mkAppM ``LeanProofs.IPRA.inst2 #[ba[1]!, i', x']
      let rhs ← mkAppM ``LeanProofs.IPRA.sndT #[t0]
      let pf ← mkAppM ``LeanProofs.IPRA.SumTactics.inst2_sndT #[ba[1]!, i', x']
      return ← stepHead rhs pf
    if body.isAppOfArity ``LeanProofs.IPRA.ap2 4 then
      let ba := body.getAppArgs
      let t1 ← mkAppM ``LeanProofs.IPRA.inst2 #[ba[2]!, i', x']
      let t2 ← mkAppM ``LeanProofs.IPRA.inst2 #[ba[3]!, i', x']
      let rhs ← mkAppM ``LeanProofs.IPRA.ap2 #[ba[1]!, t1, t2]
      let pf ← mkAppM ``LeanProofs.IPRA.SumTactics.inst2_ap2 #[ba[1]!, ba[2]!, ba[3]!, i', x']
      return ← stepHead rhs pf
    if body.isAppOfArity ``LeanProofs.IPRA.ap3 5 then
      let ba := body.getAppArgs
      let t1 ← mkAppM ``LeanProofs.IPRA.inst2 #[ba[2]!, i', x']
      let t2 ← mkAppM ``LeanProofs.IPRA.inst2 #[ba[3]!, i', x']
      let t3 ← mkAppM ``LeanProofs.IPRA.inst2 #[ba[4]!, i', x']
      let rhs ← mkAppM ``LeanProofs.IPRA.ap3 #[ba[1]!, t1, t2, t3]
      let pf ← mkAppM ``LeanProofs.IPRA.SumTactics.inst2_ap3 #[ba[1]!, ba[2]!, ba[3]!, ba[4]!, i', x']
      return ← stepHead rhs pf
    return (eArgs, hArgs?)

  -- Structural recursion through syntactic term constructors
  if let some (a, b) := matchPTmAdd? e then
    let (a', ha?) ← normTermSyntactic a
    let (b', hb?) ← normTermSyntactic b
    if ha?.isSome || hb?.isSome then
      let rhs ← mkAppM ``HAdd.hAdd #[a', b']
      let ha := ha?.getD (← mkEqRefl a)
      let hb := hb?.getD (← mkEqRefl b)
      let pf ← mkAppM ``LeanProofs.IPRA.SumTactics.meta_add_congr #[ha, hb]
      return (rhs, some pf)
    return (e, none)
  if let some (a, b) := matchPTmMul? e then
    let (a', ha?) ← normTermSyntactic a
    let (b', hb?) ← normTermSyntactic b
    if ha?.isSome || hb?.isSome then
      let rhs ← mkAppM ``HMul.hMul #[a', b']
      let ha := ha?.getD (← mkEqRefl a)
      let hb := hb?.getD (← mkEqRefl b)
      let pf ← mkAppM ``LeanProofs.IPRA.SumTactics.meta_mul_congr #[ha, hb]
      return (rhs, some pf)
    return (e, none)
  if let some a := matchPTmSucc? e then
    let (a', ha?) ← normTermSyntactic a
    if let some ha := ha? then
      let rhs ← mkAppM ``LeanProofs.ConciseIPRA.PTm.succ #[a']
      let pf ← mkAppM ``LeanProofs.IPRA.SumTactics.meta_succ_congr #[ha]
      return (rhs, some pf)
    return (e, none)
  if let some (a, b) := matchPTmMonus? e then
    let (a', ha?) ← normTermSyntactic a
    let (b', hb?) ← normTermSyntactic b
    if ha?.isSome || hb?.isSome then
      let rhs ← mkAppM ``LeanProofs.IPRA.PTm.monus #[a', b']
      let ha := ha?.getD (← mkEqRefl a)
      let hb := hb?.getD (← mkEqRefl b)
      let pf ← mkAppM ``LeanProofs.IPRA.SumTactics.meta_monus_congr #[ha, hb]
      return (rhs, some pf)
    return (e, none)
  if let some a := matchPTmPred? e then
    let (a', ha?) ← normTermSyntactic a
    if let some ha := ha? then
      let rhs ← mkAppM ``LeanProofs.IPRA.PTm.pred #[a']
      let pf ← mkAppM ``LeanProofs.IPRA.SumTactics.meta_pred_congr #[ha]
      return (rhs, some pf)
    return (e, none)
  if e.isAppOfArity ``LeanProofs.IPRA.pairT 3 then
    let a := e.getAppArgs
    let (t1', h1?) ← normTermSyntactic a[1]!
    let (t2', h2?) ← normTermSyntactic a[2]!
    if h1?.isSome || h2?.isSome then
      let rhs ← mkAppM ``LeanProofs.IPRA.pairT #[t1', t2']
      let h1 := h1?.getD (← mkEqRefl a[1]!)
      let h2 := h2?.getD (← mkEqRefl a[2]!)
      let pf ← mkAppM ``LeanProofs.IPRA.SumTactics.meta_pairT_congr #[h1, h2]
      return (rhs, some pf)
    return (e, none)
  if e.isAppOfArity ``LeanProofs.IPRA.fstT 2 then
    let a := e.getAppArgs
    let (t0', h0?) ← normTermSyntactic a[1]!
    if let some h0 := h0? then
      let rhs ← mkAppM ``LeanProofs.IPRA.fstT #[t0']
      let pf ← mkAppM ``LeanProofs.IPRA.SumTactics.meta_fstT_congr #[h0]
      return (rhs, some pf)
    return (e, none)
  if e.isAppOfArity ``LeanProofs.IPRA.sndT 2 then
    let a := e.getAppArgs
    let (t0', h0?) ← normTermSyntactic a[1]!
    if let some h0 := h0? then
      let rhs ← mkAppM ``LeanProofs.IPRA.sndT #[t0']
      let pf ← mkAppM ``LeanProofs.IPRA.SumTactics.meta_sndT_congr #[h0]
      return (rhs, some pf)
    return (e, none)
  if e.isAppOfArity ``LeanProofs.IPRA.ap2 4 then
    let a := e.getAppArgs
    let (t1', h1?) ← normTermSyntactic a[2]!
    let (t2', h2?) ← normTermSyntactic a[3]!
    if h1?.isSome || h2?.isSome then
      let rhs ← mkAppM ``LeanProofs.IPRA.ap2 #[a[1]!, t1', t2']
      let h1 := h1?.getD (← mkEqRefl a[2]!)
      let h2 := h2?.getD (← mkEqRefl a[3]!)
      let pf ← mkAppM ``LeanProofs.IPRA.SumTactics.meta_ap2_congr #[a[1]!, h1, h2]
      return (rhs, some pf)
    return (e, none)
  if e.isAppOfArity ``LeanProofs.IPRA.ap3 5 then
    let a := e.getAppArgs
    let (t1', h1?) ← normTermSyntactic a[2]!
    let (t2', h2?) ← normTermSyntactic a[3]!
    let (t3', h3?) ← normTermSyntactic a[4]!
    if h1?.isSome || h2?.isSome || h3?.isSome then
      let rhs ← mkAppM ``LeanProofs.IPRA.ap3 #[a[1]!, t1', t2', t3']
      let h1 := h1?.getD (← mkEqRefl a[2]!)
      let h2 := h2?.getD (← mkEqRefl a[3]!)
      let h3 := h3?.getD (← mkEqRefl a[4]!)
      let pf ← mkAppM ``LeanProofs.IPRA.SumTactics.meta_ap3_congr #[a[1]!, h1, h2, h3]
      return (rhs, some pf)
    return (e, none)
  return (e, none)

private def simpTermWithUserLs (goal : MVarId) (e : Expr)
    (userLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) : TacticM (Expr × Option Expr) := do
  if userLs.isEmpty then
    return (e, none)
  let st ← saveState
  let origGoals ← getGoals
  try
    let (rhsMVar, eqTy) ← goal.withContext do
      let eTy ← inferType e
      let rhsMVar ← mkFreshExprMVar eTy
      let eqTy ← mkEq e rhsMVar
      pure (rhsMVar, eqTy)
    let pfMVar ← goal.withContext (mkFreshExprMVar eqTy)
    setGoals [pfMVar.mvarId!]
    withOptions (fun o => o.setBool `linter.unusedSimpArgs false) do
      evalTactic (← `(tactic| simp (config := { failIfUnchanged := false }) only [$userLs,*]; rfl))
    if (← getGoals).isEmpty then
      let e' ← instantiateMVars rhsMVar
      let pf ← instantiateMVars pfMVar
      setGoals origGoals
      if e' == e then
        return (e, none)
      return (e', some pf)
    restoreState st
    return (e, none)
  catch _ =>
    restoreState st
    return (e, none)

private def normTermFull (goal : MVarId) (e : Expr)
    (userLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) : TacticM (Expr × Option Expr) := do
  let (e1, h1?) ← goal.withContext (normTermSyntactic e)
  if userLs.isEmpty then
    return (e1, h1?)
  let (e2, h2?) ← simpTermWithUserLs goal e1 userLs
  if h2?.isNone then
    return (e1, h1?)
  let (e3, h3?) ← goal.withContext (normTermSyntactic e2)
  let (e4, h4?) ←
    if h3?.isSome then simpTermWithUserLs goal e3 userLs else pure (e3, none)
  goal.withContext do
    let h12 ← mkTransChain e e2 h1? h2?
    let h13 ← mkTransChain e e3 h12 h3?
    let h14 ← mkTransChain e e4 h13 h4?
    return (e4, h14)

private def castEqProof (goal : MVarId) (eqPf : Expr) (newLhs? newRhs? : Option Expr)
    (userLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) : TacticM Expr := do
  let (lhsCur, rhsCur) ← goal.withContext do
    let ty ← instantiateMVars (← whnfR (← inferType eqPf))
    let some phi := ty.getAppArgs[5]? | throwError "SumTactics: internal error parsing `Prf`"
    let some (l, r) := matchFmEq? (← whnfR phi) |
      throwError "SumTactics: internal error expected equality `Prf`"
    pure (l, r)
  let mut curPf := eqPf
  if let some tgtL := newLhs? then
    if tgtL != lhsCur then
      let hL ← goal.withContext do
        mkExpectedTypeHint (← mkEqRefl lhsCur) (← mkEq lhsCur tgtL)
      curPf ← goal.withContext do
        mkAppM ``LeanProofs.IPRA.SumTactics.cast_eq_lhs #[hL, curPf]
  let mut rTarget := rhsCur
  if let some tgtR := newRhs? then
    rTarget := tgtR
  let (rNorm, hR?) ← normTermFull goal rTarget userLs
  let hToTgt? ← if rTarget != rhsCur then do
    let heq ← goal.withContext do
      mkExpectedTypeHint (← mkEqRefl rhsCur) (← mkEq rhsCur rTarget)
    pure (some heq)
  else pure none
  let hFinal? ← goal.withContext do mkTransChain rhsCur rNorm hToTgt? hR?
  if let some hFinal := hFinal? then
    curPf ← goal.withContext do
      mkAppM ``LeanProofs.IPRA.SumTactics.cast_eq_rhs #[hFinal, curPf]
  return curPf

private def applyEqRewriteExpr (atHyp? : Option Ident) (eqProof : Expr)
    (userLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) : TacticM Bool := do
  let g0 ← getMainGoal
  let (g1, n, Γ, _) ← if let some hypId := atHyp? then do
    let (_, n, Γ, _) ← RewriteTactics.parsePrfGoal g0
    let (g1, _) ← exposeHypFormula g0 hypId n Γ
    pure (g1, n, Γ, mkConst ``True)
  else
    exposeGoalFormula g0
  let _ := (n, Γ)
  let st ← saveState
  let tmpNm ← mkFreshUserName `_ipra_sum_rw
  let (tmpFVar, g2) ← g1.withContext do
    let eqTy ← inferType eqProof
    let ga ← g1.assert tmpNm eqTy eqProof
    ga.intro1P
  replaceMainGoal [g2]
  match ← RewriteTactics.tryRewriteSingleStep g2 atHyp? false (mkIdent tmpNm) userLs with
  | .applied _ =>
    let gAfter ← getMainGoal
    let gClean ← gAfter.tryClear tmpFVar
    replaceMainGoal [gClean]
    return true
  | .noMatch _ _ =>
    restoreState st
    return false

private partial def proveReflConj? (n Γ φ : Expr) : MetaM (Option Expr) := do
  let φW ← instantiateMVars (← whnfR φ)
  if let some (lhs, rhs) := matchFmEq? φW then
    if ← isDefEqSafeSum lhs rhs then
      let pf ← mkAppOptM ``LeanProofs.ConciseIPRA.Prf.eqRefl
        #[some (mkConst ``LeanProofs.ConciseIPRA.PTm), none,
          some (mkConst ``LeanProofs.ConciseIPRA.PRAAx), some n, some Γ, some lhs]
      return some pf
  if let some (lhs, rhs) := matchLe? φW then
    if ← isDefEqSafeSum lhs rhs then
      let pf ← mkAppOptM ``LeanProofs.IPRA.le_refl #[some n, some Γ, some lhs]
      return some pf
    if ← isZeroPTm? lhs then
      let pf ← mkAppOptM ``LeanProofs.IPRA.zero_le #[some n, some Γ, some rhs]
      return some pf
  if φW.isAppOfArity ``LeanProofs.ConciseIPRA.Fm.and 4 then
    let a := φW.getAppArgs
    if let (some pf1, some pf2) ← do
        pure (← proveReflConj? n Γ a[2]!, ← proveReflConj? n Γ a[3]!) then
      let pf ← mkAppM ``LeanProofs.ConciseIPRA.Prf.andI #[pf1, pf2]
      return some pf
  return none

private def tryAutoCloseAfterSumRw : TacticM Unit := do
  if (← getGoals).isEmpty then return
  let goal ← getMainGoal
  let (goal, n, Γ, φ) ← exposeGoalFormula goal
  if let some pf ← goal.withContext (proveReflConj? n Γ φ) then
    goal.assign pf
    replaceMainGoal ((← getGoals).drop 1)

private def collectSubtermsTopDown (shouldDescend : Expr → MetaM Bool) (e : Expr) :
    MetaM (Array Expr) := do
  let rec go (cur : Expr) (acc : Array Expr) : MetaM (Array Expr) := do
    if cur.hasLooseBVars then return acc
    let acc := acc.push cur
    if !(← shouldDescend cur) then return acc
    match cur with
    | .app f a =>
      let acc ← go f acc
      go a acc
    | _ => return acc
  go e #[]

private def shouldDescendArityN (cur : Expr) : MetaM Bool := do
  let fn? := cur.getAppFn.constName?
  if fn? == some ``LeanProofs.ConciseIPRA.Fm.all ||
     fn? == some ``LeanProofs.ConciseIPRA.Fm.ex ||
     fn? == some ``LeanProofs.IPRA.sumF ||
     fn? == some ``LeanProofs.IPRA.prodF ||
     fn? == some ``LeanProofs.IPRA.sum2F ||
     fn? == some ``LeanProofs.IPRA.prod2F ||
     fn? == some ``LeanProofs.IPRA.inst2 ||
     fn? == some ``LeanProofs.IPRA.inst3 ||
     fn? == some ``LeanProofs.ConciseIPRA.Syn.subst ||
     fn? == some ``LeanProofs.IPRA.PTm.num then
    return false
  return true

private def pushUniqueTerm (arr : Array Expr) (t : Expr) : MetaM (Array Expr) := do
  for a in arr do
    if ← isDefEqSafeSum a t then return arr
  return arr.push t

private def parseIpraWithClauseLocal (w? : Option (TSyntax `ipraWithClause)) :
    Option (Array Term) × Bool :=
  match w? with
  | none => (none, true)
  | some w =>
    match w with
    | `(ipraWithClause| with [*]) => (none, true)
    | `(ipraWithClause| with [*, $hs,*]) => (some hs.getElems, true)
    | `(ipraWithClause| with [$hs,*]) => (some hs.getElems, false)
    | _ => (none, true)

private def splitDefSimpArgs (userLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) :
    MetaM (Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) := do
  let mut defs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma) := #[]
  let env ← getEnv
  for s in userLs do
    match s with
    | `(Lean.Parser.Tactic.simpLemma| $t:term) =>
      if t.raw.isIdent then
        try
          let nm ← Lean.resolveGlobalConstNoOverloadCore t.raw.getId
          if let some (.defnInfo _) := env.find? nm then
            if !(← Meta.isInstance nm) then
              defs := defs.push s
        catch _ => pure ()
    | _ => pure ()
  return defs

private def evalNormAt (ids : Array Ident) : TacticM Unit := do
  withOptions (fun o => o.setBool `linter.unusedSimpArgs false) do
    if ids.isEmpty then
      evalTactic (← `(tactic|
        simp (config := { failIfUnchanged := false }) only [
          ipra_defs, LeanProofs.IPRA.sl_def,
          LeanProofs.IPRA.Q.mk_add, LeanProofs.IPRA.Q.mk_mul, LeanProofs.IPRA.Q.mk_succ,
          LeanProofs.IPRA.Q.mk_zero, LeanProofs.IPRA.Q.mk_one, LeanProofs.IPRA.Q.mk_num,
          map_add, map_mul, map_one, map_zero, map_natCast, map_ofNat,
          Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]))
    else
      evalTactic (← `(tactic|
        simp (config := { failIfUnchanged := false }) only [
          ipra_defs, LeanProofs.IPRA.sl_def,
          LeanProofs.IPRA.Q.mk_add, LeanProofs.IPRA.Q.mk_mul, LeanProofs.IPRA.Q.mk_succ,
          LeanProofs.IPRA.Q.mk_zero, LeanProofs.IPRA.Q.mk_one, LeanProofs.IPRA.Q.mk_num,
          map_add, map_mul, map_one, map_zero, map_natCast, map_ofNat,
          Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] at $ids* ⊢))

private def evalIpraEnter (hId? : Option Ident)
    (cs? : Option (Syntax.TSepArray `ipraCarry ","))
    (userLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) : TacticM Unit := do
  match hId?, cs?, userLs.isEmpty with
  | some hId, some cs, false =>
    evalTactic (← `(tactic| ipra_enter [$hId] with [$cs,*] using [$userLs,*]))
  | some hId, some cs, true =>
    evalTactic (← `(tactic| ipra_enter [$hId] with [$cs,*]))
  | some hId, none, false =>
    evalTactic (← `(tactic| ipra_enter [$hId] using [$userLs,*]))
  | some hId, none, true =>
    evalTactic (← `(tactic| ipra_enter [$hId]))
  | none, some cs, false =>
    evalTactic (← `(tactic| ipra_enter with [$cs,*] using [$userLs,*]))
  | none, some cs, true =>
    evalTactic (← `(tactic| ipra_enter with [$cs,*]))
  | none, none, false =>
    evalTactic (← `(tactic| ipra_enter using [$userLs,*]))
  | none, none, true =>
    evalTactic (← `(tactic| ipra_enter))

/-! ### Tactic 1: `ipra_sum_lin` Bounded Linear Sum-Induction Engine -/

private def findAutoSumBound (lhs rhs : Expr) : MetaM Expr := do
  let mut bnds : Array Expr := #[]
  for root in #[lhs, rhs] do
    let subs ← collectSubtermsTopDown shouldDescendArityN root
    for sub in subs do
      if let some (_, bnd, _) ← matchSumF? sub then
        if !(← isConstBound? bnd) then
          bnds ← pushUniqueTerm bnds bnd
      else if let some (_, bnd, _, _) ← matchSum2F? sub then
        if !(← isConstBound? bnd) then
          bnds ← pushUniqueTerm bnds bnd
  if bnds.isEmpty then
    throwError "ipra_sum_lin: no non-constant `sumF` / `sum2F` bound found in goal; specify `ipra_sum_lin on <bound>`"
  if bnds.size == 1 then
    return bnds[0]!
  -- Look for a bound `cand` such that every other bound is `cand`, `cand * _`, or `_ * cand`
  let mut matchesAll : Array Expr := #[]
  for cand in bnds do
    let mut ok := true
    for b in bnds do
      if ← isDefEqSafeSum cand b then
        continue
      let isMul ← match matchPTmMul? b with
        | some (p, q) => do pure ((← isDefEqSafeSum cand p) || (← isDefEqSafeSum cand q))
        | none => pure false
      if !isMul then
        ok := false
        break
    if ok then
      matchesAll := matchesAll.push cand
  if matchesAll.size == 1 then
    return matchesAll[0]!
  throwError "ipra_sum_lin: ambiguous sum bounds `{bnds.toList}` in goal; please specify `ipra_sum_lin on <bound>`"

private def collectZeroSumEqs (n Δ root : Expr) (userLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma))
    (goal : MVarId) : TacticM (Array Expr) := do
  let subs ← goal.withContext (collectSubtermsTopDown shouldDescendArityN root)
  let mut seen : Array Expr := #[]
  let mut eqs : Array Expr := #[]
  for orig in subs do
    let mut dup := false
    for s in seen do
      if ← goal.withContext (isDefEqSafeSum s orig) then
        dup := true
        break
    if dup then continue
    if let some (body, bnd, x) ← goal.withContext (matchSumF? orig) then
      if ← goal.withContext (isZeroPTm? bnd) then
        let pf ← goal.withContext do
          let raw ← mkAppOptM ``LeanProofs.IPRA.sum_zero
            #[some n, some Δ, some body, some x]
          pure raw
        let pf' ← castEqProof goal pf (some orig) none userLs
        seen := seen.push orig
        eqs := eqs.push pf'
        continue
      if let some (a, b) := matchPTmMul? bnd then
        if ← goal.withContext (isZeroPTm? a) then
          let pf ← goal.withContext do
            mkAppOptM ``LeanProofs.IPRA.SumTactics.sum_zero_mul_left
              #[some n, some Δ, some body, some b, some x]
          let pf' ← castEqProof goal pf (some orig) none userLs
          seen := seen.push orig
          eqs := eqs.push pf'
          continue
        if ← goal.withContext (isZeroPTm? b) then
          let pf ← goal.withContext do
            mkAppOptM ``LeanProofs.IPRA.SumTactics.sum_zero_mul_right
              #[some n, some Δ, some body, some a, some x]
          let pf' ← castEqProof goal pf (some orig) none userLs
          seen := seen.push orig
          eqs := eqs.push pf'
          continue
    if let some (body, bnd, p, q) ← goal.withContext (matchSum2F? orig) then
      if ← goal.withContext (isZeroPTm? bnd) then
        let pf ← goal.withContext do
          mkAppOptM ``LeanProofs.IPRA.sum2_zero #[some n, some Δ, some body, some p, some q]
        let pf' ← castEqProof goal pf (some orig) none userLs
        seen := seen.push orig
        eqs := eqs.push pf'
        continue
  return eqs

private def closeSumLinBaseGoal (baseGoal : MVarId) (isLe : Bool)
    (userLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) : TacticM Unit := do
  setGoals [baseGoal]
  let (baseGoal, n, Γ, φ) ← exposeGoalFormula baseGoal
  let (lhs0, rhs0) ← match matchLe? φ, matchFmEq? φ with
    | some p, _ => pure p
    | _, some p => pure p
    | _, _ => throwError "ipra_sum_lin: unexpected base goal formula `{φ}`"
  let zEqs1 ← collectZeroSumEqs n Γ lhs0 userLs baseGoal
  let zEqs2 ← collectZeroSumEqs n Γ rhs0 userLs baseGoal
  let allZEqs := zEqs1 ++ zEqs2
  let mut g := baseGoal
  let mut natIds : Array Ident := #[]
  for pf in allZEqs do
    let nm ← mkFreshUserName `_ipra_base_z
    let (ty, nPf) ← g.withContext do
      let nPf ← mkAppM ``LeanProofs.IPRA.natEq #[pf]
      let ty ← inferType nPf
      pure (ty, nPf)
    let g1 ← g.assert nm ty nPf
    let (_, g2) ← g1.intro1P
    g := g2
    natIds := natIds.push (mkIdent nm)
  setGoals [g]
  -- Fast certificate attempt (`le_of_comb 0` / `deriveNat` + norm + `ring`)
  let st ← saveState
  let fastClosed ← try
    if isLe then
      evalTactic (← `(tactic| refine LeanProofs.IPRA.le_of_comb 0 ?_ LeanProofs.IPRA.nn_zero))
    else
      evalTactic (← `(tactic| apply LeanProofs.IPRA.deriveNat))
    evalNormAt natIds
    if !natIds.isEmpty then
      let natLs ← natIds.mapM fun id => `(Lean.Parser.Tactic.simpLemma| $id:term)
      withOptions (fun o => o.setBool `linter.unusedSimpArgs false) do
        evalTactic (← `(tactic| simp (config := { failIfUnchanged := false }) only [$natLs,*]))
    evalTactic (← `(tactic| ring))
    pure (← getGoals).isEmpty
  catch _ =>
    pure false
  if fastClosed then return
  restoreState st
  -- Also assert the `Prf` equalities for `ipra_le!` / `ipra_alg` fallback
  let mut gFb ← getMainGoal
  let mut prfIds : Array Ident := #[]
  for pf in allZEqs do
    let nm ← mkFreshUserName `_ipra_base_prf
    let ty ← gFb.withContext (inferType pf)
    let g1 ← gFb.assert nm ty pf
    let (_, g2) ← g1.intro1P
    gFb := g2
    prfIds := prfIds.push (mkIdent nm)
  setGoals [gFb]
  try
    if isLe then
      let defLs ← gFb.withContext (splitDefSimpArgs userLs)
      if defLs.isEmpty then
        evalTactic (← `(tactic| ipra_le!))
      else
        evalTactic (← `(tactic| ipra_le! using [$defLs,*]))
    else
      if userLs.isEmpty then
        evalTactic (← `(tactic| ipra_alg))
      else
        evalTactic (← `(tactic| ipra_alg using [$userLs,*]))
    if (← getGoals).isEmpty then return
  catch _ => pure ()
  throwError "ipra_sum_lin: failed to close base goal `{φ}`"

private structure DeltaResult where
  pos? : Option Expr := none
  neg? : Option Expr := none
  eqs  : Array Expr := #[]

private def mkOneExpr (n : Expr) : MetaM Expr :=
  mkAppOptM ``LeanProofs.IPRA.one #[some n]

private def mkAddExpr (a b : Expr) : MetaM Expr :=
  mkAppM ``HAdd.hAdd #[a, b]

private def mkMulExpr (a b : Expr) : MetaM Expr :=
  mkAppM ``HMul.hMul #[a, b]

private def mkAddOpt (a? b? : Option Expr) : MetaM (Option Expr) := do
  match a?, b? with
  | none, none => return none
  | some a, none => return some a
  | none, some b => return some b
  | some a, some b => return some (← mkAddExpr a b)

private def mkMulLeftOpt (c : Expr) (x? : Option Expr) : MetaM (Option Expr) := do
  match x? with
  | none => return none
  | some x =>
    if ← isOnePTm? c then return some x
    if ← isOnePTm? x then return some c
    return some (← mkMulExpr c x)

private def mkMulRightOpt (x? : Option Expr) (c : Expr) : MetaM (Option Expr) := do
  match x? with
  | none => return none
  | some x =>
    if ← isOnePTm? c then return some x
    if ← isOnePTm? x then return some c
    return some (← mkMulExpr x c)

private def isVarZeroExpr (e : Expr) : Bool :=
  if e.isAppOfArity ``LeanProofs.ConciseIPRA.Syn.var 4 then
    finIdxOf? e.getAppArgs[3]! == some 0
  else
    false

private partial def computeDelta (n1 Δ tCur tNext : Expr)
    (userLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) (goal : MVarId) :
    TacticM DeltaResult := do
  -- Case 0: unchanged term
  if ← goal.withContext (isDefEqSafeSum tCur tNext) then
    return {}
  -- Case 1: `var 0` -> `succ (var 0)`
  if isVarZeroExpr tCur then
    if let some inner := matchPTmSucc? tNext then
      if isVarZeroExpr inner then
        return { pos? := some (← goal.withContext (mkOneExpr n1)) }
  -- Case 2: `succ a` -> `succ a'`
  if let (some a, some a') := (matchPTmSucc? tCur, matchPTmSucc? tNext) then
    return ← computeDelta n1 Δ a a' userLs goal
  -- Case 3: `a + b` -> `a' + b'`
  if let (some (a, b), some (a', b')) := (matchPTmAdd? tCur, matchPTmAdd? tNext) then
    let rA ← computeDelta n1 Δ a a' userLs goal
    let rB ← computeDelta n1 Δ b b' userLs goal
    return ← goal.withContext do
      pure {
        pos? := ← mkAddOpt rA.pos? rB.pos?
        neg? := ← mkAddOpt rA.neg? rB.neg?
        eqs  := rA.eqs ++ rB.eqs
      }
  -- Case 4: `a * b` -> `a' * b'`
  if let (some (a, b), some (a', b')) := (matchPTmMul? tCur, matchPTmMul? tNext) then
    if ← goal.withContext (isDefEqSafeSum a a') then
      let rB ← computeDelta n1 Δ b b' userLs goal
      return ← goal.withContext do
        pure {
          pos? := ← mkMulLeftOpt a rB.pos?
          neg? := ← mkMulLeftOpt a rB.neg?
          eqs  := rB.eqs
        }
    if ← goal.withContext (isDefEqSafeSum b b') then
      let rA ← computeDelta n1 Δ a a' userLs goal
      return ← goal.withContext do
        pure {
          pos? := ← mkMulRightOpt rA.pos? b
          neg? := ← mkMulRightOpt rA.neg? b
          eqs  := rA.eqs
        }
    let rA ← computeDelta n1 Δ a a' userLs goal
    let rB ← computeDelta n1 Δ b b' userLs goal
    if rA.neg?.isNone && rB.neg?.isNone then
      if let (some pA, some pB) := (rA.pos?, rB.pos?) then
        return ← goal.withContext do
          let t1 ← mkMulLeftOpt a (some pB)
          let t2 ← mkMulRightOpt (some pA) b
          let t3 ← mkMulRightOpt (some pA) pB
          let s12 ← mkAddOpt t1 t2
          let s123 ← mkAddOpt s12 t3
          pure { pos? := s123, neg? := none, eqs := rA.eqs ++ rB.eqs }
    -- non-monotone / mixed product delta fallback
    return { pos? := some tNext, neg? := some tCur }
  -- Case 5: `ap2 (sumF body) bnd x` -> `ap2 (sumF body') bnd' x'`
  if let (some (body, bnd, x), some (body', bnd', x')) ←
      goal.withContext (do pure (← matchSumF? tCur, ← matchSumF? tNext)) then
    if (← goal.withContext (isDefEqSafeSum body body')) &&
       (← goal.withContext (isDefEqSafeSum x x')) then
      if let some bndSuccInner := matchPTmSucc? bnd' then
        if ← goal.withContext (isDefEqSafeSum bnd bndSuccInner) then
          let rawEq ← goal.withContext do
            mkAppOptM ``LeanProofs.IPRA.sum_succ' #[some n1, some Δ, some body, some bnd, some x]
          let rawTerm ← goal.withContext do
            mkAppM ``LeanProofs.IPRA.inst2 #[body, bnd, x]
          let (termNorm, _) ← normTermFull goal rawTerm userLs
          let rhsRawWithCur ← goal.withContext (mkAddExpr tCur rawTerm)
          let pf ← castEqProof goal rawEq (some tNext) (some rhsRawWithCur) userLs
          return { pos? := some termNorm, neg? := none, eqs := #[pf] }
      if let (some (j, R), some (sj, R')) := (matchPTmMul? bnd, matchPTmMul? bnd') then
        if ← goal.withContext (isDefEqSafeSum R R') then
          if let some sjInner := matchPTmSucc? sj then
            if ← goal.withContext (isDefEqSafeSum j sjInner) then
              let rawEq ← goal.withContext do
                mkAppOptM ``LeanProofs.IPRA.SumTactics.sum_succ_mul_left
                  #[some n1, some Δ, some body, some j, some R, some x]
              let blockTerm ← goal.withContext do
                let offBody ← mkAppM ``LeanProofs.IPRA.offB #[body]
                let jR ← mkMulExpr j R
                let pJR ← mkAppM ``LeanProofs.IPRA.pairT #[jR, x]
                let sfOff ← mkAppM ``LeanProofs.IPRA.sumF #[offBody]
                mkAppM ``LeanProofs.IPRA.ap2 #[sfOff, R, pJR]
              let rhsRawWithCur ← goal.withContext (mkAddExpr tCur blockTerm)
              let pf ← castEqProof goal rawEq (some tNext) (some rhsRawWithCur) userLs
              return { pos? := some blockTerm, neg? := none, eqs := #[pf] }
      if let (some (R, j), some (R', sj)) := (matchPTmMul? bnd, matchPTmMul? bnd') then
        if ← goal.withContext (isDefEqSafeSum R R') then
          if let some sjInner := matchPTmSucc? sj then
            if ← goal.withContext (isDefEqSafeSum j sjInner) then
              let rawEq ← goal.withContext do
                mkAppOptM ``LeanProofs.IPRA.SumTactics.sum_mul_succ_right
                  #[some n1, some Δ, some body, some R, some j, some x]
              let blockTerm ← goal.withContext do
                let offBody ← mkAppM ``LeanProofs.IPRA.offB #[body]
                let rj ← mkMulExpr R j
                let pRJ ← mkAppM ``LeanProofs.IPRA.pairT #[rj, x]
                let sfOff ← mkAppM ``LeanProofs.IPRA.sumF #[offBody]
                mkAppM ``LeanProofs.IPRA.ap2 #[sfOff, R, pRJ]
              let rhsRawWithCur ← goal.withContext (mkAddExpr tCur blockTerm)
              let pf ← castEqProof goal rawEq (some tNext) (some rhsRawWithCur) userLs
              return { pos? := some blockTerm, neg? := none, eqs := #[pf] }
  -- Case 6: `ap3 (sum2F body) bnd p q` -> `ap3 (sum2F body') (succ bnd') p' q'`
  if let (some (body, bnd, p, q), some (body', bnd', p', q')) ←
      goal.withContext (do pure (← matchSum2F? tCur, ← matchSum2F? tNext)) then
    if (← goal.withContext (isDefEqSafeSum body body')) &&
       (← goal.withContext (isDefEqSafeSum p p')) &&
       (← goal.withContext (isDefEqSafeSum q q')) then
      if let some bndSuccInner := matchPTmSucc? bnd' then
        if ← goal.withContext (isDefEqSafeSum bnd bndSuccInner) then
          let rawEq ← goal.withContext do
            mkAppOptM ``LeanProofs.IPRA.sum2_succ
              #[some n1, some Δ, some body, some bnd, some p, some q]
          let rawTerm ← goal.withContext do
            mkAppM ``LeanProofs.IPRA.inst3 #[body, bnd, p, q]
          let (termNorm, _) ← normTermFull goal rawTerm userLs
          let rhsRawWithCur ← goal.withContext (mkAddExpr tCur rawTerm)
          let pf ← castEqProof goal rawEq (some tNext) (some rhsRawWithCur) userLs
          return { pos? := some termNorm, neg? := none, eqs := #[pf] }
  -- Case 7: General telescoping / point difference fallback
  return { pos? := some tNext, neg? := some tCur }

private def normalizeFmForSumLin (goal : MVarId) (fm : Expr)
    (userLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) : TacticM (Expr × Expr) := do
  let st ← saveState
  let origGoals ← getGoals
  try
    let (rhsMVar, pfMVar) ← goal.withContext do
      let fmTy ← inferType fm
      let rhsMVar ← mkFreshExprMVar fmTy
      let eqTy ← mkEq fm rhsMVar
      let pfMVar ← mkFreshExprMVar eqTy
      pure (rhsMVar, pfMVar)
    setGoals [pfMVar.mvarId!]
    withOptions (fun o => o.setBool `linter.unusedSimpArgs false) do
      evalTactic (← `(tactic|
        simp (config := { failIfUnchanged := false }) only [
          LeanProofs.IPRA.SumTactics.shift_zero,
          LeanProofs.IPRA.SumTactics.shift_one,
          LeanProofs.IPRA.SumTactics.shift_two,
          LeanProofs.IPRA.SumTactics.shift_num,
          $userLs,*];
        rfl))
    if (← getGoals).isEmpty then
      let fm' ← instantiateMVars rhsMVar
      let pf ← instantiateMVars pfMVar
      setGoals origGoals
      return (fm', pf)
    restoreState st
    return (fm, ← goal.withContext (mkEqRefl fm))
  catch _ =>
    restoreState st
    return (fm, ← goal.withContext (mkEqRefl fm))

private def tryAutoClosePointwiseAll (ptGoal : MVarId) : TacticM Bool := do
  let st ← saveState
  let ok ← try
    setGoals [ptGoal]
    let (_, n, Γ, phi) ← RewriteTactics.parsePrfGoal ptGoal
    if phi.isAppOfArity ``LeanProofs.ConciseIPRA.Fm.all 3 then
      evalTactic (← `(tactic| refine LeanProofs.ConciseIPRA.Prf.allI (LeanProofs.ConciseIPRA.Prf.impI ?_)))
      let gsInner ← getGoals
      if let [inner] := gsInner then
        let (_, _, _, innerPhi) ← RewriteTactics.parsePrfGoal inner
        let innerPhiW ← inner.withContext (instantiateMVars (← whnfR innerPhi))
        if let some (l, r) := matchFmEq? innerPhiW then
          if ← inner.withContext (isDefEqSafeSum l r) then
            evalTactic (← `(tactic| exact LeanProofs.ConciseIPRA.Prf.eqRefl _))
            return (← getGoals).isEmpty
        if let some (l, r) := matchLe? innerPhiW then
          if ← inner.withContext (isDefEqSafeSum l r) then
            evalTactic (← `(tactic| exact LeanProofs.IPRA.le_refl _))
            return (← getGoals).isEmpty
          if ← inner.withContext (isZeroPTm? l) then
            evalTactic (← `(tactic| exact LeanProofs.IPRA.zero_le _))
            return (← getGoals).isEmpty
    let _ := (n, Γ)
    pure false
  catch _ => pure false
  if ok then return true
  restoreState st
  return false

private def runSumLin (nOpt? : Option Term) (h? : Option Ident)
    (cs? : Option (Syntax.TSepArray `ipraCarry ","))
    (userLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) : TacticM Unit := do
  let g0 ← getMainGoal
  let rest ← getGoals
  let (g0, n, Γ, goalFm) ← exposeGoalFormula g0
  let (_, lhsGoal, rhsGoal) ← match matchLe? goalFm, matchFmEq? goalFm with
    | some (l, r), _ => pure (true, l, r)
    | _, some (l, r) => pure (false, l, r)
    | _, _ =>
      throwError "ipra_sum_lin: expected a `le lhs rhs` or `lhs ≐ rhs` goal, got `{goalFm}`"
  let targetN ← match nOpt? with
    | some tStx => g0.withContext do
      let ptmN := mkApp (mkConst ``LeanProofs.ConciseIPRA.PTm) n
      elabTermEnsuringType tStx ptmN
    | none => g0.withContext (findAutoSumBound lhsGoal rhsGoal)
  let nStx ← match nOpt? with
    | some tStx => pure tStx
    | none =>
      try
        g0.withContext do Lean.PrettyPrinter.delab targetN
      catch _ =>
        throwError "ipra_sum_lin: could not auto-delaborate bound `{targetN}`; please specify `ipra_sum_lin on <bound>`"
  setGoals [g0]
  InductTactics.runAutoInduct true nStx none #[]
  let gs ← getGoals
  let [baseGoal, stepGoal] := gs |
    throwError "ipra_sum_lin: expected two induction subgoals, got {gs.length}"
  -- Extract IH and relation kind cleanly before closing `baseGoal` (so `n` and `Γ` remain clean)
  let (_, n1, Δ, stepFm) ← RewriteTactics.parsePrfGoal stepGoal
  let stepFmW ← stepGoal.withContext (instantiateMVars (← whnfR stepFm))
  let (ltGuard, tail1, ihOrigFm, gammaShift, ihFm) ← stepGoal.withContext do
    let ΔW ← whnfR Δ
    match ΔW.getAppFn.constName?, ΔW.getAppArgs with
    | some ``List.cons, #[_, guard, tl1] =>
      let tl1W ← whnfR tl1
      match tl1W.getAppFn.constName?, tl1W.getAppArgs with
      | some ``List.cons, #[_, p, gammaSh] =>
        pure (guard, tl1, p, gammaSh, ← instantiateMVars (← whnfR p))
      | _, _ => throwError "ipra_sum_lin: unexpected step context `{ΔW}`"
    | _, _ => throwError "ipra_sum_lin: unexpected step context `{ΔW}`"
  let (isLe, lhsCur, rhsCur) ← match matchLe? ihFm, matchFmEq? ihFm with
    | some (l, r), _ => pure (true, l, r)
    | _, some (l, r) => pure (false, l, r)
    | _, _ => throwError "ipra_sum_lin: unexpected IH formula `{ihFm}`"
  let (lhsNext, rhsNext) ← match matchLe? stepFmW, matchFmEq? stepFmW with
    | some (l, r), _ => pure (l, r)
    | _, some (l, r) => pure (l, r)
    | _, _ => throwError "ipra_sum_lin: unexpected step formula `{stepFmW}`"
  -- Close base goal
  closeSumLinBaseGoal baseGoal isLe userLs
  -- Now work on `stepGoal`
  setGoals [stepGoal]
  let dL ← computeDelta n1 Δ lhsCur lhsNext userLs stepGoal
  let dR ← computeDelta n1 Δ rhsCur rhsNext userLs stepGoal
  let rawPtFm ← stepGoal.withContext do
    let zeroTerm ← mkAppOptM ``LeanProofs.ConciseIPRA.PTm.zero #[some n1]
    let ptL := (← mkAddOpt dL.pos? dR.neg?).getD zeroTerm
    let ptR := (← mkAddOpt dR.pos? dL.neg?).getD zeroTerm
    if isLe then
      mkAppM ``LeanProofs.IPRA.le #[ptL, ptR]
    else
      mkAppOptM ``LeanProofs.ConciseIPRA.Fm.eq
        #[some (mkConst ``LeanProofs.ConciseIPRA.PTm), some n1, some ptL, some ptR]
  let (ptFm, hPtEq) ← normalizeFmForSumLin stepGoal rawPtFm userLs
  -- Allocate the outer quantified pointwise goal in context `Γ` using `ltGuard` from `Δ`
  let hAllPtMVar ← g0.withContext do
    let impFm ← mkAppM ``LeanProofs.ConciseIPRA.Fm.imp #[ltGuard, ptFm]
    let allFm ← mkAppOptM ``LeanProofs.ConciseIPRA.Fm.all
      #[some (mkConst ``LeanProofs.ConciseIPRA.PTm), some n, some impFm]
    let allTy ← mkAppOptM ``LeanProofs.ConciseIPRA.Prf
      #[some (mkConst ``LeanProofs.ConciseIPRA.PTm), none,
        some (mkConst ``LeanProofs.ConciseIPRA.PRAAx), some n, some Γ, some allFm]
    mkFreshExprMVar allTy
  -- Close `stepGoal` algebraically using `ih := Prf.hyp1` and `hpt` from `hAllPtMVar`
  let mut gStep := stepGoal
  let hptRaw ← gStep.withContext do
    let ptmConst := mkConst ``LeanProofs.ConciseIPRA.PTm
    let praConst := mkConst ``LeanProofs.ConciseIPRA.PRAAx
    let allOpenPf ← mkAppM ``LeanProofs.ConciseIPRA.Prf.allOpen #[hAllPtMVar]
    let wk1Pf ← mkAppM ``LeanProofs.IPRA.BinderTactics.wkWith #[ihOrigFm, allOpenPf]
    let wk2Pf ← mkAppM ``LeanProofs.IPRA.BinderTactics.wkWith #[ltGuard, wk1Pf]
    let hyp0Pf ← mkAppOptM ``LeanProofs.ConciseIPRA.Prf.hyp0
      #[some ptmConst, none, some praConst, some n1, some tail1, some ltGuard]
    let impPf ← mkAppM ``LeanProofs.ConciseIPRA.Prf.impE #[wk2Pf, hyp0Pf]
    -- Transport back along `hPtEq : rawPtFm = ptFm` if `ptFm != rawPtFm`
    if ptFm == rawPtFm then
      pure impPf
    else
      let hPtEqSymm ← mkEqSymm hPtEq
      let prfConst ← mkAppOptM ``LeanProofs.ConciseIPRA.Prf
        #[some ptmConst, none, some praConst, some n1, some Δ]
      mkEqMP (← mkAppM ``congrArg #[prfConst, hPtEqSymm]) impPf
  let hptNm ← mkFreshUserName `_ipra_step_pt
  let (hptTy, ihNm, ihTy, ihPf) ← gStep.withContext do
    let hptTy ← inferType hptRaw
    let ptmConst := mkConst ``LeanProofs.ConciseIPRA.PTm
    let praConst := mkConst ``LeanProofs.ConciseIPRA.PRAAx
    let ihPf ← mkAppOptM ``LeanProofs.ConciseIPRA.Prf.hyp1
      #[some ptmConst, none, some praConst, some n1, some gammaShift, some ihOrigFm, some ltGuard]
    let ihTy ← inferType ihPf
    let ihNm ← mkFreshUserName `_ipra_step_ih
    pure (hptTy, ihNm, ihTy, ihPf)
  let gStep1 ← gStep.assert hptNm hptTy hptRaw
  let (_, gStep2) ← gStep1.intro1P
  let gStep3 ← gStep2.assert ihNm ihTy ihPf
  let (_, gStep4) ← gStep3.intro1P
  gStep := gStep4
  let mut eqIdents : Array Ident := #[]
  for eqPf in (dL.eqs ++ dR.eqs) do
    let nm ← mkFreshUserName `_ipra_step_eq
    let (nTy, nEqPf) ← gStep.withContext do
      let nEqPf ← mkAppM ``LeanProofs.IPRA.natEq #[eqPf]
      pure (← inferType nEqPf, nEqPf)
    let ga ← gStep.assert nm nTy nEqPf
    let (_, gb) ← ga.intro1P
    gStep := gb
    eqIdents := eqIdents.push (mkIdent nm)
  setGoals [gStep]
  let ihId := mkIdent ihNm
  let hptId := mkIdent hptNm
  try
    if isLe then
      evalTactic (← `(tactic| refine LeanProofs.IPRA.le_of_comb
        (LeanProofs.IPRA.sl $ihId + LeanProofs.IPRA.sl $hptId) ?_
        (LeanProofs.IPRA.nn_add (LeanProofs.IPRA.nn_sl $ihId) (LeanProofs.IPRA.nn_sl $hptId))))
      evalNormAt eqIdents
      if !eqIdents.isEmpty then
        let eqLs ← eqIdents.mapM fun id => `(Lean.Parser.Tactic.simpLemma| $id:term)
        withOptions (fun o => o.setBool `linter.unusedSimpArgs false) do
          evalTactic (← `(tactic| simp (config := { failIfUnchanged := false }) only [$eqLs,*]))
        evalNormAt #[]
      evalTactic (← `(tactic| ring))
    else
      let nh1Nm ← mkFreshUserName `_ipra_nh1
      let nh2Nm ← mkFreshUserName `_ipra_nh2
      let nh1Id := mkIdent nh1Nm
      let nh2Id := mkIdent nh2Nm
      evalTactic (← `(tactic| have $nh1Id:ident := LeanProofs.IPRA.natEq $ihId))
      evalTactic (← `(tactic| have $nh2Id:ident := LeanProofs.IPRA.natEq $hptId))
      evalTactic (← `(tactic| apply LeanProofs.IPRA.deriveNat))
      let allNormIds := #[nh1Id, nh2Id] ++ eqIdents
      evalNormAt allNormIds
      if !eqIdents.isEmpty then
        let eqLs ← eqIdents.mapM fun id => `(Lean.Parser.Tactic.simpLemma| $id:term)
        withOptions (fun o => o.setBool `linter.unusedSimpArgs false) do
          evalTactic (← `(tactic| simp (config := { failIfUnchanged := false }) only [$eqLs,*] at $nh1Id $nh2Id ⊢))
        evalNormAt #[nh1Id, nh2Id]
      evalTactic (← `(tactic|
        first
          | (ring; done)
          | (linear_combination ($nh1Id); done)
          | (linear_combination ($nh2Id); done)
          | (linear_combination ($nh1Id + $nh2Id); done)))
    unless (← getGoals).isEmpty do
      let gRem ← getMainGoal
      throwError "ipra_sum_lin: step algebraic closure left unsolved goal:\n{gRem}"
  catch e =>
    let msg ← do
      try
        let gs ← getGoals
        if let some gRem := gs.head? then
          pure m!"{e.toMessageData}\nRemaining goal:\n{gRem}"
        else pure e.toMessageData
      catch _ => pure e.toMessageData
    throwError "ipra_sum_lin: failed to close step goal ({msg})"
  -- Finally, close trivial pointwise goal or enter with `ipra_enter`
  let ptMVar := hAllPtMVar.mvarId!
  if h?.isNone && cs?.isNone then
    if ← tryAutoClosePointwiseAll ptMVar then
      setGoals (rest.drop 1)
      return
  setGoals [ptMVar]
  let hId := h?.getD (mkIdent `_hi)
  evalIpraEnter (some hId) cs? userLs
  let remPt ← getGoals
  setGoals (remPt ++ rest.drop 1)

/-! ### Tactic 2: `ipra_sum_unfold` and `ipra_sum_unfold!` -/

private def matchSingleUnfoldRedex? (n ctx orig : Expr)
    (userLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) (goal : MVarId) :
    TacticM (Option Expr) := do
  if let some (body, bnd, x) ← goal.withContext (matchSumF? orig) then
    if ← goal.withContext (isZeroPTm? bnd) then
      let pf ← goal.withContext do
        mkAppOptM ``LeanProofs.IPRA.sum_zero #[some n, some ctx, some body, some x]
      return some (← castEqProof goal pf (some orig) none userLs)
    if ← goal.withContext (isOnePTm? bnd) then
      let pf ← goal.withContext do
        mkAppOptM ``LeanProofs.IPRA.sum_singleton #[some n, some ctx, some body, some x]
      return some (← castEqProof goal pf (some orig) none userLs)
    if ← goal.withContext (isTwoPTm? bnd) then
      let pf ← goal.withContext do
        mkAppOptM ``LeanProofs.IPRA.sum_two_terms #[some n, some ctx, some body, some x]
      return some (← castEqProof goal pf (some orig) none userLs)
    if let some (a, b) := matchPTmMul? bnd then
      if ← goal.withContext (isZeroPTm? a) then
        let pf ← goal.withContext do
          mkAppOptM ``LeanProofs.IPRA.SumTactics.sum_zero_mul_left
            #[some n, some ctx, some body, some b, some x]
        return some (← castEqProof goal pf (some orig) none userLs)
      if ← goal.withContext (isZeroPTm? b) then
        let pf ← goal.withContext do
          mkAppOptM ``LeanProofs.IPRA.SumTactics.sum_zero_mul_right
            #[some n, some ctx, some body, some a, some x]
        return some (← castEqProof goal pf (some orig) none userLs)
    if let some bndInner := matchPTmSucc? bnd then
      let pf ← goal.withContext do
        mkAppOptM ``LeanProofs.IPRA.sum_succ' #[some n, some ctx, some body, some bndInner, some x]
      return some (← castEqProof goal pf (some orig) none userLs)
    if body.isAppOfArity ``LeanProofs.ConciseIPRA.PTm.zero 1 then
      let pf ← goal.withContext do
        mkAppOptM ``LeanProofs.IPRA.sum_zeroB #[some n, some ctx, some bnd, some x]
      return some (← castEqProof goal pf (some orig) none userLs)
    if body.isAppOfArity ``LeanProofs.IPRA.one 1 then
      let pf ← goal.withContext do
        mkAppOptM ``LeanProofs.IPRA.sum_one_body #[some n, some ctx, some bnd, some x]
      return some (← castEqProof goal pf (some orig) none userLs)
    if body.isAppOfArity ``LeanProofs.ConciseIPRA.Syn.var 4 then
      if finIdxOf? body.getAppArgs[3]! == some 1 then
        let isSameParam ← goal.withContext (isDefEqSafeSum bnd x)
        if !isSameParam then
          let pf ← goal.withContext do
            mkAppOptM ``LeanProofs.IPRA.sum_const_param #[some n, some ctx, some bnd, some x]
          return some (← castEqProof goal pf (some orig) none userLs)
        else
          let pf ← goal.withContext do
            mkAppOptM ``LeanProofs.IPRA.sum_const_param #[some n, some ctx, some bnd, some x]
          return some (← castEqProof goal pf (some orig) none userLs)
    if body.isAppOfArity ``LeanProofs.IPRA.addBody 2 then
      let ba := body.getAppArgs
      let pf ← goal.withContext do
        mkAppOptM ``LeanProofs.IPRA.sum_add #[some n, some ctx, some ba[0]!, some ba[1]!, some bnd, some x]
      return some (← castEqProof goal pf (some orig) none userLs)
  if let some (body, bnd, x) ← goal.withContext (matchProdF? orig) then
    if ← goal.withContext (isZeroPTm? bnd) then
      let pf ← goal.withContext do
        mkAppOptM ``LeanProofs.IPRA.prod_zero #[some n, some ctx, some body, some x]
      return some (← castEqProof goal pf (some orig) none userLs)
    if ← goal.withContext (isOnePTm? bnd) then
      let pf ← goal.withContext do
        mkAppOptM ``LeanProofs.IPRA.SumTactics.prod_singleton #[some n, some ctx, some body, some x]
      return some (← castEqProof goal pf (some orig) none userLs)
    if ← goal.withContext (isTwoPTm? bnd) then
      let pf ← goal.withContext do
        mkAppOptM ``LeanProofs.IPRA.SumTactics.prod_two_terms #[some n, some ctx, some body, some x]
      return some (← castEqProof goal pf (some orig) none userLs)
    if let some (a, b) := matchPTmMul? bnd then
      if ← goal.withContext (isZeroPTm? a) then
        let pf ← goal.withContext do
          mkAppOptM ``LeanProofs.IPRA.SumTactics.prod_zero_mul_left
            #[some n, some ctx, some body, some b, some x]
        return some (← castEqProof goal pf (some orig) none userLs)
      if ← goal.withContext (isZeroPTm? b) then
        let pf ← goal.withContext do
          mkAppOptM ``LeanProofs.IPRA.SumTactics.prod_zero_mul_right
            #[some n, some ctx, some body, some a, some x]
        return some (← castEqProof goal pf (some orig) none userLs)
    if let some bndInner := matchPTmSucc? bnd then
      let pf ← goal.withContext do
        mkAppOptM ``LeanProofs.IPRA.SumTactics.prod_succ'
          #[some n, some ctx, some body, some bndInner, some x]
      return some (← castEqProof goal pf (some orig) none userLs)
    if body.isAppOfArity ``LeanProofs.IPRA.one 1 then
      let pf ← goal.withContext do
        mkAppOptM ``LeanProofs.IPRA.prod_one #[some n, some ctx, some bnd, some x]
      return some (← castEqProof goal pf (some orig) none userLs)
  if let some (body, bnd, p, q) ← goal.withContext (matchSum2F? orig) then
    if ← goal.withContext (isZeroPTm? bnd) then
      let pf ← goal.withContext do
        mkAppOptM ``LeanProofs.IPRA.sum2_zero #[some n, some ctx, some body, some p, some q]
      return some (← castEqProof goal pf (some orig) none userLs)
    if let some bndInner := matchPTmSucc? bnd then
      let pf ← goal.withContext do
        mkAppOptM ``LeanProofs.IPRA.sum2_succ #[some n, some ctx, some body, some bndInner, some p, some q]
      return some (← castEqProof goal pf (some orig) none userLs)
  if let some (body, bnd, p, q) ← goal.withContext (matchProd2F? orig) then
    if ← goal.withContext (isZeroPTm? bnd) then
      let pf ← goal.withContext do
        mkAppOptM ``LeanProofs.IPRA.prod2_zero #[some n, some ctx, some body, some p, some q]
      return some (← castEqProof goal pf (some orig) none userLs)
    if let some bndInner := matchPTmSucc? bnd then
      let pf ← goal.withContext do
        mkAppOptM ``LeanProofs.IPRA.prod2_succ #[some n, some ctx, some body, some bndInner, some p, some q]
      return some (← castEqProof goal pf (some orig) none userLs)
  return none

private def runSumUnfold (atHyp? : Option Ident)
    (userLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) : TacticM Unit := do
  let g0 ← getMainGoal
  let (g1, n, Γ, targetFm) ← match atHyp? with
    | none => exposeGoalFormula g0
    | some hypId =>
      let (_, n, Γ, _) ← RewriteTactics.parsePrfGoal g0
      let (g1, hφ) ← exposeHypFormula g0 hypId n Γ
      pure (g1, n, Γ, hφ)
  let subs ← g1.withContext (collectSubtermsTopDown shouldDescendArityN targetFm)
  let mut seen : Array Expr := #[]
  let mut applied : Nat := 0
  for orig in subs do
    let mut dup := false
    for s in seen do
      if ← g1.withContext (isDefEqSafeSum s orig) then
        dup := true
        break
    if dup then continue
    let curG ← getMainGoal
    if let some pf ← matchSingleUnfoldRedex? n Γ orig userLs curG then
      seen := seen.push orig
      if ← applyEqRewriteExpr atHyp? pf userLs then
        applied := applied + 1
  if applied == 0 then
    throwError "ipra_sum_unfold: no bounded sum or product redex found"
  if atHyp?.isNone then
    tryAutoCloseAfterSumRw

private partial def collectNestedUnfolds (n Γ orig : Expr) (fuel : Nat)
    (userLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) (goal : MVarId) :
    TacticM (Array Expr) := do
  if fuel == 0 then return #[]
  let some pf ← matchSingleUnfoldRedex? n Γ orig userLs goal | return #[]
  let mut out := #[pf]
  -- If it was a `succ` peel, keep unfolding the inner `sum`/`prod` prefix
  let innerNext? ← goal.withContext do
    if let some (body, bnd, x) ← matchSumF? orig then
      if let some bndInner := matchPTmSucc? bnd then
        if !(← isZeroPTm? bndInner) then
          return some (← mkAppM ``LeanProofs.IPRA.ap2
            #[← mkAppM ``LeanProofs.IPRA.sumF #[body], bndInner, x])
    if let some (body, bnd, x) ← matchProdF? orig then
      if let some bndInner := matchPTmSucc? bnd then
        if !(← isZeroPTm? bndInner) then
          return some (← mkAppM ``LeanProofs.IPRA.ap2
            #[← mkAppM ``LeanProofs.IPRA.prodF #[body], bndInner, x])
    if let some (body, bnd, p, q) ← matchSum2F? orig then
      if let some bndInner := matchPTmSucc? bnd then
        if !(← isZeroPTm? bndInner) then
          return some (← mkAppM ``LeanProofs.IPRA.ap3
            #[← mkAppM ``LeanProofs.IPRA.sum2F #[body], bndInner, p, q])
    if let some (body, bnd, p, q) ← matchProd2F? orig then
      if let some bndInner := matchPTmSucc? bnd then
        if !(← isZeroPTm? bndInner) then
          return some (← mkAppM ``LeanProofs.IPRA.ap3
            #[← mkAppM ``LeanProofs.IPRA.prod2F #[body], bndInner, p, q])
    return none
  if let some nextOrig := innerNext? then
    let more ← collectNestedUnfolds n Γ nextOrig (fuel - 1) userLs goal
    out := out ++ more
  return out

private def runSumUnfoldBang (w? : Option (TSyntax `ipraWithClause))
    (userLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) : TacticM Unit := do
  let (withTerms?, includeCtx) := parseIpraWithClauseLocal w?
  let g0 ← getMainGoal
  let (g1, n, Γ, φ) ← exposeGoalFormula g0
  let mut scanRoots : Array Expr := #[φ]
  if let some hs := withTerms? then
    let extraFms ← g1.withContext do
      hs.filterMapM fun hStx => do
        try
          let h ← elabTerm hStx none
          let hφ ← RewriteTactics.checkPrfExpr m!"hint `{hStx}`" h n Γ
          instantiateMVars (← whnfR hφ)
        catch _ => pure none
    scanRoots := scanRoots ++ extraFms
  else if includeCtx then
    let lctxFms ← g1.withContext do
      let mut out : Array Expr := #[]
      for ldecl in ← getLCtx do
        if !ldecl.isImplementationDetail && !ldecl.binderInfo.isInstImplicit then
          try
            let hφ ← RewriteTactics.checkPrfExpr m!"hyp `{ldecl.userName}`" ldecl.toExpr n Γ
            out := out.push (← instantiateMVars (← whnfR hφ))
          catch _ => pure ()
      pure out
    scanRoots := scanRoots ++ lctxFms
  let mut seen : Array Expr := #[]
  let mut unfoldPfs : Array Expr := #[]
  for root in scanRoots do
    let subs ← g1.withContext (collectSubtermsTopDown shouldDescendArityN root)
    for orig in subs do
      let mut dup := false
      for s in seen do
        if ← g1.withContext (isDefEqSafeSum s orig) then
          dup := true
          break
      if dup then continue
      let pfs ← collectNestedUnfolds n Γ orig 4 userLs g1
      if !pfs.isEmpty then
        seen := seen.push orig
        unfoldPfs := unfoldPfs ++ pfs
  let mut g := g1
  let mut eqIdents : Array Ident := #[]
  for pf in unfoldPfs do
    let nm ← mkFreshUserName `_ipra_unf
    let ty ← g.withContext (inferType pf)
    let gA ← g.assert nm ty pf
    let (_, gB) ← gA.intro1P
    g := gB
    eqIdents := eqIdents.push (mkIdent nm)
  setGoals [g]
  let isOrderGoal := (matchLe? φ).isSome || (matchLt? φ).isSome
  let isZleGoal := φ.isAppOfArity ``LeanProofs.IPRA.zle 3
  if isOrderGoal || isZleGoal then
    let defLs ← g.withContext (splitDefSimpArgs userLs)
    if let some hs := withTerms? then
      if includeCtx then
        -- `with [*, hs]`: assert `hs` so `ipra_le!` / `ipra_zle!` sees context + `unfoldPfs` + `hs`
        let mut gAll := g
        for hStx in hs do
          let (nm, hTy, hVal) ← gAll.withContext do
            let v ← elabTerm hStx none
            pure (← mkFreshUserName `_ipra_hint, ← inferType v, v)
          let gA ← gAll.assert nm hTy hVal
          let (_, gB) ← gA.intro1P
          gAll := gB
        setGoals [gAll]
        if isZleGoal then
          if defLs.isEmpty then evalTactic (← `(tactic| ipra_zle!))
          else evalTactic (← `(tactic| ipra_zle! using [$defLs,*]))
        else
          if defLs.isEmpty then evalTactic (← `(tactic| ipra_le!))
          else evalTactic (← `(tactic| ipra_le! using [$defLs,*]))
      else
        let mut allWithTerms : Array Term := eqIdents.map (fun id => (id : Term))
        allWithTerms := allWithTerms ++ hs
        if isZleGoal then
          if defLs.isEmpty then evalTactic (← `(tactic| ipra_zle! with [$allWithTerms,*]))
          else evalTactic (← `(tactic| ipra_zle! with [$allWithTerms,*] using [$defLs,*]))
        else
          if defLs.isEmpty then evalTactic (← `(tactic| ipra_le! with [$allWithTerms,*]))
          else evalTactic (← `(tactic| ipra_le! with [$allWithTerms,*] using [$defLs,*]))
    else
      if isZleGoal then
        if defLs.isEmpty then evalTactic (← `(tactic| ipra_zle!))
        else evalTactic (← `(tactic| ipra_zle! using [$defLs,*]))
      else
        if defLs.isEmpty then evalTactic (← `(tactic| ipra_le!))
        else evalTactic (← `(tactic| ipra_le! using [$defLs,*]))
  else
    match withTerms? with
    | none =>
      if userLs.isEmpty then evalTactic (← `(tactic| ipra_alg))
      else evalTactic (← `(tactic| ipra_alg using [$userLs,*]))
    | some hs =>
      if includeCtx then
        if userLs.isEmpty then evalTactic (← `(tactic| ipra_alg with [*, $hs,*]))
        else evalTactic (← `(tactic| ipra_alg with [*, $hs,*] using [$userLs,*]))
      else
        let mut allWithTerms : Array Term := eqIdents.map (fun id => (id : Term))
        allWithTerms := allWithTerms ++ hs
        if userLs.isEmpty then evalTactic (← `(tactic| ipra_alg with [$allWithTerms,*]))
        else evalTactic (← `(tactic| ipra_alg with [$allWithTerms,*] using [$userLs,*]))

/-! ### Tactic 3: `ipra_sum_split`, `ipra_prod_split`, and `ipra_sum_cut` -/

private def runSplitTactic (isProd : Bool) (hOpt? : Option Term)
    (mkOpt? : Option (Term × Term)) (atHyp? : Option Ident) : TacticM Unit := do
  let g0 ← getMainGoal
  let (g1, n, Γ, targetFm) ← match atHyp? with
    | none => exposeGoalFormula g0
    | some hypId =>
      let (_, n, Γ, _) ← RewriteTactics.parsePrfGoal g0
      let (g1, hφ) ← exposeHypFormula g0 hypId n Γ
      pure (g1, n, Γ, hφ)
  let subs ← g1.withContext (collectSubtermsTopDown shouldDescendArityN targetFm)
  let matchFn (e : Expr) := if isProd then matchProdF? e else matchSumF? e
  let mut applied : Nat := 0
  let mut seen : Array Expr := #[]
  match hOpt?, mkOpt? with
  | none, none =>
    for orig in subs do
      let mut dup := false
      for s in seen do
        if ← g1.withContext (isDefEqSafeSum s orig) then dup := true; break
      if dup then continue
      let curG ← getMainGoal
      if let some (body, bnd, x) ← curG.withContext (matchFn orig) then
        if let some (M, K) := matchPTmAdd? bnd then
          let thm := if isProd then ``LeanProofs.IPRA.prod_split_at else ``LeanProofs.IPRA.sum_split
          let pf ← curG.withContext do mkAppOptM thm #[some n, some Γ, some body, some M, some K, some x]
          let pf' ← castEqProof curG pf (some orig) none #[]
          seen := seen.push orig
          if ← applyEqRewriteExpr atHyp? pf' #[] then
            applied := applied + 1
  | some hStx, none =>
    let (hExpr, hφ) ← g1.withContext do
      let e ← elabTerm hStx none
      let φ ← RewriteTactics.checkPrfExpr m!"split witness `{hStx}`" e n Γ
      pure (e, ← instantiateMVars (← whnfR φ))
    if let some (nTarget, rhsH) := matchFmEq? hφ then
      let some (M, K) := matchPTmAdd? rhsH |
        throwError "ipra_{if isProd then "prod" else "sum"}_split: expected equality `N ≐ M + K`, got `{hφ}`"
      for orig in subs do
        let mut dup := false
        for s in seen do
          if ← g1.withContext (isDefEqSafeSum s orig) then dup := true; break
        if dup then continue
        let curG ← getMainGoal
        if let some (body, bnd, x) ← curG.withContext (matchFn orig) then
          if ← curG.withContext (isDefEqSafeSum bnd nTarget) then
            let thm := if isProd then ``LeanProofs.IPRA.SumTactics.prod_split_of_eq
                       else ``LeanProofs.IPRA.SumTactics.sum_split_of_eq
            let pf ← curG.withContext do
              mkAppOptM thm #[some n, some Γ, some body, some nTarget, some M, some K, some x, some hExpr]
            let pf' ← castEqProof curG pf (some orig) none #[]
            seen := seen.push orig
            if ← applyEqRewriteExpr atHyp? pf' #[] then
              applied := applied + 1
    else if let some (M, nTarget) := matchLe? hφ then
      for orig in subs do
        let mut dup := false
        for s in seen do
          if ← g1.withContext (isDefEqSafeSum s orig) then dup := true; break
        if dup then continue
        let curG ← getMainGoal
        if let some (body, bnd, x) ← curG.withContext (matchFn orig) then
          if ← curG.withContext (isDefEqSafeSum bnd nTarget) then
            let thm := if isProd then ``LeanProofs.IPRA.SumTactics.prod_split_of_le
                       else ``LeanProofs.IPRA.SumTactics.sum_split_of_le
            let pf ← curG.withContext do
              mkAppOptM thm #[some n, some Γ, some body, some nTarget, some M, some x, some hExpr]
            let pf' ← castEqProof curG pf (some orig) none #[]
            seen := seen.push orig
            if ← applyEqRewriteExpr atHyp? pf' #[] then
              applied := applied + 1
    else
      throwError "ipra_{if isProd then "prod" else "sum"}_split: expected `N ≐ M + K` or `le M N`, got `{hφ}`"
  | none, some (mStx, kStx) =>
    let (mExpr, kExpr) ← g1.withContext do
      let ptmN := mkApp (mkConst ``LeanProofs.ConciseIPRA.PTm) n
      pure (← elabTermEnsuringType mStx ptmN, ← elabTermEnsuringType kStx ptmN)
    let rhsSum ← g1.withContext (mkAddExpr mExpr kExpr)
    let mut candBounds : Array Expr := #[]
    for orig in subs do
      if let some (_, bnd, _) ← g1.withContext (matchFn orig) then
        if !(← g1.withContext (isConstBound? bnd)) then
          candBounds ← g1.withContext (pushUniqueTerm candBounds bnd)
    if candBounds.isEmpty then
      for orig in subs do
        if let some (_, bnd, _) ← g1.withContext (matchFn orig) then
          candBounds ← g1.withContext (pushUniqueTerm candBounds bnd)
    let mut provedSplit? : Option (Expr × Expr) := none
    let st ← saveState
    let origGoals ← getGoals
    for bnd in candBounds do
      let trySt ← saveState
      let ok ← try
        let eqTy ← g1.withContext do
          let fm ← mkAppOptM ``LeanProofs.ConciseIPRA.Fm.eq
            #[some (mkConst ``LeanProofs.ConciseIPRA.PTm), some n, some bnd, some rhsSum]
          mkAppOptM ``LeanProofs.ConciseIPRA.Prf
            #[some (mkConst ``LeanProofs.ConciseIPRA.PTm), none,
              some (mkConst ``LeanProofs.ConciseIPRA.PRAAx), some n, some Γ, some fm]
        let mvar ← g1.withContext (mkFreshExprMVar eqTy)
        setGoals [mvar.mvarId!]
        evalTactic (← `(tactic| ipra_alg))
        if (← getGoals).isEmpty then
          provedSplit? := some (bnd, ← instantiateMVars mvar)
          pure true
        else pure false
      catch _ => pure false
      if ok then break
      restoreState trySt
    restoreState st
    setGoals origGoals
    let some (nTarget, hEq) := provedSplit? |
      throwError "ipra_{if isProd then "prod" else "sum"}_split: could not match `{mStx} + {kStx}` to any bound in `{candBounds.toList}`"
    for orig in subs do
      let mut dup := false
      for s in seen do
        if ← g1.withContext (isDefEqSafeSum s orig) then dup := true; break
      if dup then continue
      let curG ← getMainGoal
      if let some (body, bnd, x) ← curG.withContext (matchFn orig) then
        if ← curG.withContext (isDefEqSafeSum bnd nTarget) then
          let thm := if isProd then ``LeanProofs.IPRA.SumTactics.prod_split_of_eq
                     else ``LeanProofs.IPRA.SumTactics.sum_split_of_eq
          let pf ← curG.withContext do
            mkAppOptM thm #[some n, some Γ, some body, some nTarget, some mExpr, some kExpr, some x, some hEq]
          let pf' ← castEqProof curG pf (some orig) none #[]
          seen := seen.push orig
          if ← applyEqRewriteExpr atHyp? pf' #[] then
            applied := applied + 1
  | some _, some _ =>
    throwUnsupportedSyntax
  if applied == 0 then
    throwError "ipra_{if isProd then "prod" else "sum"}_split: no matching split target found"
  if atHyp?.isNone then
    tryAutoCloseAfterSumRw

private def runSumCut (fromOpt? : Option Term) (h? : Option Ident)
    (cs? : Option (Syntax.TSepArray `ipraCarry ","))
    (userLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) : TacticM Unit := do
  let g0 ← getMainGoal
  let rest ← getGoals
  let (g1, n, Γ, φ) ← exposeGoalFormula g0
  let some (lhs, rhs) := matchFmEq? φ |
    throwError "ipra_sum_cut: expected `ap2 (sumF g) N x ≐ ap2 (sumF g) M x`, got `{φ}`"
  let (some (g1B, N, x1), some (g2B, M, x2)) ← g1.withContext (do pure (← matchSumF? lhs, ← matchSumF? rhs)) |
    throwError "ipra_sum_cut: expected bounded sums on both sides, got `{φ}`"
  unless (← g1.withContext (isDefEqSafeSum g1B g2B)) &&
         (← g1.withContext (isDefEqSafeSum x1 x2)) do
    throwError "ipra_sum_cut: sum body or parameter mismatch between `{lhs}` and `{rhs}`"
  setGoals [g1]
  match fromOpt? with
  | some hMNStx =>
    let hId := h?.getD (mkIdent `_hi)
    evalTactic (← `(tactic| refine LeanProofs.IPRA.SumTactics.sum_cut_at_bounded _ $hMNStx ?_))
    evalIpraEnter (some hId) cs? userLs
  | none =>
    let mut useDirectAdd := false
    if h?.isNone then
      if let some (M', _) := matchPTmAdd? N then
        if ← g1.withContext (isDefEqSafeSum M M') then
          useDirectAdd := true
    if useDirectAdd then
      evalTactic (← `(tactic| refine LeanProofs.IPRA.sum_cut_add _ _ _ _ ?_))
      evalIpraEnter none cs? userLs
    else
      -- Derive `le M N` automatically via `ipra_le!`
      let hMN ← g1.withContext do
        let leFm ← mkAppM ``LeanProofs.IPRA.le #[M, N]
        let leTy ← mkAppOptM ``LeanProofs.ConciseIPRA.Prf
          #[some (mkConst ``LeanProofs.ConciseIPRA.PTm), none,
            some (mkConst ``LeanProofs.ConciseIPRA.PRAAx), some n, some Γ, some leFm]
        mkFreshExprMVar leTy
      setGoals [hMN.mvarId!]
      let st ← saveState
      let okLe ← try
        let defLs ← g1.withContext (splitDefSimpArgs userLs)
        if defLs.isEmpty then evalTactic (← `(tactic| ipra_le!))
        else evalTactic (← `(tactic| ipra_le! using [$defLs,*]))
        pure (← getGoals).isEmpty
      catch _ => pure false
      unless okLe do
        restoreState st
        throwError "ipra_sum_cut: could not prove `le ({M}) ({N})`; pass `ipra_sum_cut from <proof>`"
      let hMNPf ← instantiateMVars hMN
      let hId := h?.getD (mkIdent `_hi)
      let tmpNm ← mkFreshUserName `_ipra_cut_le
      let g1' ← g1.assert tmpNm (← g1.withContext (inferType hMNPf)) hMNPf
      let (_, g2) ← g1'.intro1P
      let tmpId := mkIdent tmpNm
      setGoals [g2]
      evalTactic (← `(tactic| refine LeanProofs.IPRA.SumTactics.sum_cut_at_bounded _ $tmpId ?_))
      evalIpraEnter (some hId) cs? userLs
  let rem ← getGoals
  setGoals (rem ++ rest.drop 1)

/-! ### Tactic 4: `ipra_sum_shift` -/

private def runSumShift (hOpt? : Option Term) (atHyp? : Option Ident)
    (userLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) : TacticM Unit := do
  let g0 ← getMainGoal
  let (g1, n, Γ, targetFm) ← match atHyp? with
    | none => exposeGoalFormula g0
    | some hypId =>
      let (_, n, Γ, _) ← RewriteTactics.parsePrfGoal g0
      let (g1, hφ) ← exposeHypFormula g0 hypId n Γ
      pure (g1, n, Γ, hφ)
  let subs ← g1.withContext (collectSubtermsTopDown shouldDescendArityN targetFm)
  let mut applied : Nat := 0
  let mut seen : Array Expr := #[]
  match hOpt? with
  | none =>
    for orig in subs do
      let mut dup := false
      for s in seen do
        if ← g1.withContext (isDefEqSafeSum s orig) then dup := true; break
      if dup then continue
      let curG ← getMainGoal
      if let some (body, bnd, x) ← curG.withContext (matchSumF? orig) then
        if let some M := matchPTmSucc? bnd then
          let pf ← curG.withContext do
            mkAppOptM ``LeanProofs.IPRA.sum_shift #[some n, some Γ, some body, some M, some x]
          let pf' ← castEqProof curG pf (some orig) none userLs
          seen := seen.push orig
          if ← applyEqRewriteExpr atHyp? pf' userLs then
            applied := applied + 1
  | some hStx =>
    let (hExpr, hφ) ← g1.withContext do
      let e ← elabTerm hStx none
      let φ ← RewriteTactics.checkPrfExpr m!"shift equation `{hStx}`" e n Γ
      pure (e, ← instantiateMVars (← whnfR φ))
    let some (nTarget, rhsH) := matchFmEq? hφ |
      throwError "ipra_sum_shift: expected `N ≐ succ M`, got `{hφ}`"
    let some M := matchPTmSucc? rhsH |
      throwError "ipra_sum_shift: expected `N ≐ succ M`, got `{hφ}`"
    for orig in subs do
      let mut dup := false
      for s in seen do
        if ← g1.withContext (isDefEqSafeSum s orig) then dup := true; break
      if dup then continue
      let curG ← getMainGoal
      if let some (body, bnd, x) ← curG.withContext (matchSumF? orig) then
        if ← curG.withContext (isDefEqSafeSum bnd nTarget) then
          let pf ← curG.withContext do
            mkAppOptM ``LeanProofs.IPRA.SumTactics.sum_shift_of_eq
              #[some n, some Γ, some body, some nTarget, some M, some x, some hExpr]
          let pf' ← castEqProof curG pf (some orig) none userLs
          seen := seen.push orig
          if ← applyEqRewriteExpr atHyp? pf' userLs then
            applied := applied + 1
  if applied == 0 then
    throwError "ipra_sum_shift: no `ap2 (sumF _) (succ _)` target found"
  if atHyp?.isNone then
    tryAutoCloseAfterSumRw

/-! ### Tactic 5: `ipra_term_le` and `ipra_sum_elim` -/

private def dischargeLtM (n Γ iExpr MExpr : Expr) (withTerms? : Option (Array Term))
    (userLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) (goal : MVarId) :
    TacticM Expr := do
  -- 1. Check `with [...]` hints first
  if let some hs := withTerms? then
    for hStx in hs do
      let h ← goal.withContext (elabTerm hStx none)
      if let some hφ ← goal.withContext (do
          try pure (some (← RewriteTactics.checkPrfExpr m!"hint" h n Γ))
          catch _ => pure none) then
        let hφW ← goal.withContext (instantiateMVars (← whnfR hφ))
        if let some (li, lM) := matchLt? hφW then
          if (← goal.withContext (isDefEqSafeSum li iExpr)) &&
             (← goal.withContext (isDefEqSafeSum lM MExpr)) then
            return h
  -- 2. Try `ipra_le!`
  let ltMVar ← goal.withContext do
    let ltFm ← mkAppM ``LeanProofs.IPRA.lt #[iExpr, MExpr]
    let ltTy ← mkAppOptM ``LeanProofs.ConciseIPRA.Prf
      #[some (mkConst ``LeanProofs.ConciseIPRA.PTm), none,
        some (mkConst ``LeanProofs.ConciseIPRA.PRAAx), some n, some Γ, some ltFm]
    mkFreshExprMVar ltTy
  let st ← saveState
  let origGoals ← getGoals
  setGoals [ltMVar.mvarId!]
  let ok ← try
    let defLs ← goal.withContext (splitDefSimpArgs userLs)
    match withTerms?, defLs.isEmpty with
    | none, true => evalTactic (← `(tactic| ipra_le!))
    | none, false => evalTactic (← `(tactic| ipra_le! using [$defLs,*]))
    | some hs, true => evalTactic (← `(tactic| ipra_le! with [$hs,*]))
    | some hs, false => evalTactic (← `(tactic| ipra_le! with [$hs,*] using [$defLs,*]))
    pure (← getGoals).isEmpty
  catch _ => pure false
  if ok then
    let res ← instantiateMVars ltMVar
    setGoals origGoals
    return res
  restoreState st
  throwError "SumTactics: could not discharge `lt ({iExpr}) ({MExpr})`"

private def runTermLe (atOpt? : Option Term) (withOpt? : Option (Array Term))
    (userLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) : TacticM Unit := do
  let g0 ← getMainGoal
  let rest ← getGoals
  let (g1, n, Γ, φ) ← exposeGoalFormula g0
  let some (lhs, rhs) := matchLe? φ |
    throwError "ipra_term_le: expected a `le lhs rhs` goal, got `{φ}`"
  let iOpt? ← match atOpt? with
    | some iStx => g1.withContext do
      let ptmN := mkApp (mkConst ``LeanProofs.ConciseIPRA.PTm) n
      pure (some (← elabTermEnsuringType iStx ptmN))
    | none => pure none
  -- Collect `(body, M, x)` from `rhs`
  let rhsSubs ← g1.withContext (collectSubtermsTopDown shouldDescendArityN rhs)
  let mut sumCands : Array (Expr × Expr × Expr) := #[]
  for s in rhsSubs do
    if let some t ← g1.withContext (matchSumF? s) then
      sumCands := sumCands.push t
  if sumCands.isEmpty then
    throwError "ipra_term_le: no `ap2 (sumF _) _ _` found in RHS `{rhs}`"
  let lhsSubs ← g1.withContext (collectSubtermsTopDown shouldDescendArityN lhs)
  let mut termLeProofs : Array Expr := #[]
  for (body, MExpr, xExpr) in sumCands do
    let mut iCands : Array Expr := #[]
    if let some iUser := iOpt? then
      iCands := #[iUser]
    else
      for ls in lhsSubs do
        if ls.isAppOfArity ``LeanProofs.IPRA.inst2 4 then
          let la := ls.getAppArgs
          if (← g1.withContext (isDefEqSafeSum la[1]! body)) &&
             (← g1.withContext (isDefEqSafeSum la[3]! xExpr)) then
            iCands ← g1.withContext (pushUniqueTerm iCands la[2]!)
      if iCands.isEmpty then
        let ctxLt ← g1.withContext do
          let mut out : Array Expr := #[]
          for ldecl in ← getLCtx do
            if !ldecl.isImplementationDetail then
              try
                let hφ ← RewriteTactics.checkPrfExpr m!"hyp" ldecl.toExpr n Γ
                let hφW ← instantiateMVars (← whnfR hφ)
                if let some (li, lM) := matchLt? hφW then
                  if ← isDefEqSafeSum lM MExpr then
                    out := out.push li
              catch _ => pure ()
          pure out
        iCands := ctxLt
    for iExpr in iCands do
      let trySt ← saveState
      try
        let hLt ← dischargeLtM n Γ iExpr MExpr withOpt? userLs g1
        let rawTermPf ← g1.withContext do
          mkAppOptM ``LeanProofs.IPRA.sum_term_le
            #[some n, some Γ, some body, some iExpr, some MExpr, some xExpr, some hLt]
        -- Normalize LHS of `sum_term_le` (`inst2 body i x`) via `normTermFull`
        let rawInst ← g1.withContext do mkAppM ``LeanProofs.IPRA.inst2 #[body, iExpr, xExpr]
        let (_, hInst?) ← normTermFull g1 rawInst userLs
        let finalTermPf ← match hInst? with
          | none => pure rawTermPf
          | some hEq => g1.withContext do
            let sumT ← mkAppM ``LeanProofs.IPRA.ap2 #[← mkAppM ``LeanProofs.IPRA.sumF #[body], MExpr, xExpr]
            mkAppM ``LeanProofs.IPRA.SumTactics.cast_le_of_eq #[hEq, ← mkEqRefl sumT, rawTermPf]
        termLeProofs := termLeProofs.push finalTermPf
      catch _ =>
        restoreState trySt
  if termLeProofs.isEmpty then
    throwError "ipra_term_le: could not infer index `i` or discharge `lt i M`; try specifying `ipra_term_le at i`"
  -- Direct close check first
  for pf in termLeProofs do
    let pfPhi ← g1.withContext do
      let ty ← whnfR (← inferType pf)
      instantiateMVars (← whnfR ty.getAppArgs[5]!)
    if ← g1.withContext (isDefEqSafeSum pfPhi φ) then
      g1.assign pf
      setGoals (rest.drop 1)
      return
  -- Otherwise assert all `termLeProofs` and close via `ipra_le!`
  let mut g := g1
  for pf in termLeProofs do
    let nm ← mkFreshUserName `_ipra_tle
    let ty ← g.withContext (inferType pf)
    let gA ← g.assert nm ty pf
    let (_, gB) ← gA.intro1P
    g := gB
  setGoals [g]
  let defLs ← g.withContext (splitDefSimpArgs userLs)
  if defLs.isEmpty then evalTactic (← `(tactic| ipra_le!))
  else evalTactic (← `(tactic| ipra_le! using [$defLs,*]))
  unless (← getGoals).isEmpty do
    throwError "ipra_term_le: `ipra_le!` failed to close goal `{φ}` after adding `sum_term_le`"
  setGoals (rest.drop 1)

private def runSumElim (hStx : Term) (iStx : Term) (withOpt? : Option (Array Term))
    (asOpt? : Option Ident) (userLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) :
    TacticM Unit := do
  let g0 ← getMainGoal
  let rest ← getGoals
  let (g1, n, Γ, _) ← exposeGoalFormula g0
  let (hExpr, hφ) ← g1.withContext do
    let e ← elabTerm hStx none
    let φ ← RewriteTactics.checkPrfExpr m!"zero-sum `{hStx}`" e n Γ
    pure (e, ← instantiateMVars (← whnfR φ))
  let some (lhsH, rhsH) := matchFmEq? hφ |
    throwError "ipra_sum_elim: expected `ap2 (sumF body) N x ≐ zero`, got `{hφ}`"
  unless ← g1.withContext (isZeroPTm? rhsH) do
    throwError "ipra_sum_elim: expected zero on RHS of `{hφ}`"
  let some (body, NExpr, xExpr) ← g1.withContext (matchSumF? lhsH) |
    throwError "ipra_sum_elim: expected `ap2 (sumF body) N x` on LHS of `{hφ}`"
  let iExpr ← g1.withContext do
    let ptmN := mkApp (mkConst ``LeanProofs.ConciseIPRA.PTm) n
    elabTermEnsuringType iStx ptmN
  let hLt ← dischargeLtM n Γ iExpr NExpr withOpt? userLs g1
  let rawPf ← g1.withContext do
    mkAppOptM ``LeanProofs.IPRA.sum_zero_elim
      #[some n, some Γ, some body, some NExpr, some iExpr, some xExpr, some hExpr, some hLt]
  let finalPfNorm ← do
    let rawLhs ← g1.withContext do mkAppM ``LeanProofs.IPRA.inst2 #[body, iExpr, xExpr]
    let (_, hLhs?) ← normTermFull g1 rawLhs userLs
    match hLhs? with
    | none => pure rawPf
    | some hEq => g1.withContext do
      mkAppM ``LeanProofs.IPRA.SumTactics.cast_eq_lhs #[hEq, rawPf]
  match asOpt? with
  | some outId =>
    let ty ← g1.withContext (inferType finalPfNorm)
    let gA ← g1.assert outId.getId ty finalPfNorm
    let (_, gB) ← gA.intro1P
    setGoals (gB :: rest.drop 1)
  | none =>
    let (_, _, _, curGoalPhi) ← RewriteTactics.parsePrfGoal g1
    let elimPhi ← g1.withContext do
      let ty ← whnfR (← inferType finalPfNorm)
      instantiateMVars (← whnfR ty.getAppArgs[5]!)
    if ← g1.withContext (isDefEqSafeSum elimPhi curGoalPhi) then
      g1.assign finalPfNorm
      setGoals (rest.drop 1)
      return
    let nm ← mkFreshUserName `_ipra_elim
    let ty ← g1.withContext (inferType finalPfNorm)
    let gA ← g1.assert nm ty finalPfNorm
    let (_, gB) ← gA.intro1P
    setGoals [gB]
    if userLs.isEmpty then evalTactic (← `(tactic| ipra_alg))
    else evalTactic (← `(tactic| ipra_alg using [$userLs,*]))
    unless (← getGoals).isEmpty do
      throwError "ipra_sum_elim: `ipra_alg` could not close `{curGoalPhi}` from eliminated term"
    setGoals (rest.drop 1)

/-! ### Tactic 6: Product Tactics & `ipra_fubini` -/

private def runProdPos (h? : Option Ident)
    (cs? : Option (Syntax.TSepArray `ipraCarry ","))
    (userLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) : TacticM Unit := do
  let g0 ← getMainGoal
  let (g1, _, _, φ) ← exposeGoalFormula g0
  setGoals [g1]
  let hId := h?.getD (mkIdent `_hi)
  if let some (l, _) := matchLe? φ then
    if ← g1.withContext (isOnePTm? l) then
      evalTactic (← `(tactic| refine LeanProofs.IPRA.prod_one_le_bounded _ _ _ ?_))
      evalIpraEnter (some hId) cs? userLs
      return
  if let some (l, _) := matchLt? φ then
    if ← g1.withContext (isZeroPTm? l) then
      evalTactic (← `(tactic| refine LeanProofs.IPRA.prod_one_le_bounded _ _ _ ?_))
      evalIpraEnter (some hId) cs? userLs
      return
  if (matchFmEq? φ).isSome then
    evalTactic (← `(tactic| refine LeanProofs.IPRA.prod_pos_bounded _ _ _ ?_))
    evalIpraEnter (some hId) cs? userLs
    return
  throwError "ipra_prod_pos: expected `le one (prodF ...)`, `lt zero (prodF ...)`, or `prodF ... ≐ succ (pred ...)`, got `{φ}`"

private def runFubini (atHyp? : Option Ident) : TacticM Unit := do
  let g0 ← getMainGoal
  let (g1, n, Γ, targetFm) ← match atHyp? with
    | none => exposeGoalFormula g0
    | some hypId =>
      let (_, n, Γ, _) ← RewriteTactics.parsePrfGoal g0
      let (g1, hφ) ← exposeHypFormula g0 hypId n Γ
      pure (g1, n, Γ, hφ)
  let subs ← g1.withContext (collectSubtermsTopDown shouldDescendArityN targetFm)
  let mut applied : Nat := 0
  let mut seen : Array Expr := #[]
  -- Pass 1: rewrite `oB` -> `pB`
  for orig in subs do
    let mut dup := false
    for s in seen do
      if ← g1.withContext (isDefEqSafeSum s orig) then dup := true; break
    if dup then continue
    let curG ← getMainGoal
    if let some (body, M, pArg) ← curG.withContext (matchSumF? orig) then
      if body.isAppOfArity ``LeanProofs.IPRA.oB 1 then
        let a := body.getAppArgs[0]!
        let pArgW ← curG.withContext (whnfR pArg)
        if pArgW.isAppOfArity ``LeanProofs.IPRA.pairT 3 then
          let pa := pArgW.getAppArgs
          let N := pa[1]!
          let x := pa[2]!
          let pf ← curG.withContext do
            mkAppOptM ``LeanProofs.IPRA.fubini #[some n, some Γ, some a, some M, some N, some x]
          let pf' ← castEqProof curG pf (some orig) none #[]
          seen := seen.push orig
          if ← applyEqRewriteExpr atHyp? pf' #[] then
            applied := applied + 1
  -- Pass 2: if no `oB` matched, rewrite `pB` -> `oB`
  if applied == 0 then
    for orig in subs do
      let mut dup := false
      for s in seen do
        if ← g1.withContext (isDefEqSafeSum s orig) then dup := true; break
      if dup then continue
      let curG ← getMainGoal
      if let some (body, M, pArg) ← curG.withContext (matchSumF? orig) then
        if body.isAppOfArity ``LeanProofs.IPRA.pB 1 then
          let a := body.getAppArgs[0]!
          let pArgW ← curG.withContext (whnfR pArg)
          if pArgW.isAppOfArity ``LeanProofs.IPRA.pairT 3 then
            let pa := pArgW.getAppArgs
            let N := M
            let M' := pa[1]!
            let x := pa[2]!
            let pf ← curG.withContext do
              let fwd ← mkAppOptM ``LeanProofs.IPRA.fubini #[some n, some Γ, some a, some M', some N, some x]
              mkAppM ``LeanProofs.ConciseIPRA.Prf.eqSymm #[fwd]
            let pf' ← castEqProof curG pf (some orig) none #[]
            seen := seen.push orig
            if ← applyEqRewriteExpr atHyp? pf' #[] then
              applied := applied + 1
  if applied == 0 then
    throwError "ipra_fubini: no `ap2 (sumF (oB _)) M (pairT N x)` or `ap2 (sumF (pB _)) N (pairT M x)` redex found"
  if atHyp?.isNone then
    tryAutoCloseAfterSumRw

/-! ### Public User-Facing Tactic Declarations -/

/-- `ipra_sum_lin (on N)? ([hi])? (with [c₁, …])? (using [l₁, …])?`:
automated bounded linear sum induction via `qfIndUpTo_of_eq`, differentiating linear/monotone sum
combinations without unfolding body abbreviations and entering the remaining pointwise invariant
subgoal via `ipra_enter`. -/
syntax "ipra_sum_lin" (&" on " term:max)? (" [" ident "]")? (" with " "[" ipraCarry,* "]")?
  (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

/-- `ipra_sum_unfold (at h)? (using [l₁, …])?`:
single-pass unfolding of bounded sum/product redexes (`zero`, `one`, `two`, `zero * R`, `R * zero`,
`succ`, `zero` body, `one` body, `var 1` body, `addBody`) pushing `inst2` syntactically without
unfolding user body abbreviations unless supplied in `using [...]`. -/
syntax "ipra_sum_unfold" (" at " ident)?
  (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

/-- `ipra_sum_unfold! (with [h₁, …] | with [*, h₁, …])? (using [l₁, …])?`:
peel up to 4 nested successor/zero/small-bound layers on bounded sums and products and discharge the
resulting equality or order goal via `ipra_alg` / `ipra_le!` / `ipra_zle!`. -/
syntax "ipra_sum_unfold!" (ipraWithClause)?
  (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

/-- `ipra_sum_split (with h)? (at h')?` or `ipra_sum_split M K (at h')?`:
split a bounded sum at `M + K`, along a cut equality/inequality `h`, or at algebraically matched `M` and `K`. -/
syntax "ipra_sum_split" (" with " term:max)? (" at " ident)? : tactic
/-- `ipra_sum_split M K (at h')?`: split a bounded sum at algebraically matched `M + K`. -/
syntax "ipra_sum_split" colGt term:max colGt term:max (" at " ident)? : tactic

/-- `ipra_prod_split (with h)? (at h')?` or `ipra_prod_split M K (at h')?`:
split a bounded product at `M + K`, along a cut equality/inequality `h`, or at algebraically matched `M` and `K`. -/
syntax "ipra_prod_split" (" with " term:max)? (" at " ident)? : tactic
/-- `ipra_prod_split M K (at h')?`: split a bounded product at algebraically matched `M + K`. -/
syntax "ipra_prod_split" colGt term:max colGt term:max (" at " ident)? : tactic

/-- `ipra_sum_cut (from hMN)? ([hi])? (with [c₁, …])? (using [l₁, …])?`:
drop a vanishing suffix `M .. N` from `ap2 (sumF g) N x ≐ ap2 (sumF g) M x`. -/
syntax "ipra_sum_cut" (" from " term:max)? (" [" ident "]")? (" with " "[" ipraCarry,* "]")?
  (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

/-- `ipra_sum_shift (with h)? (at h')? (using [l₁, …])?`:
peel the `i = 0` term from `ap2 (sumF f) (succ M) x` via `sum_shift` / `sum_shift_of_eq`. -/
syntax "ipra_sum_shift" (" with " term:max)? (" at " ident)?
  (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

/-- `ipra_term_le (at i)? (with [h₁, …])? (using [l₁, …])?`:
bound a summand by a bounded sum via `sum_term_le` and close directly or via `ipra_le!`. -/
syntax "ipra_term_le" (" at " term:max)? (" with " "[" term,* "]")?
  (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

/-- `ipra_sum_elim h at i (with [h₁, …])? (as r)? (using [l₁, …])?`:
extract `inst2 body i x ≐ zero` from `h : ap2 (sumF body) N x ≐ zero` and `lt i N`. -/
syntax "ipra_sum_elim " term:max " at " term:max (" with " "[" term,* "]")?
  (" as " ident)? (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

/-- `ipra_prod_le ([hi])? (with [c₁, …])? (using [l₁, …])?`:
apply `prod_le_params` and enter the pointwise inequality subgoal via `ipra_enter`. -/
syntax "ipra_prod_le" (" [" ident "]")? (" with " "[" ipraCarry,* "]")?
  (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

/-- `ipra_prod_const ([hi])? (with [c₁, …])? (using [l₁, …])?`:
apply `prod_const_of` and enter the pointwise equality subgoal via `ipra_enter`. -/
syntax "ipra_prod_const" (" [" ident "]")? (" with " "[" ipraCarry,* "]")?
  (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

/-- `ipra_sum_const ([hi])? (with [c₁, …])? (using [l₁, …])?`:
apply `sum_const_of` and enter the pointwise equality subgoal via `ipra_enter`. -/
syntax "ipra_sum_const" (" [" ident "]")? (" with " "[" ipraCarry,* "]")?
  (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

/-- `ipra_prod_pos ([hi])? (with [c₁, …])? (using [l₁, …])?`:
apply `prod_one_le_bounded` or `prod_pos_bounded` and enter the pointwise subgoal via `ipra_enter`. -/
syntax "ipra_prod_pos" (" [" ident "]")? (" with " "[" ipraCarry,* "]")?
  (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

/-- `ipra_prod_one ([hi])? (with [c₁, …])? (using [l₁, …])?`:
apply `prod_one_of_bounded` and enter the pointwise unit subgoal via `ipra_enter`. -/
syntax "ipra_prod_one" (" [" ident "]")? (" with " "[" ipraCarry,* "]")?
  (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

/-- `ipra_fubini (at h)?`:
swap finite double sums `oB` / `pB` via `Fubini.fubini` and auto-close reflexive equality goals. -/
syntax "ipra_fubini" (" at " ident)? : tactic

elab_rules : tactic
  | `(tactic| ipra_sum_lin $[on $nOpt?]? $[[$h?]]? $[with [$cs,*]]? $[using [$ls,*]]?) => do
    let userLs := match ls with | some ls => ls.getElems | none => #[]
    runSumLin nOpt? h? cs userLs
  | `(tactic| ipra_sum_unfold $[at $h?]? $[using [$ls,*]]?) => do
    let userLs := match ls with | some ls => ls.getElems | none => #[]
    runSumUnfold h? userLs
  | `(tactic| ipra_sum_unfold! $[$w?:ipraWithClause]? $[using [$ls,*]]?) => do
    let userLs := match ls with | some ls => ls.getElems | none => #[]
    runSumUnfoldBang w? userLs
  | `(tactic| ipra_sum_split $[with $hOpt?]? $[at $atHyp?]?) =>
    runSplitTactic false hOpt? none atHyp?
  | `(tactic| ipra_sum_split $m:term $k:term $[at $atHyp?]?) =>
    runSplitTactic false none (some (m, k)) atHyp?
  | `(tactic| ipra_prod_split $[with $hOpt?]? $[at $atHyp?]?) =>
    runSplitTactic true hOpt? none atHyp?
  | `(tactic| ipra_prod_split $m:term $k:term $[at $atHyp?]?) =>
    runSplitTactic true none (some (m, k)) atHyp?
  | `(tactic| ipra_sum_cut $[from $fromOpt?]? $[[$h?]]? $[with [$cs,*]]? $[using [$ls,*]]?) => do
    let userLs := match ls with | some ls => ls.getElems | none => #[]
    runSumCut fromOpt? h? cs userLs
  | `(tactic| ipra_sum_shift $[with $hOpt?]? $[at $atHyp?]? $[using [$ls,*]]?) => do
    let userLs := match ls with | some ls => ls.getElems | none => #[]
    runSumShift hOpt? atHyp? userLs
  | `(tactic| ipra_term_le $[at $atOpt?]? $[with [$ws,*]]? $[using [$ls,*]]?) => do
    let userLs := match ls with | some ls => ls.getElems | none => #[]
    let withArr := ws.map (·.getElems)
    runTermLe atOpt? withArr userLs
  | `(tactic| ipra_sum_elim $hStx at $iStx $[with [$ws,*]]? $[as $asOpt?]? $[using [$ls,*]]?) => do
    let userLs := match ls with | some ls => ls.getElems | none => #[]
    let withArr := ws.map (·.getElems)
    runSumElim hStx iStx withArr asOpt? userLs
  | `(tactic| ipra_prod_le $[[$h]]? $[with [$cs,*]]? $[using [$ls,*]]?) => do
    let hId := h.getD (mkIdent `_hi)
    let userLs := match ls with | some ls => ls.getElems | none => #[]
    evalTactic (← `(tactic| refine LeanProofs.IPRA.SumTactics.prod_le_params _ _ _ _ _ ?_))
    evalIpraEnter (some hId) cs userLs
  | `(tactic| ipra_prod_const $[[$h]]? $[with [$cs,*]]? $[using [$ls,*]]?) => do
    let hId := h.getD (mkIdent `_hi)
    let userLs := match ls with | some ls => ls.getElems | none => #[]
    evalTactic (← `(tactic| refine LeanProofs.IPRA.prod_const_of _ _ _ _ ?_))
    evalIpraEnter (some hId) cs userLs
  | `(tactic| ipra_sum_const $[[$h]]? $[with [$cs,*]]? $[using [$ls,*]]?) => do
    let hId := h.getD (mkIdent `_hi)
    let userLs := match ls with | some ls => ls.getElems | none => #[]
    evalTactic (← `(tactic| refine LeanProofs.IPRA.SumTactics.sum_const_of _ _ _ _ ?_))
    evalIpraEnter (some hId) cs userLs
  | `(tactic| ipra_prod_pos $[[$h?]]? $[with [$cs,*]]? $[using [$ls,*]]?) => do
    let userLs := match ls with | some ls => ls.getElems | none => #[]
    runProdPos h? cs userLs
  | `(tactic| ipra_prod_one $[[$h]]? $[with [$cs,*]]? $[using [$ls,*]]?) => do
    let hId := h.getD (mkIdent `_hi)
    let userLs := match ls with | some ls => ls.getElems | none => #[]
    evalTactic (← `(tactic| refine LeanProofs.IPRA.SumTactics.prod_one_of_bounded _ _ _ ?_))
    evalIpraEnter (some hId) cs userLs
  | `(tactic| ipra_fubini $[at $atHyp?]?) =>
    runFubini atHyp?

end LeanProofs.IPRA.SumTactics
