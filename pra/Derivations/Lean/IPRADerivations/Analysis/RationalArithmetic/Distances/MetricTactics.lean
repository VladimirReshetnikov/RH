import IPRADerivations.Analysis.RationalArithmetic.Distances.GaussianRationalDistanceOrder
import IPRADerivations.Core.AlgebraTactics
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Core.RewriteTactics

/-!
# Metric, Positivity, and Rational-Bound Automation (`Analysis/` & `GRH/`)

Zero-fan-out leaf tactic module anchored at `GaussianRationalDistanceOrder`.
All tactics treat `bounded`, `distanceBounded`, `qadd`, `qsub`, `qmul`, `qnegative`,
`reciprocal`, and `power` as opaque constructors — never expanding them with full `whnf`.

Provides six tactics:
* `ipra_metric_pos (with [h₁, …])? (using [d₁, …])?` — prove `Γ ⊢[PRAAx] le one t`.
* `ipra_qcongr (with [e₁, …])? (using [d₁, …])?` — structural congruence over `qadd`/`qmul`/…
* `ipra_metric_congr term (with [e₁, …])? (using [d₁, …])?` (aliases `ipra_dist_congr`, `ipra_bound_congr`).
* `ipra_radius_mono term (with [p₁, …])? (using [d₁, …])?` — scale/relax radii of `distanceBounded`/`bounded`.
* `ipra_metric_chain [h₁, …, hₖ] (with [p₁, …])? (using [d₁, …])?` — assemble triangle & congruence chains.
* `ipra_bound_arith (with [b₁, …])? (using [d₁, …])?` — bottom-up bound propagation over `qmul`/`qadd`/`qsub`/…
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.MetricTactics

open_ipra
open LeanProofs.IPRA.Analysis.GaussianRationalMetric (bounded distanceBounded qnegative qsub qnormSq)
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qzero qadd qmul zero_represents)
open LeanProofs.IPRA.Analysis.GaussianRationalL1 (rawDen rawGaussian raw_den_positive raw_represents)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision
  (qadd_congr qmul_congr qsub_congr remainingDen remaining_den_positive)
open LeanProofs.IPRA.Analysis.GaussianRationalReciprocal
  (qone reciprocal power normLower bound_congr bounded_negative bounded_sum bounded_difference
    bounded_difference_one bounded_product bounded_product_one bounded_product_one_left
    bounded_product_one_right bounded_power inverse_bound qone_bounded)
open LeanProofs.IPRA.Analysis.GaussianCoefficientNameBounds
  (unit three unit_positive bounded_radius_mono bounded_radius_mono_same bounded_radius_mono_den)
open LeanProofs.IPRA.Analysis.GaussianRationalDistanceOrder
  (distance_congr distance_symmetric distance_radius_mono distance_radius_mono_same
    distance_radius_mono_den distance_triangle_same distance_triangle_common_factor
    distance_triangle_scaled_left norm_from_distance_same)
open LeanProofs.IPRA.Analysis.GaussianReconstructionRoots
  (distance_triangle distance_zero_iff norm_from_distance)
open LeanProofs.IPRA.Analysis.GaussianRootAlgebra (normSq_equal sub_self)
open LeanProofs.IPRA.Analysis.ComplexLogarithmRemainder (normSq_zero zeroCode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Section 1: Kernel Helper Lemmas -/

theorem qnegative_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] qnegative a ≐ qnegative b :=
  Common.congrPairT (RationalAlgebra.negative_congr (congrFst h))
    (RationalAlgebra.negative_congr (congrSnd h))

theorem qnormSq_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] qnormSq a ≐ qnormSq b :=
  RationalAlgebra.add_congr (RationalAlgebra.multiply_congr (congrFst h) (congrFst h))
    (RationalAlgebra.multiply_congr (congrSnd h) (congrSnd h))

theorem power_congr {q q' k k' : PTm n} (hq : Γ ⊢[PRAAx] q ≐ q') (hk : Γ ⊢[PRAAx] k ≐ k') :
    Γ ⊢[PRAAx] power q k ≐ power q' k' :=
  congrAp2 GaussianRationalReciprocal.powerF hk hq

theorem bounded_qzero : Γ ⊢[PRAAx] bounded (qzero : PTm n) zero one := by
  refine (GaussianRationalMetric.bounded_iff qzero zeroCode one zero one
    (le_refl one) (le_refl one) (zero_represents one)).iffMpr ?_
  exact le_congr (congrMul (.eqRefl _) normSq_zero).eqSymm (.eqRefl _) (le_of_eq_add (d := zero) (by ipra_alg))

theorem distance_refl_zero (z : PTm n) : Γ ⊢[PRAAx] distanceBounded z z zero one := by
  have d := raw_den_positive (Γ := Γ) z
  have hz := raw_represents (Γ := Γ) z
  refine (GaussianRationalMetric.bounded_difference_iff z z (rawGaussian z) (rawGaussian z) (rawDen z)
    zero one d (le_refl one) hz hz).iffMpr ?_
  have ns := (normSq_equal (sub_self (Γ := Γ) (rawGaussian z))).eqTrans normSq_zero
  exact le_congr (congrMul (.eqRefl _) ns).eqSymm (.eqRefl _) (le_of_eq_add (d := zero) (by ipra_alg))

theorem distance_refl {z A B : PTm n} (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] distanceBounded z z A B :=
  distance_radius_mono z z zero one A B (le_refl one) hB
    (le_congr (zero_mul B).eqSymm (Common.mul_one_right A).eqSymm (zero_le A))
    (distance_refl_zero z)

theorem bounded_sum_same {q r A C B : PTm n} (hB : Γ ⊢[PRAAx] le one B)
    (hq : Γ ⊢[PRAAx] bounded q A B) (hr : Γ ⊢[PRAAx] bounded r C B) :
    Γ ⊢[PRAAx] bounded (qadd q r) (A + C) B :=
  bounded_radius_mono _ _ _ _ _ (RationalAlgebra.positive_product hB hB) hB
    (le_congr (.eqRefl _) (by ipra_alg) (le_refl _))
    (bounded_sum q r A B C B hB hB hq hr)

theorem bounded_difference_same {q r A C B : PTm n} (hB : Γ ⊢[PRAAx] le one B)
    (hq : Γ ⊢[PRAAx] bounded q A B) (hr : Γ ⊢[PRAAx] bounded r C B) :
    Γ ⊢[PRAAx] bounded (qsub q r) (A + C) B :=
  bounded_sum_same hB hq (bounded_negative r C B hB hr)

theorem bounded_of_distance_zero {z A B : PTm n} (hB : Γ ⊢[PRAAx] le one B)
    (h : Γ ⊢[PRAAx] distanceBounded z qzero A B) : Γ ⊢[PRAAx] bounded z A B :=
  (distance_zero_iff z A B hB).iffMp h

theorem distance_zero_of_bounded {z A B : PTm n} (hB : Γ ⊢[PRAAx] le one B)
    (h : Γ ⊢[PRAAx] bounded z A B) : Γ ⊢[PRAAx] distanceBounded z qzero A B :=
  (distance_zero_iff z A B hB).iffMpr h

theorem bounded_power_one {q A k : PTm n} (hq : Γ ⊢[PRAAx] bounded q A one) :
    Γ ⊢[PRAAx] bounded (power q k) (pw A k) one :=
  bound_congr (.eqRefl _) (.eqRefl _) (LeanProofs.IPRA.pw_base_one k)
    (bounded_power q A one k (le_refl one) hq)

theorem bounded_power_one_one {q k : PTm n} (hq : Γ ⊢[PRAAx] bounded q one one) :
    Γ ⊢[PRAAx] bounded (power q k) one one :=
  bound_congr (.eqRefl _) (LeanProofs.IPRA.pw_base_one k) (.eqRefl _)
    (bounded_power_one hq)

/-! ## MetaM Combinator Adapters (Uniform `{n} {Γ}` Signatures) -/

private theorem mt_le_refl_one : Γ ⊢[PRAAx] le one (one : PTm n) := le_refl one
private theorem mt_one_le_two : Γ ⊢[PRAAx] le one (two : PTm n) := Common.one_le_two
private theorem mt_one_le_three : Γ ⊢[PRAAx] le one (three : PTm n) := Common.one_le_succ two
private theorem mt_one_le_succ (a : PTm n) : Γ ⊢[PRAAx] le one (succ a) := Common.one_le_succ a
private theorem mt_one_le_num {k : ℕ} (hk : 1 ≤ k) : Γ ⊢[PRAAx] le one (num k : PTm n) :=
  OrderTactics.one_le_num hk
private theorem mt_unit_pos (s : PTm n) : Γ ⊢[PRAAx] le one (unit s) := unit_positive s
private theorem mt_raw_den_pos (q : PTm n) : Γ ⊢[PRAAx] le one (rawDen q) := raw_den_positive q
private theorem mt_den_pos (c : PTm n) : Γ ⊢[PRAAx] le one (RationalSupMetric.denominatorOf c) :=
  RationalArgmin.denominator_positive c
private theorem mt_rem_den_pos (a b c d : PTm n) : Γ ⊢[PRAAx] le one (remainingDen a b c d) :=
  remaining_den_positive a b c d
private theorem mt_fact_pos (x y : PTm n) : Γ ⊢[PRAAx] le one (ap2 factF x y) :=
  OrderTactics.factF_one_le x y
private theorem mt_pos_prod {a b : PTm n} (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] le one (a * b) := RationalAlgebra.positive_product ha hb
private theorem mt_pos_add_l {a b : PTm n} (ha : Γ ⊢[PRAAx] le one a) : Γ ⊢[PRAAx] le one (a + b) :=
  OrderTactics.one_le_add_right ha
private theorem mt_pos_add_r {a b : PTm n} (hb : Γ ⊢[PRAAx] le one b) : Γ ⊢[PRAAx] le one (a + b) :=
  OrderTactics.one_le_add_left hb
private theorem mt_pw_pos {a k : PTm n} (ha : Γ ⊢[PRAAx] le one a) : Γ ⊢[PRAAx] le one (pw a k) :=
  pw_one_le ha k
private theorem mt_pos_trans {a b : PTm n} (ha : Γ ⊢[PRAAx] le one a) (hab : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] le one b := le_trans ha hab
private theorem mt_pos_of_lt {a x : PTm n} (h : Γ ⊢[PRAAx] lt a x) : Γ ⊢[PRAAx] le one x :=
  le_trans (Common.one_le_succ a) h
private theorem mt_pos_of_eq_succ {x y : PTm n} (h : Γ ⊢[PRAAx] x ≐ succ y) : Γ ⊢[PRAAx] le one x :=
  Order.zero_lt_of_eq_succ h
private theorem mt_pos_of_eq {x y : PTm n} (he : Γ ⊢[PRAAx] x ≐ y) (hy : Γ ⊢[PRAAx] le one y) :
    Γ ⊢[PRAAx] le one x := le_congr (.eqRefl _) he.eqSymm hy

private theorem mt_eq_refl {a : PTm n} : Γ ⊢[PRAAx] a ≐ a := .eqRefl a
private theorem mt_eq_symm {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) : Γ ⊢[PRAAx] b ≐ a := h.eqSymm
private theorem mt_eq_trans {a b c : PTm n} (h1 : Γ ⊢[PRAAx] a ≐ b) (h2 : Γ ⊢[PRAAx] b ≐ c) :
    Γ ⊢[PRAAx] a ≐ c := h1.eqTrans h2
private theorem mt_congr_add {a a' b b' : PTm n} (h1 : Γ ⊢[PRAAx] a ≐ a') (h2 : Γ ⊢[PRAAx] b ≐ b') :
    Γ ⊢[PRAAx] a + b ≐ a' + b' := congrAdd h1 h2
private theorem mt_congr_mul {a a' b b' : PTm n} (h1 : Γ ⊢[PRAAx] a ≐ a') (h2 : Γ ⊢[PRAAx] b ≐ b') :
    Γ ⊢[PRAAx] a * b ≐ a' * b' := congrMul h1 h2
private theorem mt_congr_succ {a a' : PTm n} (h : Γ ⊢[PRAAx] a ≐ a') :
    Γ ⊢[PRAAx] succ a ≐ succ a' := congrSucc h
private theorem mt_congr_pred {a a' : PTm n} (h : Γ ⊢[PRAAx] a ≐ a') :
    Γ ⊢[PRAAx] PTm.pred a ≐ PTm.pred a' := congrPred h
private theorem mt_congr_monus {a a' b b' : PTm n} (h1 : Γ ⊢[PRAAx] a ≐ a') (h2 : Γ ⊢[PRAAx] b ≐ b') :
    Γ ⊢[PRAAx] PTm.monus a b ≐ PTm.monus a' b' := congrMonus h1 h2
private theorem mt_congr_pair {a a' b b' : PTm n} (h1 : Γ ⊢[PRAAx] a ≐ a') (h2 : Γ ⊢[PRAAx] b ≐ b') :
    Γ ⊢[PRAAx] pairT a b ≐ pairT a' b' := Common.congrPairT h1 h2
private theorem mt_congr_fst {a a' : PTm n} (h : Γ ⊢[PRAAx] a ≐ a') :
    Γ ⊢[PRAAx] fstT a ≐ fstT a' := congrFst h
private theorem mt_congr_snd {a a' : PTm n} (h : Γ ⊢[PRAAx] a ≐ a') :
    Γ ⊢[PRAAx] sndT a ≐ sndT a' := congrSnd h
private theorem mt_congr_ap1 (f : PR 1) {a a' : PTm n} (h : Γ ⊢[PRAAx] a ≐ a') :
    Γ ⊢[PRAAx] ap1 f a ≐ ap1 f a' := congrAp1 f h
private theorem mt_congr_ap2 (f : PR 2) {a a' b b' : PTm n} (h1 : Γ ⊢[PRAAx] a ≐ a')
    (h2 : Γ ⊢[PRAAx] b ≐ b') : Γ ⊢[PRAAx] ap2 f a b ≐ ap2 f a' b' := congrAp2 f h1 h2
private theorem mt_congr_ap3 (f : PR 3) {a a' b b' c c' : PTm n} (h1 : Γ ⊢[PRAAx] a ≐ a')
    (h2 : Γ ⊢[PRAAx] b ≐ b') (h3 : Γ ⊢[PRAAx] c ≐ c') : Γ ⊢[PRAAx] ap3 f a b c ≐ ap3 f a' b' c' :=
  congrAp3 f h1 h2 h3

private theorem mt_dist_triangle_scaled_left_r {x y z A B C D : PTm n}
    (hB : Γ ⊢[PRAAx] le one B) (hD : Γ ⊢[PRAAx] le one D)
    (left : Γ ⊢[PRAAx] distanceBounded x y A B)
    (right : Γ ⊢[PRAAx] distanceBounded y z C (B * D)) :
    Γ ⊢[PRAAx] distanceBounded x z (A * D + C) (B * D) :=
  distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (by ipra_ring)
    (distance_triangle_scaled_left hB hD left
      (distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (by ipra_ring) right))

private theorem mt_dist_triangle_scaled_right_l {x y z A B C D : PTm n}
    (hB : Γ ⊢[PRAAx] le one B) (hD : Γ ⊢[PRAAx] le one D)
    (left : Γ ⊢[PRAAx] distanceBounded x y A (D * B))
    (right : Γ ⊢[PRAAx] distanceBounded y z C B) :
    Γ ⊢[PRAAx] distanceBounded x z (A + C * D) (D * B) :=
  distance_symmetric z x (A + C * D) (D * B) (mt_pos_prod hD hB)
    (distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
      (distance_triangle_scaled_left hB hD
        (distance_symmetric y z C B hB right)
        (distance_symmetric x y A (D * B) (mt_pos_prod hD hB) left)))

private theorem mt_dist_triangle_scaled_right_r {x y z A B C D : PTm n}
    (hB : Γ ⊢[PRAAx] le one B) (hD : Γ ⊢[PRAAx] le one D)
    (left : Γ ⊢[PRAAx] distanceBounded x y A (B * D))
    (right : Γ ⊢[PRAAx] distanceBounded y z C B) :
    Γ ⊢[PRAAx] distanceBounded x z (A + C * D) (B * D) :=
  distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (by ipra_ring)
    (mt_dist_triangle_scaled_right_l hB hD
      (distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (by ipra_ring) left) right)

private theorem mt_dist_triangle_common_left {x y z A B C D S : PTm n}
    (hB : Γ ⊢[PRAAx] le one B) (hD : Γ ⊢[PRAAx] le one D) (hS : Γ ⊢[PRAAx] le one S)
    (left : Γ ⊢[PRAAx] distanceBounded x y A (S * B))
    (right : Γ ⊢[PRAAx] distanceBounded y z C (S * D)) :
    Γ ⊢[PRAAx] distanceBounded x z (A * D + C * B) (S * (B * D)) :=
  distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (by ipra_ring)
    (distance_triangle_common_factor x y z A B C D S hB hD hS
      (distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (by ipra_ring) left)
      (distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (by ipra_ring) right))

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
    if let some val ← fv.getValue? then
      zetaReduceFast val
    else
      return e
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

private def matchBounded? (φ : Expr) : Option (Expr × Expr × Expr) :=
  if φ.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalMetric.bounded 4 then
    let a := φ.getAppArgs; some (a[1]!, a[2]!, a[3]!)
  else none

private def matchDistanceBounded? (φ : Expr) : Option (Expr × Expr × Expr × Expr) :=
  if φ.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalMetric.distanceBounded 5 then
    let a := φ.getAppArgs; some (a[1]!, a[2]!, a[3]!, a[4]!)
  else none

private def matchNormLower? (φ : Expr) : Option (Expr × Expr) :=
  if φ.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalReciprocal.normLower 3 then
    let a := φ.getAppArgs; some (a[1]!, a[2]!)
  else none

private partial def natLitVal? : Expr → Option Nat
  | .lit (.natVal k) => some k
  | .const ``Nat.zero _ => some 0
  | .app (.const ``Nat.succ _) k => (natLitVal? k).map (· + 1)
  | e =>
    if e.isAppOfArity ``OfNat.ofNat 3 then natLitVal? e.getAppArgs[1]!
    else none

private partial def ptmNumVal? (t : Expr) : Option Nat :=
  if t.isAppOfArity ``LeanProofs.IPRA.one 1 then some 1
  else if t.isAppOfArity ``LeanProofs.IPRA.two 1 then some 2
  else if t.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianCoefficientNameBounds.three 1 then some 3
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

private partial def peelMetricDef (φ : Expr) (userSet : NameSet) (fuel : Nat := 10) : MetaM Expr := do
  let cur ← instantiateMVars φ
  if (matchBounded? cur).isSome || (matchDistanceBounded? cur).isSome || (matchFmEq? cur).isSome then
    return cur
  if fuel == 0 then return cur
  let curW ← withTransparency .reducible (whnfCore cur)
  if curW != cur then
    return ← peelMetricDef curW userSet (fuel - 1)
  if cur.isApp && cur.getAppFn.constName?.isSome then
    if let some cur' ← Meta.unfoldDefinition? cur then
      return ← peelMetricDef cur' userSet (fuel - 1)
  if let some cur' ← unfoldStepUser? cur userSet then
    return ← peelMetricDef cur' userSet (fuel - 1)
  return cur

private inductive MetricForm where
  | dist (z w A B : Expr)
  | bound (z A B : Expr)

private def asMetricForm? (φ : Expr) (userSet : NameSet) : MetaM (Option MetricForm) := do
  let p ← peelMetricDef φ userSet
  if let some (z, w, A, B) := matchDistanceBounded? p then
    return some (.dist z w A B)
  if let some (z, A, B) := matchBounded? p then
    return some (.bound z A B)
  return none

private def assertExtraHints (extraHints : Array Expr) (tac : TacticM Bool) : TacticM Bool := do
  if extraHints.isEmpty then return ← tac
  let goal ← getMainGoal
  let st ← saveState
  let mut curG := goal
  let mut added := false
  for h in extraHints do
    let ty ← curG.withContext (instantiateMVars (← inferType h))
    let nm ← mkFreshUserName `_mt_hint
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

private partial def unpackAndHints (h hφ : Expr) (depth : Nat := 6) (budget : Nat := 16)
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
    TacticM (Array (Expr × Expr) × Array (Expr × Expr) × Array Expr) := do
  let goal ← getMainGoal
  goal.withContext do
    let mut allHints : Array (Expr × Expr) := #[]
    let mut explicitHints : Array (Expr × Expr) := #[]
    let mut extras : Array Expr := #[]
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
    if let some terms := withTerms? then
      for tStx in terms do
        let (h, hφ) ← elabPrfTerm m!"hypothesis `{tStx}`" tStx n Γ
        extras := extras.push h
        let unpacked ← unpackAndHints h hφ
        for (uh, uhφ) in unpacked do
          allHints := allHints.push (uh, uhφ)
          explicitHints := explicitHints.push (uh, uhφ)
          if uh != h then
            if (matchLe? uhφ).isSome || (matchLt? uhφ).isSome || (matchFmEq? uhφ).isSome then
              extras := extras.push uh
    return (allHints, explicitHints, extras)

/-! ## Tactic 1: `ipra_metric_pos` -/

private structure PosHints where
  leOne : Array (Expr × Expr) := #[]
  leAny : Array (Expr × Expr × Expr) := #[]  -- (a, b, pf)
  ltAny : Array (Expr × Expr × Expr) := #[]
  eqSucc : Array (Expr × Expr × Expr) := #[]
  eqAny : Array (Expr × Expr × Expr) := #[]

private def buildPosHints (allHints : Array (Expr × Expr)) : MetaM PosHints := do
  let mut res : PosHints := {}
  for (h, hφ) in allHints do
    if let some (a, b) := matchLe? hφ then
      if (ptmNumVal? a) == some 1 then
        res := { res with leOne := res.leOne.push (b, h) }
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

private partial def proveMetricPos? (n Γ target : Expr) (hints : PosHints) (userSet : NameSet)
    (visited : Array Expr := #[]) (fuel : Nat := 16) : MetaM (Option Expr) := do
  let t ← instantiateMVars target
  if fuel == 0 then return none
  if visited.any (· == t) then return none
  let vis := visited.push t

  -- 1. Direct positivity hints `le one b`
  for (b, pf) in hints.leOne do
    if ← matchTermFast b t then return some pf

  -- 2. Direct primitive atoms and literals
  if let some k := ptmNumVal? t then
    if k == 1 && t.isAppOfArity ``LeanProofs.IPRA.one 1 then
      return some (← mkAppOptM ``mt_le_refl_one #[some n, some Γ])
    if k == 2 && t.isAppOfArity ``LeanProofs.IPRA.two 1 then
      return some (← mkAppOptM ``mt_one_le_two #[some n, some Γ])
    if k == 3 && t.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianCoefficientNameBounds.three 1 then
      return some (← mkAppOptM ``mt_one_le_three #[some n, some Γ])
    if k ≥ 1 && t.isAppOfArity ``LeanProofs.IPRA.PTm.num 2 then
      let hk ← mkAppOptM ``Nat.le_of_ble_eq_true #[some (mkNatLit 1), some (mkNatLit k), some (← mkEqRefl (mkConst ``Bool.true))]
      return some (← mkAppOptM ``mt_one_le_num #[some n, some Γ, some (mkNatLit k), some hk])
  if t.isAppOfArity ``LeanProofs.ConciseIPRA.PTm.succ 2 then
    return some (← mkAppOptM ``mt_one_le_succ #[some n, some Γ, some t.getAppArgs[1]!])
  if t.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianCoefficientNameBounds.unit 2 then
    return some (← mkAppOptM ``mt_unit_pos #[some n, some Γ, some t.getAppArgs[1]!])
  if t.isApp && t.getAppNumArgs == 2 then
    if let some (.str _ "unit") := t.getAppFn.constName? then
      if let some t' ← Meta.unfoldDefinition? t then
        if t'.isAppOfArity ``LeanProofs.IPRA.pw 3 then
          if let some pf ← proveMetricPos? n Γ t' hints userSet vis (fuel - 1) then
            return some pf
  if t.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalL1.rawDen 2 then
    return some (← mkAppOptM ``mt_raw_den_pos #[some n, some Γ, some t.getAppArgs[1]!])
  if t.isAppOfArity ``LeanProofs.IPRA.Analysis.RationalSupMetric.denominatorOf 2 then
    return some (← mkAppOptM ``mt_den_pos #[some n, some Γ, some t.getAppArgs[1]!])
  if t.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision.remainingDen 5 then
    let args := t.getAppArgs
    return some (← mkAppOptM ``mt_rem_den_pos #[some n, some Γ, some args[1]!, some args[2]!, some args[3]!, some args[4]!])
  if t.isAppOfArity ``LeanProofs.IPRA.ap2 4 then
    let args := t.getAppArgs
    if args[1]!.isAppOfArity ``LeanProofs.IPRA.factF 0 then
      return some (← mkAppOptM ``mt_fact_pos #[some n, some Γ, some args[2]!, some args[3]!])

  -- 3. Indirect hints: `lt a t`, `t ≐ succ y`, transitive `le a t`
  for (a, b, pf) in hints.ltAny do
    if ← matchTermFast b t then
      return some (← mkAppOptM ``mt_pos_of_lt #[some n, some Γ, some a, some t, some pf])
  for (a, y, pf) in hints.eqSucc do
    if ← matchTermFast a t then
      return some (← mkAppOptM ``mt_pos_of_eq_succ #[some n, some Γ, some t, some y, some pf])

  -- 4. Structural recursion on `*`, `+`, `pw`
  if t.isAppOfArity ``HMul.hMul 6 then
    let a := t.getAppArgs[4]!
    let b := t.getAppArgs[5]!
    if let some pa ← proveMetricPos? n Γ a hints userSet vis (fuel - 1) then
      if let some pb ← proveMetricPos? n Γ b hints userSet vis (fuel - 1) then
        return some (← mkAppOptM ``mt_pos_prod #[some n, some Γ, some a, some b, some pa, some pb])
  if t.isAppOfArity ``HAdd.hAdd 6 then
    let a := t.getAppArgs[4]!
    let b := t.getAppArgs[5]!
    if let some pa ← proveMetricPos? n Γ a hints userSet vis (fuel - 1) then
      return some (← mkAppOptM ``mt_pos_add_l #[some n, some Γ, some a, some b, some pa])
    if let some pb ← proveMetricPos? n Γ b hints userSet vis (fuel - 1) then
      return some (← mkAppOptM ``mt_pos_add_r #[some n, some Γ, some a, some b, some pb])
  if t.isAppOfArity ``LeanProofs.IPRA.pw 3 then
    let a := t.getAppArgs[1]!
    let k := t.getAppArgs[2]!
    if let some pa ← proveMetricPos? n Γ a hints userSet vis (fuel - 1) then
      return some (← mkAppOptM ``mt_pw_pos #[some n, some Γ, some a, some k, some pa])
  if t.isAppOfArity ``LeanProofs.IPRA.ap2 4 then
    let args := t.getAppArgs
    if args[1]!.isAppOfArity ``LeanProofs.IPRA.powF 0 then
      let k := args[2]!
      let a := args[3]!
      if let some pa ← proveMetricPos? n Γ a hints userSet vis (fuel - 1) then
        return some (← mkAppOptM ``mt_pw_pos #[some n, some Γ, some a, some k, some pa])

  -- 5. Transitive `le a t` and equational hints `t ≐ y` or `y ≐ t`
  for (a, b, pf) in hints.leAny do
    if ← matchTermFast b t then
      if let some pa ← proveMetricPos? n Γ a hints userSet vis (fuel - 1) then
        return some (← mkAppOptM ``mt_pos_trans #[some n, some Γ, some a, some t, some pa, some pf])
  for (a, b, pf) in hints.eqAny do
    if ← matchTermFast a t then
      if let some pb ← proveMetricPos? n Γ b hints userSet vis (fuel - 1) then
        return some (← mkAppOptM ``mt_pos_of_eq #[some n, some Γ, some t, some b, some pf, some pb])
    else if ← matchTermFast b t then
      if let some pa ← proveMetricPos? n Γ a hints userSet vis (fuel - 1) then
        let sym ← mkAppOptM ``mt_eq_symm #[some n, some Γ, some a, some t, some pf]
        return some (← mkAppOptM ``mt_pos_of_eq #[some n, some Γ, some t, some a, some sym, some pa])

  -- 6. Local `let`, `Prod.fst`/`Prod.snd`, and explicit `using [...]` unfolding
  if let some t' ← unfoldStepUser? t userSet then
    if let some p' ← proveMetricPos? n Γ t' hints userSet vis (fuel - 1) then
      return some p'
  return none

private def proveMetricPosWithFallback (goal : MVarId) (posHints : PosHints) (extras : Array Expr)
    (userLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) (userSet : NameSet) : TacticM Bool := do
  let (n, Γ, φ) ← parsePrfGoal goal
  let some (a, t) := matchLe? φ | return false
  unless (ptmNumVal? a) == some 1 do return false
  if let some pf ← goal.withContext (proveMetricPos? n Γ t posHints userSet) then
    goal.assign pf
    return true
  -- Fallback to `ipra_pos` and `ipra_le!`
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
    unless ok2 do throwError "positivity fallback failed"

/-! ## Shared MetaM Proof Builders & Context -/

private def mkFmEq (n a b : Expr) : MetaM Expr :=
  mkAppOptM ``LeanProofs.ConciseIPRA.Fm.eq #[some (mkConst ``LeanProofs.ConciseIPRA.PTm), some n, some a, some b]

private def mkEqMVar (n Γ a b : Expr) : MetaM Expr := do
  mkFreshExprMVar (← mkPrfTy n Γ (← mkFmEq n a b))

private def mkLeMVar (n Γ L R : Expr) : MetaM Expr := do
  mkFreshExprMVar (← mkPrfTy n Γ (← mkAppOptM ``LeanProofs.IPRA.le #[some n, some L, some R]))

private def mkPAdd (a b : Expr) : MetaM Expr := mkAppM ``HAdd.hAdd #[a, b]
private def mkPMul (a b : Expr) : MetaM Expr := mkAppM ``HMul.hMul #[a, b]

private def mkEqRefl (n Γ a : Expr) : MetaM Expr :=
  mkAppOptM ``mt_eq_refl #[some n, some Γ, some a]

private def mkEqSymm (n Γ a b pf : Expr) : MetaM Expr :=
  mkAppOptM ``mt_eq_symm #[some n, some Γ, some a, some b, some pf]

private def mkEqTrans (n Γ a b c p1 p2 : Expr) : MetaM Expr :=
  mkAppOptM ``mt_eq_trans #[some n, some Γ, some a, some b, some c, some p1, some p2]

private def mkDistSymm (n Γ z w A B hB pf : Expr) : MetaM Expr :=
  mkAppOptM ``distance_symmetric #[some n, some Γ, some z, some w, some A, some B, some hB, some pf]

private def mkDistCongr (n Γ z z' w w' A A' B B' ez ew eA eB pf : Expr) : MetaM Expr :=
  mkAppOptM ``distance_congr
    #[some n, some Γ, some z, some z', some w, some w', some A, some A', some B, some B',
      some ez, some ew, some eA, some eB, some pf]

private def mkBoundCongr (n Γ z z' A A' B B' ez eA eB pf : Expr) : MetaM Expr :=
  mkAppOptM ``bound_congr
    #[some n, some Γ, some z, some z', some A, some A', some B, some B', some ez, some eA, some eB, some pf]

private def mkDistCongrL (n Γ z z' w A B ez pf : Expr) : MetaM Expr := do
  mkDistCongr n Γ z z' w w A A B B ez (← mkEqRefl n Γ w) (← mkEqRefl n Γ A) (← mkEqRefl n Γ B) pf

private def mkDistCongrR (n Γ z w w' A B ew pf : Expr) : MetaM Expr := do
  mkDistCongr n Γ z z w w' A A B B (← mkEqRefl n Γ z) ew (← mkEqRefl n Γ A) (← mkEqRefl n Γ B) pf

private def mkBoundCongrZ (n Γ z z' A B ez pf : Expr) : MetaM Expr := do
  mkBoundCongr n Γ z z' A A B B ez (← mkEqRefl n Γ A) (← mkEqRefl n Γ B) pf

private structure MetricCtx where
  n : Expr
  Γ : Expr
  allHints : Array (Expr × Expr)
  posHints : PosHints
  eqHints : Array (Expr × Expr × Expr)
  explicitEqHints : Array (Expr × Expr × Expr)
  extras : Array Expr
  userLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)
  userSet : NameSet
  subgoals : IO.Ref (Array MVarId)

private def evalAlg (userLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma))
    (extra? : Option (TSyntax ``Lean.Parser.Tactic.simpLemma) := none) : TacticM Unit := do
  match extra? with
  | none =>
    if userLs.isEmpty then evalTactic (← `(tactic| ipra_alg with [*]))
    else evalTactic (← `(tactic| ipra_alg with [*] using [$userLs,*]))
  | some u =>
    if userLs.isEmpty then evalTactic (← `(tactic| ipra_alg with [*] using [$u]))
    else evalTactic (← `(tactic| ipra_alg with [*] using [$userLs,*, $u]))

private def evalLeBang (userLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma))
    (extra? : Option (TSyntax ``Lean.Parser.Tactic.simpLemma) := none) : TacticM Unit := do
  match extra? with
  | none =>
    if userLs.isEmpty then evalTactic (← `(tactic| ipra_le!))
    else evalTactic (← `(tactic| ipra_le! using [$userLs,*]))
  | some u =>
    if userLs.isEmpty then evalTactic (← `(tactic| ipra_le! using [$u]))
    else evalTactic (← `(tactic| ipra_le! using [$userLs,*, $u]))

private def tryCloseBranch (extras : Array Expr) (tac : TacticM Unit) : TacticM Bool :=
  assertExtraHints extras do
    try
      tac
      return (← getGoals).isEmpty
    catch _ => return false

/-! ## Tactic 2: `ipra_qcongr` -/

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

private partial def congrGo (eqHints : Array (Expr × Expr × Expr))
    (extras : Array Expr) (userLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma))
    (emitLeafSubgoal : Bool) (g : MVarId) (fuel : Nat := 16)
    (useAlgFallback : Bool := true) : TacticM (Array MVarId) := do
  let some (n, Γ, φ) ← parsePrfExpr? (← g.getType) | return #[g]
  let some (lhs, rhs) := matchFmEq? φ | return #[g]
  let lhs ← instantiateMVars lhs
  let rhs ← instantiateMVars rhs
  if ← isDefEqFast lhs rhs then
    g.assign (← mkEqRefl n Γ lhs)
    return #[]
  for (u, v, pf) in eqHints do
    if (← matchTermFast u lhs) && (← matchTermFast v rhs) then
      g.assign pf
      return #[]
    if (← matchTermFast v lhs) && (← matchTermFast u rhs) then
      g.assign (← mkEqSymm n Γ u v pf)
      return #[]
  if fuel == 0 then
    return #[g]

  let split2 (thm : Name) (l1 l2 r1 r2 : Expr) : TacticM (Array MVarId) := do
    let g1 ← mkEqMVar n Γ l1 r1
    let g2 ← mkEqMVar n Γ l2 r2
    g.assign (← mkAppOptM thm #[some n, some Γ, some l1, some r1, some l2, some r2, some g1, some g2])
    let s1 ← congrGo eqHints extras userLs emitLeafSubgoal g1.mvarId! (fuel - 1) useAlgFallback
    let s2 ← congrGo eqHints extras userLs emitLeafSubgoal g2.mvarId! (fuel - 1) useAlgFallback
    return s1 ++ s2

  let split1 (thm : Name) (l1 r1 : Expr) : TacticM (Array MVarId) := do
    let g1 ← mkEqMVar n Γ l1 r1
    g.assign (← mkAppOptM thm #[some n, some Γ, some l1, some r1, some g1])
    congrGo eqHints extras userLs emitLeafSubgoal g1.mvarId! (fuel - 1) useAlgFallback

  -- Metric & rational binary operators
  if lhs.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalHorner.qadd 3 &&
     rhs.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalHorner.qadd 3 then
    return ← split2 ``qadd_congr lhs.getAppArgs[1]! lhs.getAppArgs[2]! rhs.getAppArgs[1]! rhs.getAppArgs[2]!
  if lhs.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalHorner.qmul 3 &&
     rhs.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalHorner.qmul 3 then
    return ← split2 ``qmul_congr lhs.getAppArgs[1]! lhs.getAppArgs[2]! rhs.getAppArgs[1]! rhs.getAppArgs[2]!
  if lhs.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalMetric.qsub 3 &&
     rhs.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalMetric.qsub 3 then
    return ← split2 ``qsub_congr lhs.getAppArgs[1]! lhs.getAppArgs[2]! rhs.getAppArgs[1]! rhs.getAppArgs[2]!
  if lhs.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalMetric.qnegative 2 &&
     rhs.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalMetric.qnegative 2 then
    return ← split1 ``qnegative_congr lhs.getAppArgs[1]! rhs.getAppArgs[1]!
  if lhs.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalMetric.qnormSq 2 &&
     rhs.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalMetric.qnormSq 2 then
    return ← split1 ``qnormSq_congr lhs.getAppArgs[1]! rhs.getAppArgs[1]!
  if lhs.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalReciprocal.power 3 &&
     rhs.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalReciprocal.power 3 then
    return ← split2 ``power_congr lhs.getAppArgs[1]! lhs.getAppArgs[2]! rhs.getAppArgs[1]! rhs.getAppArgs[2]!
  if lhs.isAppOfArity ``LeanProofs.IPRA.Analysis.RationalArithmetic.add 3 &&
     rhs.isAppOfArity ``LeanProofs.IPRA.Analysis.RationalArithmetic.add 3 then
    return ← split2 ``RationalAlgebra.add_congr lhs.getAppArgs[1]! lhs.getAppArgs[2]! rhs.getAppArgs[1]! rhs.getAppArgs[2]!
  if lhs.isAppOfArity ``LeanProofs.IPRA.Analysis.RationalArithmetic.multiply 3 &&
     rhs.isAppOfArity ``LeanProofs.IPRA.Analysis.RationalArithmetic.multiply 3 then
    return ← split2 ``RationalAlgebra.multiply_congr lhs.getAppArgs[1]! lhs.getAppArgs[2]! rhs.getAppArgs[1]! rhs.getAppArgs[2]!
  if lhs.isAppOfArity ``LeanProofs.IPRA.Analysis.RationalArithmetic.negative 2 &&
     rhs.isAppOfArity ``LeanProofs.IPRA.Analysis.RationalArithmetic.negative 2 then
    return ← split1 ``RationalAlgebra.negative_congr lhs.getAppArgs[1]! rhs.getAppArgs[1]!

  -- Primitive `PTm` operators
  if lhs.isAppOfArity ``HAdd.hAdd 6 && rhs.isAppOfArity ``HAdd.hAdd 6 then
    return ← split2 ``mt_congr_add lhs.getAppArgs[4]! lhs.getAppArgs[5]! rhs.getAppArgs[4]! rhs.getAppArgs[5]!
  if lhs.isAppOfArity ``HMul.hMul 6 && rhs.isAppOfArity ``HMul.hMul 6 then
    return ← split2 ``mt_congr_mul lhs.getAppArgs[4]! lhs.getAppArgs[5]! rhs.getAppArgs[4]! rhs.getAppArgs[5]!
  if lhs.isAppOfArity ``LeanProofs.ConciseIPRA.PTm.succ 2 && rhs.isAppOfArity ``LeanProofs.ConciseIPRA.PTm.succ 2 then
    return ← split1 ``mt_congr_succ lhs.getAppArgs[1]! rhs.getAppArgs[1]!
  if lhs.isAppOfArity ``LeanProofs.IPRA.PTm.pred 2 && rhs.isAppOfArity ``LeanProofs.IPRA.PTm.pred 2 then
    return ← split1 ``mt_congr_pred lhs.getAppArgs[1]! rhs.getAppArgs[1]!
  if lhs.isAppOfArity ``LeanProofs.IPRA.PTm.monus 3 && rhs.isAppOfArity ``LeanProofs.IPRA.PTm.monus 3 then
    return ← split2 ``mt_congr_monus lhs.getAppArgs[1]! lhs.getAppArgs[2]! rhs.getAppArgs[1]! rhs.getAppArgs[2]!
  if lhs.isAppOfArity ``LeanProofs.IPRA.pairT 3 && rhs.isAppOfArity ``LeanProofs.IPRA.pairT 3 then
    return ← split2 ``mt_congr_pair lhs.getAppArgs[1]! lhs.getAppArgs[2]! rhs.getAppArgs[1]! rhs.getAppArgs[2]!
  if lhs.isAppOfArity ``LeanProofs.IPRA.fstT 2 && rhs.isAppOfArity ``LeanProofs.IPRA.fstT 2 then
    return ← split1 ``mt_congr_fst lhs.getAppArgs[1]! rhs.getAppArgs[1]!
  if lhs.isAppOfArity ``LeanProofs.IPRA.sndT 2 && rhs.isAppOfArity ``LeanProofs.IPRA.sndT 2 then
    return ← split1 ``mt_congr_snd lhs.getAppArgs[1]! rhs.getAppArgs[1]!
  if let some (f1, a1) := matchAp1? lhs then
    if let some (f2, a2) := matchAp1? rhs then
      if ← isDefEqFast f1 f2 then
        let g1 ← mkEqMVar n Γ a1 a2
        g.assign (← mkAppOptM ``mt_congr_ap1 #[some n, some Γ, some f1, some a1, some a2, some g1])
        return ← congrGo eqHints extras userLs emitLeafSubgoal g1.mvarId! (fuel - 1) useAlgFallback
  if let some (f1, a1, b1) := matchAp2? lhs then
    if let some (f2, a2, b2) := matchAp2? rhs then
      if ← isDefEqFast f1 f2 then
        let g1 ← mkEqMVar n Γ a1 a2
        let g2 ← mkEqMVar n Γ b1 b2
        g.assign (← mkAppOptM ``mt_congr_ap2 #[some n, some Γ, some f1, some a1, some a2, some b1, some b2, some g1, some g2])
        return (← congrGo eqHints extras userLs emitLeafSubgoal g1.mvarId! (fuel - 1) useAlgFallback) ++
          (← congrGo eqHints extras userLs emitLeafSubgoal g2.mvarId! (fuel - 1) useAlgFallback)
  if let some (f1, a1, b1, c1) := matchAp3? lhs then
    if let some (f2, a2, b2, c2) := matchAp3? rhs then
      if ← isDefEqFast f1 f2 then
        let g1 ← mkEqMVar n Γ a1 a2
        let g2 ← mkEqMVar n Γ b1 b2
        let g3 ← mkEqMVar n Γ c1 c2
        g.assign (← mkAppOptM ``mt_congr_ap3 #[some n, some Γ, some f1, some a1, some a2, some b1, some b2, some c1, some c2, some g1, some g2, some g3])
        return (← congrGo eqHints extras userLs emitLeafSubgoal g1.mvarId! (fuel - 1) useAlgFallback) ++
          (← congrGo eqHints extras userLs emitLeafSubgoal g2.mvarId! (fuel - 1) useAlgFallback) ++
          (← congrGo eqHints extras userLs emitLeafSubgoal g3.mvarId! (fuel - 1) useAlgFallback)

  -- Algebraic fallback via `ipra_alg`
  if useAlgFallback then
    let closed ← runSubgoalTactic g do
      let ok ← tryCloseBranch extras (evalAlg userLs)
      unless ok do throwError "ipra_alg failed on leaf"
    if closed then return #[]
  if emitLeafSubgoal then return #[g]
  throwError "ipra_qcongr: could not prove `{lhs} ≐ {rhs}`"

private def runCongrGoal (goal : MVarId) (eqHints : Array (Expr × Expr × Expr))
    (extras : Array Expr) (userLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma))
    (emitLeafSubgoal : Bool) : TacticM (Array MVarId) := do
  let origGoals ← getGoals
  setGoals [goal]
  let rem ← goal.withContext (congrGo eqHints extras userLs emitLeafSubgoal goal 16)
  setGoals origGoals
  return rem

private def extractEqHints (allHints : Array (Expr × Expr)) : MetaM (Array (Expr × Expr × Expr)) := do
  let mut eqs : Array (Expr × Expr × Expr) := #[]
  for (h, hφ) in allHints do
    if let some (u, v) := matchFmEq? hφ then
      eqs := eqs.push (u, v, h)
  return eqs

private def proveEqPure? (ctx : MetricCtx) (a b : Expr) (useAlgFallback : Bool := true) : TacticM (Option Expr) := do
  if ← isDefEqFast a b then
    return some (← mkEqRefl ctx.n ctx.Γ a)
  let m ← mkEqMVar ctx.n ctx.Γ a b
  let st ← saveState
  try
    let rem ← congrGo ctx.eqHints ctx.extras ctx.userLs false m.mvarId! 16 useAlgFallback
    if rem.isEmpty then
      return some (← instantiateMVars m)
    restoreState st
    return none
  catch _ =>
    restoreState st
    return none

/-! ## Tactic 3 & 4 Core Engine: Congruence & Radius Monotonicity -/

private def solveSideEqGoal (ctx : MetricCtx) (a b : Expr) : TacticM Expr := do
  let m ← mkEqMVar ctx.n ctx.Γ a b
  let rem ← congrGo ctx.eqHints ctx.extras ctx.userLs true m.mvarId! 16
  for r in rem do ctx.subgoals.modify (·.push r)
  return m

private def solveRadEqGoal (ctx : MetricCtx) (a b : Expr) : TacticM Expr := do
  if ← isDefEqFast a b then return ← mkEqRefl ctx.n ctx.Γ a
  let m ← mkEqMVar ctx.n ctx.Γ a b
  let st ← saveState
  let ok ← runSubgoalTactic m.mvarId! do
    if ← tryCloseBranch ctx.extras (evalTactic (← `(tactic| ipra_ring))) then return
    if ← tryCloseBranch ctx.extras (evalAlg ctx.userLs) then return
    throwError "rad eq fast failed"
  if ok then return ← instantiateMVars m
  restoreState st
  solveSideEqGoal ctx a b

private def solvePosGoal (ctx : MetricCtx) (target : Expr) : TacticM Expr := do
  if let some pf ← proveMetricPos? ctx.n ctx.Γ target ctx.posHints ctx.userSet then
    return pf
  let m ← mkLeMVar ctx.n ctx.Γ (mkApp (mkConst ``LeanProofs.IPRA.one) ctx.n) target
  let ok ← proveMetricPosWithFallback m.mvarId! ctx.posHints ctx.extras ctx.userLs ctx.userSet
  unless ok do ctx.subgoals.modify (·.push m.mvarId!)
  return m

private def solveRadLeGoal (ctx : MetricCtx) (L R : Expr) : TacticM Expr := do
  for (h, hφ) in ctx.allHints do
    if let some (a, b) := matchLe? hφ then
      if (← matchTermFast a L) && (← matchTermFast b R) then
        return h
  let Lz ← zetaReduceFast L
  let Rz ← zetaReduceFast R
  let hasLet := (Lz != L) || (Rz != R)
  let hasUnit := !ctx.userLs.isEmpty ||
    (Lz.find? (·.isConstOf ``LeanProofs.IPRA.Analysis.GaussianCoefficientNameBounds.unit)).isSome ||
    (Rz.find? (·.isConstOf ``LeanProofs.IPRA.Analysis.GaussianCoefficientNameBounds.unit)).isSome
  let unitL : TSyntax ``Lean.Parser.Tactic.simpLemma ←
    `(Lean.Parser.Tactic.simpLemma| LeanProofs.IPRA.Analysis.GaussianCoefficientNameBounds.unit)
  let zetaMain : TacticM Unit := do
    try
      let gCur ← getMainGoal
      let tyZ ← gCur.withContext (zetaReduceFast (← gCur.getType))
      replaceMainGoal [← gCur.change tyZ]
    catch _ => pure ()
  let tryEq (u? : Option (TSyntax ``Lean.Parser.Tactic.simpLemma)) : TacticM (Option Expr) := do
    let m ← mkLeMVar ctx.n ctx.Γ L R
    let st ← saveState
    let ok ← runSubgoalTactic m.mvarId! do
      evalTactic (← `(tactic| refine LeanProofs.IPRA.le_congr ?_ (.eqRefl _) (LeanProofs.IPRA.Order.le_refl _)))
      if ← tryCloseBranch ctx.extras (evalAlg ctx.userLs u?) then return
      if hasLet then
        if ← tryCloseBranch ctx.extras (do zetaMain; evalAlg ctx.userLs u?) then return
      if ← tryCloseBranch ctx.extras (evalTactic (← `(tactic| ipra_ring))) then return
      if hasLet then
        if ← tryCloseBranch ctx.extras (do zetaMain; evalTactic (← `(tactic| ipra_ring))) then return
      throwError "eq rad failed"
    if ok then return some m
    restoreState st
    return none
  let tryLe (u? : Option (TSyntax ``Lean.Parser.Tactic.simpLemma)) : TacticM (Option Expr) := do
    let m ← mkLeMVar ctx.n ctx.Γ L R
    let st ← saveState
    let ok ← runSubgoalTactic m.mvarId! do
      if ← tryCloseBranch ctx.extras (evalLeBang ctx.userLs u?) then return
      if hasLet then
        if ← tryCloseBranch ctx.extras (do zetaMain; evalLeBang ctx.userLs u?) then return
      throwError "le! rad failed"
    if ok then return some m
    restoreState st
    return none
  -- Tier 1: fast path without unfolding `unit`
  if let some m ← tryEq none then return m
  if let some m ← tryLe none then return m
  -- Tier 2: retry unfolding `unit` only when `unit` may occur
  if hasUnit then
    if let some m ← tryEq (some unitL) then return m
    if let some m ← tryLe (some unitL) then return m
  let mFail ← mkLeMVar ctx.n ctx.Γ L R
  ctx.subgoals.modify (·.push mFail.mvarId!)
  return mFail

private def mkMetricCtx (goal : MVarId) (n Γ : Expr) (withTerms? : Option (Array Term))
    (userLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) : TacticM MetricCtx := do
  let userSet ← userLsToSet userLs
  let (allHints, explicitHints, extras) ← collectHints n Γ withTerms?
  let (posHints, eqHints, explicitEqHints) ← goal.withContext do
    pure (← buildPosHints allHints, ← extractEqHints allHints, ← extractEqHints explicitHints)
  let subgoals ← IO.mkRef (#[] : Array MVarId)
  return { n, Γ, allHints, posHints, eqHints, explicitEqHints, extras, userLs, userSet, subgoals }

private partial def coerceFinish (ctx : MetricCtx) (gForm : MetricForm) (allowRadRelax : Bool)
    (curPf : Expr) (curForm : MetricForm) (fuel : Nat := 4) : TacticM Expr := do
  if fuel == 0 then throwError "unexpected recursion limit aligning metric forms"
  let (n, Γ) := (ctx.n, ctx.Γ)
  match curForm, gForm with
  | .dist z1 w1 A B, .dist z2 w2 C D =>
    let dirFwd ← matchTermFast z1 z2
    let rev1 ← matchTermFast w1 z2
    let dirFwdW ← matchTermFast w1 w2
    let revW ← matchTermFast z1 w2
    if !dirFwd && rev1 && revW then
      let hB ← solvePosGoal ctx B
      let sym ← mkDistSymm n Γ z1 w1 A B hB curPf
      return ← coerceFinish ctx gForm allowRadRelax sym (.dist w1 z1 A B) (fuel - 1)
    let pfAligned ← do
      if dirFwd && dirFwdW then pure curPf
      else
        let eqFwd1 ←
          if dirFwd then pure (some (← mkEqRefl n Γ z1))
          else proveEqPure? ctx z1 z2 false
        let eqFwd2 ←
          if dirFwdW then pure (some (← mkEqRefl n Γ w1))
          else proveEqPure? ctx w1 w2 false
        if eqFwd1.isSome && eqFwd2.isSome then
          mkDistCongr n Γ z1 z2 w1 w2 A A B B eqFwd1.get! eqFwd2.get!
            (← mkEqRefl n Γ A) (← mkEqRefl n Γ B) curPf
        else
          let eqRev1 ←
            if rev1 then pure (some (← mkEqRefl n Γ w1))
            else proveEqPure? ctx w1 z2 false
          let eqRev2 ←
            if revW then pure (some (← mkEqRefl n Γ z1))
            else proveEqPure? ctx z1 w2 false
          if eqRev1.isSome && eqRev2.isSome then
            let hB ← solvePosGoal ctx B
            let sym ← mkDistSymm n Γ z1 w1 A B hB curPf
            mkDistCongr n Γ w1 z2 z1 w2 A A B B eqRev1.get! eqRev2.get!
              (← mkEqRefl n Γ A) (← mkEqRefl n Γ B) sym
          else
            let revAlg? ←
              if !dirFwd && !dirFwdW then
                match ← proveEqPure? ctx w1 z2 true with
                | some e1 =>
                  match ← proveEqPure? ctx z1 w2 true with
                  | some e2 => pure (some (e1, e2))
                  | none => pure none
                | none => pure none
              else pure none
            if let some (e1, e2) := revAlg? then
              let hB ← solvePosGoal ctx B
              let sym ← mkDistSymm n Γ z1 w1 A B hB curPf
              mkDistCongr n Γ w1 z2 z1 w2 A A B B e1 e2
                (← mkEqRefl n Γ A) (← mkEqRefl n Γ B) sym
            else
              let ez ← solveSideEqGoal ctx z1 z2
              let ew ← solveSideEqGoal ctx w1 w2
              mkDistCongr n Γ z1 z2 w1 w2 A A B B ez ew
                (← mkEqRefl n Γ A) (← mkEqRefl n Γ B) curPf
    if (← isDefEqFast A C) && (← isDefEqFast B D) then
      return pfAligned
    unless allowRadRelax do
      let eA ← solveRadEqGoal ctx A C
      let eB ← solveRadEqGoal ctx B D
      return ← mkDistCongr n Γ z2 z2 w2 w2 A C B D
        (← mkEqRefl n Γ z2) (← mkEqRefl n Γ w2) eA eB pfAligned
    if ← isDefEqFast B D then
      let hB ← solvePosGoal ctx B
      let hAC ← solveRadLeGoal ctx A C
      return ← mkAppOptM ``distance_radius_mono_same
        #[some n, some Γ, some z2, some w2, some A, some C, some B, some hB, some hAC, some pfAligned]
    if ← isDefEqFast A C then
      let hD ← solvePosGoal ctx D
      let hDB ← solveRadLeGoal ctx D B
      return ← mkAppOptM ``distance_radius_mono_den
        #[some n, some Γ, some z2, some w2, some A, some B, some D, some hD, some hDB, some pfAligned]
    let hB ← solvePosGoal ctx B
    let hD ← solvePosGoal ctx D
    let hrad ← solveRadLeGoal ctx (← mkPMul A D) (← mkPMul C B)
    mkAppOptM ``distance_radius_mono
      #[some n, some Γ, some z2, some w2, some A, some B, some C, some D, some hB, some hD, some hrad, some pfAligned]

  | .bound z1 A B, .bound z2 C D =>
    let pfAligned ←
      if ← matchTermFast z1 z2 then pure curPf
      else mkBoundCongrZ n Γ z1 z2 A B (← solveSideEqGoal ctx z1 z2) curPf
    if (← isDefEqFast A C) && (← isDefEqFast B D) then
      return pfAligned
    unless allowRadRelax do
      let eA ← solveRadEqGoal ctx A C
      let eB ← solveRadEqGoal ctx B D
      return ← mkBoundCongr n Γ z2 z2 A C B D (← mkEqRefl n Γ z2) eA eB pfAligned
    if ← isDefEqFast B D then
      let hB ← solvePosGoal ctx B
      let hAC ← solveRadLeGoal ctx A C
      return ← mkAppOptM ``bounded_radius_mono_same
        #[some n, some Γ, some z2, some A, some C, some B, some hB, some hAC, some pfAligned]
    if ← isDefEqFast A C then
      let hD ← solvePosGoal ctx D
      let hDB ← solveRadLeGoal ctx D B
      return ← mkAppOptM ``bounded_radius_mono_den
        #[some n, some Γ, some z2, some A, some B, some D, some hD, some hDB, some pfAligned]
    let hB ← solvePosGoal ctx B
    let hD ← solvePosGoal ctx D
    let hrad ← solveRadLeGoal ctx (← mkPMul A D) (← mkPMul C B)
    mkAppOptM ``bounded_radius_mono
      #[some n, some Γ, some z2, some A, some B, some C, some D, some hB, some hD, some hrad, some pfAligned]

  | .dist z1 w1 A B, .bound z2 C D =>
    if z2.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalMetric.qsub 3 then
      return ← coerceFinish ctx (.dist z2.getAppArgs[1]! z2.getAppArgs[2]! C D) allowRadRelax curPf curForm (fuel - 1)
    let qz := mkApp (mkConst ``LeanProofs.IPRA.Analysis.GaussianRationalHorner.qzero) n
    if ← matchTermFast w1 qz then
      let hB ← solvePosGoal ctx B
      let bPf ← mkAppOptM ``bounded_of_distance_zero #[some n, some Γ, some z1, some A, some B, some hB, some curPf]
      coerceFinish ctx gForm allowRadRelax bPf (.bound z1 A B) (fuel - 1)
    else if ← matchTermFast z1 qz then
      let hB ← solvePosGoal ctx B
      let sym ← mkDistSymm n Γ z1 w1 A B hB curPf
      let bPf ← mkAppOptM ``bounded_of_distance_zero #[some n, some Γ, some w1, some A, some B, some hB, some sym]
      coerceFinish ctx gForm allowRadRelax bPf (.bound w1 A B) (fuel - 1)
    else
      throwError "cannot match `distanceBounded {z1} {w1}` to `bounded {z2}` (neither endpoint is `qzero`)"

  | .bound z1 A B, .dist z2 w2 _ _ =>
    if z1.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalMetric.qsub 3 then
      return ← coerceFinish ctx gForm allowRadRelax curPf (.dist z1.getAppArgs[1]! z1.getAppArgs[2]! A B) (fuel - 1)
    let qz := mkApp (mkConst ``LeanProofs.IPRA.Analysis.GaussianRationalHorner.qzero) n
    if (← matchTermFast w2 qz) || (← matchTermFast z2 qz) then
      let hB ← solvePosGoal ctx B
      let dPf ← mkAppOptM ``distance_zero_of_bounded #[some n, some Γ, some z1, some A, some B, some hB, some curPf]
      coerceFinish ctx gForm allowRadRelax dPf (.dist z1 qz A B) (fuel - 1)
    else
      throwError "cannot match `bounded {z1}` to `distanceBounded {z2} {w2}` (neither target endpoint is `qzero`)"

private def coerceMetricToGoal (ctx : MetricCtx) (goal : MVarId) (goalφ srcPf srcTy : Expr)
    (allowRadRelax : Bool) : TacticM Unit := do
  goal.withContext do
    let some gForm ← asMetricForm? goalφ ctx.userSet
      | throwError "expected `bounded` or `distanceBounded` goal, got `{goalφ}`"
    let some sForm ← asMetricForm? srcTy ctx.userSet
      | throwError "expected `bounded` or `distanceBounded` source derivation, got `{srcTy}`"
    let resPf ← coerceFinish ctx gForm allowRadRelax srcPf sForm 4
    goal.assign resPf

/-! ## Tactic 5: `ipra_metric_chain` -/

private inductive ChainLink where
  | dist (pf z w A B : Expr)
  | norm (pf z A B : Expr)
  | eqv (pf u v : Expr)

private def parseChainLink (e ty : Expr) (userSet : NameSet) : TacticM ChainLink := do
  let peeled ← peelMetricDef ty userSet
  if let some (z, w, A, B) := matchDistanceBounded? peeled then
    return .dist e z w A B
  if let some (z, A, B) := matchBounded? peeled then
    return .norm e z A B
  if let some (u, v) := matchFmEq? peeled then
    return .eqv e u v
  throwError "ipra_metric_chain: expected `distanceBounded`, `bounded`, or `≐` link, got `{ty}`"

private def runMetricChainEmpty (ctx : MetricCtx) (goal : MVarId) (goalφ : Expr) (gForm : MetricForm) :
    TacticM (Array MVarId) := do
  let (n, Γ) := (ctx.n, ctx.Γ)
  match gForm with
  | .dist z w A B =>
    let hB ← solvePosGoal ctx B
    let reflPf ← mkAppOptM ``distance_refl #[some n, some Γ, some z, some A, some B, some hB]
    let finalPf ←
      if ← matchTermFast z w then pure reflPf
      else
        let ew ← solveSideEqGoal ctx z w
        mkDistCongrR n Γ z z w A B ew reflPf
    goal.assign finalPf
    ctx.subgoals.get
  | .bound z _ _ =>
    let qz := mkApp (mkConst ``LeanProofs.IPRA.Analysis.GaussianRationalHorner.qzero) n
    let qzeroPf ← mkAppOptM ``bounded_qzero #[some n, some Γ]
    let z0 := mkApp (mkConst ``LeanProofs.ConciseIPRA.PTm.zero) n
    let p1 := mkApp (mkConst ``LeanProofs.IPRA.one) n
    let pf0 ←
      if ← matchTermFast qz z then pure qzeroPf
      else
        let ez ← solveSideEqGoal ctx qz z
        mkBoundCongrZ n Γ qz z z0 p1 ez qzeroPf
    let pf0Ty := mkAppN (mkConst ``LeanProofs.IPRA.Analysis.GaussianRationalMetric.bounded) #[n, z, z0, p1]
    coerceMetricToGoal ctx goal goalφ pf0 pf0Ty true
    ctx.subgoals.get

private def alignEqRight (ctx : MetricCtx) (curW u v eqPf : Expr) : TacticM (Expr × Expr) := do
  let (n, Γ) := (ctx.n, ctx.Γ)
  if ← matchTermFast curW u then return (v, eqPf)
  if ← matchTermFast curW v then
    return (u, ← mkEqSymm n Γ u v eqPf)
  if let some bridge ← proveEqPure? ctx curW u then
    return (v, ← mkEqTrans n Γ curW u v bridge eqPf)
  if let some bridge ← proveEqPure? ctx curW v then
    let sym ← mkEqSymm n Γ u v eqPf
    return (u, ← mkEqTrans n Γ curW v u bridge sym)
  throwError "ipra_metric_chain: equality `{u} ≐ {v}` does not match frontier `{curW}`"

private def alignDistTo (ctx : MetricCtx) (target z w A B pf : Expr) (strict : Bool) :
    TacticM (Expr × Expr × Expr) := do
  let (n, Γ) := (ctx.n, ctx.Γ)
  if ← matchTermFast z target then return (z, w, pf)
  if ← matchTermFast w target then
    let hB ← solvePosGoal ctx B
    return (w, z, ← mkDistSymm n Γ z w A B hB pf)
  if let some bridge ← proveEqPure? ctx z target then
    return (target, w, ← mkDistCongrL n Γ z target w A B bridge pf)
  if let some bridge ← proveEqPure? ctx w target then
    let hB ← solvePosGoal ctx B
    let sym ← mkDistSymm n Γ z w A B hB pf
    return (target, z, ← mkDistCongrL n Γ w target z A B bridge sym)
  if strict then
    throwError "ipra_metric_chain: distance link `{z} ↔ {w}` does not connect to frontier `{target}`"
  return (z, w, pf)

private def matchMul? (e : Expr) : Option (Expr × Expr) :=
  if e.isAppOfArity ``HMul.hMul 6 then
    let a := e.getAppArgs; some (a[4]!, a[5]!)
  else none

private def combineDistLinks (ctx : MetricCtx) (z w wNew A B C D pf1 pf2 : Expr) :
    TacticM (MetricForm × Expr) := do
  let (n, Γ) := (ctx.n, ctx.Γ)
  let tryPos (t : Expr) : MetaM (Option Expr) := proveMetricPos? n Γ t ctx.posHints ctx.userSet
  let hB ← solvePosGoal ctx B
  if ← isDefEqFast B D then
    let pf ← mkAppOptM ``distance_triangle_same
      #[some n, some Γ, some z, some w, some wNew, some A, some C, some B, some hB, some pf1, some pf2]
    return (.dist z wNew (← mkPAdd A C) B, pf)
  if let some (X, Y) := matchMul? D then
    if ← isDefEqFast Y B then
      if let some hX ← tryPos X then
        let pf ← mkAppOptM ``distance_triangle_scaled_left
          #[some n, some Γ, some z, some w, some wNew, some A, some B, some C, some X, some hB, some hX, some pf1, some pf2]
        return (.dist z wNew (← mkPAdd (← mkPMul A X) C) (← mkPMul X B), pf)
    if ← isDefEqFast X B then
      if let some hY ← tryPos Y then
        let pf ← mkAppOptM ``mt_dist_triangle_scaled_left_r
          #[some n, some Γ, some z, some w, some wNew, some A, some B, some C, some Y, some hB, some hY, some pf1, some pf2]
        return (.dist z wNew (← mkPAdd (← mkPMul A Y) C) (← mkPMul B Y), pf)
  if let some (X, Y) := matchMul? B then
    if ← isDefEqFast Y D then
      if let some hX ← tryPos X then
        if let some hD ← tryPos D then
          let pf ← mkAppOptM ``mt_dist_triangle_scaled_right_l
            #[some n, some Γ, some z, some w, some wNew, some A, some D, some C, some X, some hD, some hX, some pf1, some pf2]
          return (.dist z wNew (← mkPAdd A (← mkPMul C X)) (← mkPMul X D), pf)
    if ← isDefEqFast X D then
      if let some hY ← tryPos Y then
        if let some hD ← tryPos D then
          let pf ← mkAppOptM ``mt_dist_triangle_scaled_right_r
            #[some n, some Γ, some z, some w, some wNew, some A, some D, some C, some Y, some hD, some hY, some pf1, some pf2]
          return (.dist z wNew (← mkPAdd A (← mkPMul C Y)) (← mkPMul D Y), pf)
  if let (some (B₁, B₂), some (D₁, D₂)) := (matchMul? B, matchMul? D) then
    if ← isDefEqFast B₂ D₂ then
      if let (some hB₁, some hD₁, some hB₂) := (← tryPos B₁, ← tryPos D₁, ← tryPos B₂) then
        let pf ← mkAppOptM ``distance_triangle_common_factor
          #[some n, some Γ, some z, some w, some wNew, some A, some B₁, some C, some D₁, some B₂,
            some hB₁, some hD₁, some hB₂, some pf1, some pf2]
        return (.dist z wNew (← mkPAdd (← mkPMul A D₁) (← mkPMul C B₁)) (← mkPMul (← mkPMul B₁ D₁) B₂), pf)
    if ← isDefEqFast B₁ D₁ then
      if let (some hB₂, some hD₂, some hB₁) := (← tryPos B₂, ← tryPos D₂, ← tryPos B₁) then
        let pf ← mkAppOptM ``mt_dist_triangle_common_left
          #[some n, some Γ, some z, some w, some wNew, some A, some B₂, some C, some D₂, some B₁,
            some hB₂, some hD₂, some hB₁, some pf1, some pf2]
        return (.dist z wNew (← mkPAdd (← mkPMul A D₂) (← mkPMul C B₂)) (← mkPMul B₁ (← mkPMul B₂ D₂)), pf)
  let hD ← solvePosGoal ctx D
  let pf ← mkAppOptM ``distance_triangle
    #[some n, some Γ, some z, some w, some wNew, some A, some B, some C, some D, some hB, some hD, some pf1, some pf2]
  return (.dist z wNew (← mkPAdd (← mkPMul A D) (← mkPMul C B)) (← mkPMul B D), pf)

private def combineDistNorm (ctx : MetricCtx) (z w A B C D pfDist pfNorm : Expr) :
    TacticM (MetricForm × Expr) := do
  let (n, Γ) := (ctx.n, ctx.Γ)
  let hB ← solvePosGoal ctx B
  if ← isDefEqFast B D then
    let pf ← mkAppOptM ``norm_from_distance_same
      #[some n, some Γ, some z, some w, some A, some C, some B, some hB, some pfDist, some pfNorm]
    return (.bound z (← mkPAdd A C) B, pf)
  let hD ← solvePosGoal ctx D
  let pf ← mkAppOptM ``norm_from_distance
    #[some n, some Γ, some z, some w, some A, some B, some C, some D, some hB, some hD, some pfDist, some pfNorm]
  return (.bound z (← mkPAdd (← mkPMul A D) (← mkPMul C B)) (← mkPMul B D), pf)

private def stepMetricChain (ctx : MetricCtx) (goalStart : Expr)
    (leadEq? : Option (Expr × Expr × Expr)) (state? : Option MetricForm) (statePf : Expr)
    (link : ChainLink) : TacticM (Option (Expr × Expr × Expr) × Option MetricForm × Expr) := do
  let (n, Γ) := (ctx.n, ctx.Γ)
  match state?, link with
  | none, .eqv pf u v =>
    let curPt := match leadEq? with | some (_, cur, _) => cur | none => goalStart
    let (nextPt, stepEq) ← alignEqRight ctx curPt u v pf
    match leadEq? with
    | none => return (some (goalStart, nextPt, stepEq), none, statePf)
    | some (s, _, prev) =>
      return (some (s, nextPt, ← mkEqTrans n Γ s curPt nextPt prev stepEq), none, statePf)
  | none, .dist pf z w A B =>
    let curStart := match leadEq? with | some (_, cur, _) => cur | none => goalStart
    let (z', w', pf') ← alignDistTo ctx curStart z w A B pf false
    let (zFinal, pfFinal) ← match leadEq? with
      | none => pure (z', pf')
      | some (s, _, eqL) =>
        pure (s, ← mkDistCongrL n Γ z' s w' A B (← mkEqSymm n Γ s z' eqL) pf')
    return (none, some (.dist zFinal w' A B), pfFinal)
  | none, .norm pf z A B =>
    return (leadEq?, some (.bound z A B), pf)
  | some (.dist z w A B), .eqv pf u v =>
    let (w', stepEq) ← alignEqRight ctx w u v pf
    return (leadEq?, some (.dist z w' A B), ← mkDistCongrR n Γ z w w' A B stepEq statePf)
  | some (.dist z w A B), .dist pf2 z2 w2 C D =>
    let (_, wNew, pf2Aligned) ← alignDistTo ctx w z2 w2 C D pf2 true
    let (nextForm, nextPf) ← combineDistLinks ctx z w wNew A B C D statePf pf2Aligned
    return (leadEq?, some nextForm, nextPf)
  | some (.dist z w A B), .norm pf2 u C D =>
    let pf2Aligned ← do
      if ← matchTermFast w u then pure pf2
      else if w.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalMetric.qnegative 2 &&
          (← matchTermFast w.getAppArgs[1]! u) then
        let hD ← solvePosGoal ctx D
        mkAppOptM ``bounded_negative #[some n, some Γ, some u, some C, some D, some hD, some pf2]
      else if let some bridge ← proveEqPure? ctx u w then
        mkBoundCongrZ n Γ u w C D bridge pf2
      else
        throwError "ipra_metric_chain: norm link `bounded {u}` does not match frontier `{w}`"
    let (nextForm, nextPf) ← combineDistNorm ctx z w A B C D statePf pf2Aligned
    return (leadEq?, some nextForm, nextPf)
  | some (.bound z0 A B), .dist pf2 z2 w2 C D =>
    let hD ← solvePosGoal ctx D
    let (zNew, pf2Aligned) ← do
      if ← matchTermFast z2 z0 then
        pure (w2, ← mkDistSymm n Γ z2 w2 C D hD pf2)
      else if ← matchTermFast w2 z0 then
        pure (z2, pf2)
      else
        throwError "ipra_metric_chain: cannot prepend `bounded {z0}` before `distanceBounded {z2} {w2}`"
    let (nextForm, nextPf) ← combineDistNorm ctx zNew z0 C D A B pf2Aligned statePf
    return (leadEq?, some nextForm, nextPf)
  | some (.bound z A B), .eqv pf u v =>
    let (z', stepEq) ← alignEqRight ctx z u v pf
    return (leadEq?, some (.bound z' A B), ← mkBoundCongrZ n Γ z z' A B stepEq statePf)
  | some (.bound _ _ _), .norm _ _ _ _ =>
    throwError "ipra_metric_chain: unexpected second `bounded` term after an existing `bounded` state"

private def runMetricChain (goal : MVarId) (linkTerms : Array Term)
    (withTerms? : Option (Array Term)) (userLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) :
    TacticM (Array MVarId) := do
  let (n, Γ, goalφ) ← parsePrfGoal goal
  let ctx ← mkMetricCtx goal n Γ withTerms? userLs
  goal.withContext do
    let some gForm ← asMetricForm? goalφ ctx.userSet
      | throwError "ipra_metric_chain: expected `bounded` or `distanceBounded` goal, got `{goalφ}`"
    if linkTerms.isEmpty then
      return ← runMetricChainEmpty ctx goal goalφ gForm
    let links ← linkTerms.mapM fun stx => do
      let (e, ty) ← elabPrfTerm m!"chain link `{stx}`" stx n Γ
      parseChainLink e ty ctx.userSet
    let goalStart := match gForm with
      | .dist z _ _ _ => z
      | .bound z _ _ =>
        if z.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalMetric.qsub 3 then z.getAppArgs[1]! else z
    let mut leadEq? : Option (Expr × Expr × Expr) := none
    let mut state? : Option MetricForm := none
    let mut statePf : Expr := default
    for link in links do
      let (l', s', p') ← stepMetricChain ctx goalStart leadEq? state? statePf link
      leadEq? := l'
      state? := s'
      statePf := p'
    let some finalState := state? | throwError "ipra_metric_chain: chain produced no metric bound"
    let finalTy := match finalState with
      | .dist z w A B => mkAppN (mkConst ``LeanProofs.IPRA.Analysis.GaussianRationalMetric.distanceBounded) #[n, z, w, A, B]
      | .bound z A B => mkAppN (mkConst ``LeanProofs.IPRA.Analysis.GaussianRationalMetric.bounded) #[n, z, A, B]
    coerceMetricToGoal ctx goal goalφ statePf finalTy true
    ctx.subgoals.get

/-! ## Tactic 6: `ipra_bound_arith` -/

private structure SynthBound where
  pf : Expr
  A : Expr
  B : Expr
  hB : Option Expr := none

private def SynthBound.getPos (ctx : MetricCtx) (s : SynthBound) : TacticM Expr :=
  match s.hB with
  | some pf => pure pf
  | none => solvePosGoal ctx s.B

private def synthMulBound (ctx : MetricCtx) (x y : Expr) (sx sy : SynthBound) : TacticM SynthBound := do
  let (n, Γ) := (ctx.n, ctx.Γ)
  let p1 := mkApp (mkConst ``LeanProofs.IPRA.one) n
  let AC ← mkPMul sx.A sy.A
  let b1 ← isDefEqFast sx.B p1
  let b2 ← isDefEqFast sy.B p1
  if b1 && b2 then
    let pf ← mkAppOptM ``bounded_product_one #[some n, some Γ, some x, some y, some sx.A, some sy.A, some sx.pf, some sy.pf]
    return { pf, A := AC, B := p1, hB := some (← mkAppOptM ``mt_le_refl_one #[some n, some Γ]) }
  if b1 then
    let hyB ← sy.getPos ctx
    let pf ← mkAppOptM ``bounded_product_one_left #[some n, some Γ, some x, some y, some sx.A, some sy.A, some sy.B, some hyB, some sx.pf, some sy.pf]
    return { pf, A := AC, B := sy.B, hB := some hyB }
  if b2 then
    let hxB ← sx.getPos ctx
    let pf ← mkAppOptM ``bounded_product_one_right #[some n, some Γ, some x, some y, some sx.A, some sx.B, some sy.A, some hxB, some sx.pf, some sy.pf]
    return { pf, A := AC, B := sx.B, hB := some hxB }
  let hxB ← sx.getPos ctx
  let hyB ← sy.getPos ctx
  let pf ← mkAppOptM ``bounded_product #[some n, some Γ, some x, some y, some sx.A, some sx.B, some sy.A, some sy.B, some hxB, some hyB, some sx.pf, some sy.pf]
  let hBD ← mkAppOptM ``mt_pos_prod #[some n, some Γ, some sx.B, some sy.B, some hxB, some hyB]
  return { pf, A := AC, B := ← mkPMul sx.B sy.B, hB := some hBD }

private def synthAddBound (ctx : MetricCtx) (x y : Expr) (sx sy : SynthBound) : TacticM SynthBound := do
  let (n, Γ) := (ctx.n, ctx.Γ)
  if ← isDefEqFast sx.B sy.B then
    let hxB ← sx.getPos ctx
    let pf ← mkAppOptM ``bounded_sum_same #[some n, some Γ, some x, some y, some sx.A, some sy.A, some sx.B, some hxB, some sx.pf, some sy.pf]
    return { pf, A := ← mkPAdd sx.A sy.A, B := sx.B, hB := some hxB }
  let hxB ← sx.getPos ctx
  let hyB ← sy.getPos ctx
  let pf ← mkAppOptM ``bounded_sum #[some n, some Γ, some x, some y, some sx.A, some sx.B, some sy.A, some sy.B, some hxB, some hyB, some sx.pf, some sy.pf]
  let numNew ← mkPAdd (← mkPMul sx.A sy.B) (← mkPMul sy.A sx.B)
  let hBD ← mkAppOptM ``mt_pos_prod #[some n, some Γ, some sx.B, some sy.B, some hxB, some hyB]
  return { pf, A := numNew, B := ← mkPMul sx.B sy.B, hB := some hBD }

private def synthSubBound (ctx : MetricCtx) (x y : Expr) (sx sy : SynthBound) : TacticM SynthBound := do
  let (n, Γ) := (ctx.n, ctx.Γ)
  let p1 := mkApp (mkConst ``LeanProofs.IPRA.one) n
  if (← isDefEqFast sx.B p1) && (← isDefEqFast sy.B p1) then
    let pf ← mkAppOptM ``bounded_difference_one #[some n, some Γ, some x, some y, some sx.A, some sy.A, some sx.pf, some sy.pf]
    return { pf, A := ← mkPAdd sx.A sy.A, B := p1, hB := some (← mkAppOptM ``mt_le_refl_one #[some n, some Γ]) }
  if ← isDefEqFast sx.B sy.B then
    let hxB ← sx.getPos ctx
    let pf ← mkAppOptM ``bounded_difference_same #[some n, some Γ, some x, some y, some sx.A, some sy.A, some sx.B, some hxB, some sx.pf, some sy.pf]
    return { pf, A := ← mkPAdd sx.A sy.A, B := sx.B, hB := some hxB }
  let hxB ← sx.getPos ctx
  let hyB ← sy.getPos ctx
  let pf ← mkAppOptM ``bounded_difference #[some n, some Γ, some x, some y, some sx.A, some sx.B, some sy.A, some sy.B, some hxB, some hyB, some sx.pf, some sy.pf]
  let numNew ← mkPAdd (← mkPMul sx.A sy.B) (← mkPMul sy.A sx.B)
  let hBD ← mkAppOptM ``mt_pos_prod #[some n, some Γ, some sx.B, some sy.B, some hxB, some hyB]
  return { pf, A := numNew, B := ← mkPMul sx.B sy.B, hB := some hBD }

private partial def synthesizeBound? (ctx : MetricCtx) (e : Expr) (fuel : Nat := 24)
    (visited : Array Expr := #[]) : TacticM (Option SynthBound) := do
  let cur ← instantiateMVars e
  if fuel == 0 then return none
  if visited.any (· == cur) then return none
  let vis := visited.push cur
  let (n, Γ) := (ctx.n, ctx.Γ)
  let qz := mkApp (mkConst ``LeanProofs.IPRA.Analysis.GaussianRationalHorner.qzero) n

  for (h, hφ) in ctx.allHints do
    let peeled ← peelMetricDef hφ ctx.userSet
    if let some (z, A, B) := matchBounded? peeled then
      if ← matchTermFast z cur then
        return some { pf := h, A, B, hB := none }
    if let some (z, w, A, B) := matchDistanceBounded? peeled then
      if (← matchTermFast z cur) && (← matchTermFast w qz) then
        let hB ← solvePosGoal ctx B
        let pfB ← mkAppOptM ``bounded_of_distance_zero #[some n, some Γ, some z, some A, some B, some hB, some h]
        return some { pf := pfB, A, B, hB := some hB }
      if (← matchTermFast z qz) && (← matchTermFast w cur) then
        let hB ← solvePosGoal ctx B
        let sym ← mkDistSymm n Γ z w A B hB h
        let pfB ← mkAppOptM ``bounded_of_distance_zero #[some n, some Γ, some w, some A, some B, some hB, some sym]
        return some { pf := pfB, A, B, hB := some hB }

  for (u, v, eqPf) in ctx.explicitEqHints do
    if ← matchTermFast u cur then
      if !vis.any (· == v) then
        if let some sv ← synthesizeBound? ctx v (fuel - 1) vis then
          let pf' ← mkBoundCongrZ n Γ v cur sv.A sv.B (← mkEqSymm n Γ u v eqPf) sv.pf
          return some { sv with pf := pf' }
    if ← matchTermFast v cur then
      if !vis.any (· == u) then
        if let some su ← synthesizeBound? ctx u (fuel - 1) vis then
          let pf' ← mkBoundCongrZ n Γ u cur su.A su.B eqPf su.pf
          return some { su with pf := pf' }

  let p1 := mkApp (mkConst ``LeanProofs.IPRA.one) n
  let p0 := mkApp (mkConst ``LeanProofs.ConciseIPRA.PTm.zero) n
  if cur.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalReciprocal.qone 1 then
    let pf ← mkAppOptM ``qone_bounded #[some n, some Γ]
    let hB ← mkAppOptM ``mt_le_refl_one #[some n, some Γ]
    return some { pf, A := p1, B := p1, hB := some hB }
  if cur.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalHorner.qzero 1 then
    let pf ← mkAppOptM ``bounded_qzero #[some n, some Γ]
    let hB ← mkAppOptM ``mt_le_refl_one #[some n, some Γ]
    return some { pf, A := p0, B := p1, hB := some hB }
  if cur.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalMetric.qnegative 2 then
    let x := cur.getAppArgs[1]!
    if let some sx ← synthesizeBound? ctx x (fuel - 1) vis then
      let hxB ← sx.getPos ctx
      let pf ← mkAppOptM ``bounded_negative #[some n, some Γ, some x, some sx.A, some sx.B, some hxB, some sx.pf]
      return some { pf, A := sx.A, B := sx.B, hB := some hxB }
  if cur.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalHorner.qmul 3 then
    let (x, y) := (cur.getAppArgs[1]!, cur.getAppArgs[2]!)
    if let some sx ← synthesizeBound? ctx x (fuel - 1) vis then
      if let some sy ← synthesizeBound? ctx y (fuel - 1) vis then
        return some (← synthMulBound ctx x y sx sy)
  if cur.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalHorner.qadd 3 then
    let (x, y) := (cur.getAppArgs[1]!, cur.getAppArgs[2]!)
    if let some sx ← synthesizeBound? ctx x (fuel - 1) vis then
      if let some sy ← synthesizeBound? ctx y (fuel - 1) vis then
        return some (← synthAddBound ctx x y sx sy)
  if cur.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalMetric.qsub 3 then
    let (x, y) := (cur.getAppArgs[1]!, cur.getAppArgs[2]!)
    if let some sx ← synthesizeBound? ctx x (fuel - 1) vis then
      if let some sy ← synthesizeBound? ctx y (fuel - 1) vis then
        return some (← synthSubBound ctx x y sx sy)
  if cur.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalReciprocal.power 3 then
    let (x, k) := (cur.getAppArgs[1]!, cur.getAppArgs[2]!)
    if let some sx ← synthesizeBound? ctx x (fuel - 1) vis then
      let pwA ← mkAppOptM ``LeanProofs.IPRA.pw #[some n, some sx.A, some k]
      if ← isDefEqFast sx.B p1 then
        if ← isDefEqFast sx.A p1 then
          let pf ← mkAppOptM ``bounded_power_one_one #[some n, some Γ, some x, some k, some sx.pf]
          let hB' ← mkAppOptM ``mt_le_refl_one #[some n, some Γ]
          return some { pf, A := p1, B := p1, hB := some hB' }
        let pf ← mkAppOptM ``bounded_power_one #[some n, some Γ, some x, some sx.A, some k, some sx.pf]
        let hB' ← mkAppOptM ``mt_le_refl_one #[some n, some Γ]
        return some { pf, A := pwA, B := p1, hB := some hB' }
      let hxB ← sx.getPos ctx
      let pf ← mkAppOptM ``bounded_power #[some n, some Γ, some x, some sx.A, some sx.B, some k, some hxB, some sx.pf]
      let pwB ← mkAppOptM ``LeanProofs.IPRA.pw #[some n, some sx.B, some k]
      let hB' ← mkAppOptM ``mt_pw_pos #[some n, some Γ, some sx.B, some k, some hxB]
      return some { pf, A := pwA, B := pwB, hB := some hB' }
  if cur.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalReciprocal.reciprocal 2 then
    let x := cur.getAppArgs[1]!
    for (h, hφ) in ctx.allHints do
      if let some (q, R) := matchNormLower? hφ then
        if ← matchTermFast q x then
          let hR ← solvePosGoal ctx R
          let pf ← mkAppOptM ``inverse_bound #[some n, some Γ, some x, some R, some hR, some h]
          return some { pf, A := p1, B := R, hB := some hR }
  for (u, v, eqPf) in ctx.eqHints do
    if ← matchTermFast u cur then
      if !vis.any (· == v) then
        if let some sv ← synthesizeBound? ctx v (fuel - 1) vis then
          let pf' ← mkBoundCongrZ n Γ v cur sv.A sv.B (← mkEqSymm n Γ u v eqPf) sv.pf
          return some { sv with pf := pf' }
    if ← matchTermFast v cur then
      if !vis.any (· == u) then
        if let some su ← synthesizeBound? ctx u (fuel - 1) vis then
          let pf' ← mkBoundCongrZ n Γ u cur su.A su.B eqPf su.pf
          return some { su with pf := pf' }
  if let some cur' ← unfoldStepUser? cur ctx.userSet then
    return ← synthesizeBound? ctx cur' (fuel - 1) vis
  return none

end LeanProofs.IPRA.Analysis.MetricTactics

/-! ## Section 3: Public User-Facing Tactics -/

open Lean Elab Tactic Meta
open LeanProofs.IPRA.Analysis.MetricTactics

/-- `ipra_metric_pos (with [h₁, …])? (using [d₁, …])?`:
prove `Γ ⊢[PRAAx] le one t` over products, sums, powers, `unit`, `rawDen`,
`denominatorOf`, `remainingDen`, `num k`, `succ`, `Prod` projections, and context hypotheses. -/
syntax "ipra_metric_pos" (" with " "[" term,* "]")? (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

/-- `ipra_qcongr (with [e₁, …])? (using [d₁, …])?`:
structural congruence over `qadd`, `qmul`, `qsub`, `qnegative`, `qnormSq`, `power`,
`RationalArithmetic.*`, and `PTm` constructors, leaving unmatched leaf equations as subgoals. -/
syntax "ipra_qcongr" (" with " "[" term,* "]")? (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

/-- `ipra_metric_congr term (with [e₁, …])? (using [d₁, …])?`:
transport a `distanceBounded` or `bounded` derivation along endpoint and radius equalities
(with auto-symmetry for `distanceBounded`). -/
syntax "ipra_metric_congr " term (" with " "[" term,* "]")? (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
syntax "ipra_dist_congr " term (" with " "[" term,* "]")? (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
syntax "ipra_bound_congr " term (" with " "[" term,* "]")? (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

/-- `ipra_radius_mono term (with [p₁, …])? (using [d₁, …])?`:
relax the radius (or toggle symmetry / `qzero` distance) of a `distanceBounded` or `bounded` derivation. -/
syntax "ipra_radius_mono " term (" with " "[" term,* "]")? (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

/-- `ipra_metric_chain [h₁, …, hₖ] (with [p₁, …])? (using [d₁, …])?`:
chain `distanceBounded`, `bounded`, and `≐` links into a target `distanceBounded` or `bounded` goal,
closing the resulting radius comparison via `ipra_radius_mono`. -/
syntax "ipra_metric_chain " "[" term,* "]" (" with " "[" term,* "]")? (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

/-- `ipra_bound_arith (with [b₁, …])? (using [d₁, …])?`:
synthesize a composite `bounded` estimate over `qmul`, `qadd`, `qsub`, `qnegative`, `power`,
`reciprocal`, `qone`, and `qzero`, then relax its radius to the goal. -/
syntax "ipra_bound_arith" (" with " "[" term,* "]")? (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

elab_rules : tactic
  | `(tactic| ipra_metric_pos $[with [$hs,*]]? $[using [$ls,*]]?) => do
    let w := hs.map (·.getElems)
    let simpLs := match ls with | some ls => ls.getElems | none => #[]
    let userSet ← userLsToSet simpLs
    let goal :: rest ← getGoals | throwNoGoalsToBeSolved
    let (n, Γ, _) ← parsePrfGoal goal
    let (allHints, _, extras) ← collectHints n Γ w
    let posHints ← goal.withContext (buildPosHints allHints)
    let ok ← proveMetricPosWithFallback goal posHints extras simpLs userSet
    unless ok do
      goal.withContext do
        throwError "ipra_metric_pos: could not prove `le one _` for `{← goal.getType}`"
    setGoals rest

  | `(tactic| ipra_qcongr $[with [$hs,*]]? $[using [$ls,*]]?) => do
    let w := hs.map (·.getElems)
    let simpLs := match ls with | some ls => ls.getElems | none => #[]
    let goal :: rest ← getGoals | throwNoGoalsToBeSolved
    let (n, Γ, _) ← parsePrfGoal goal
    let (allHints, _, extras) ← collectHints n Γ w
    let eqHints ← goal.withContext (extractEqHints allHints)
    let rem ← runCongrGoal goal eqHints extras simpLs true
    setGoals (rem.toList ++ rest)

  | `(tactic| ipra_metric_congr $src $[with [$hs,*]]? $[using [$ls,*]]?) => do
    let simpLs := match ls with | some ls => ls.getElems | none => #[]
    let goal :: rest ← getGoals | throwNoGoalsToBeSolved
    let (n, Γ, goalφ) ← parsePrfGoal goal
    let ctx ← mkMetricCtx goal n Γ (hs.map (·.getElems)) simpLs
    let (srcPf, srcTy) ← goal.withContext (elabPrfTerm m!"source `{src}`" src n Γ)
    coerceMetricToGoal ctx goal goalφ srcPf srcTy false
    setGoals ((← ctx.subgoals.get).toList ++ rest)

  | `(tactic| ipra_dist_congr $src $[with [$hs,*]]? $[using [$ls,*]]?) => do
    evalTactic (← `(tactic| ipra_metric_congr $src $[with [$hs,*]]? $[using [$ls,*]]?))

  | `(tactic| ipra_bound_congr $src $[with [$hs,*]]? $[using [$ls,*]]?) => do
    evalTactic (← `(tactic| ipra_metric_congr $src $[with [$hs,*]]? $[using [$ls,*]]?))

  | `(tactic| ipra_radius_mono $src $[with [$hs,*]]? $[using [$ls,*]]?) => do
    let simpLs := match ls with | some ls => ls.getElems | none => #[]
    let goal :: rest ← getGoals | throwNoGoalsToBeSolved
    let (n, Γ, goalφ) ← parsePrfGoal goal
    let ctx ← mkMetricCtx goal n Γ (hs.map (·.getElems)) simpLs
    let (srcPf, srcTy) ← goal.withContext (elabPrfTerm m!"source `{src}`" src n Γ)
    coerceMetricToGoal ctx goal goalφ srcPf srcTy true
    setGoals ((← ctx.subgoals.get).toList ++ rest)

  | `(tactic| ipra_metric_chain [$links,*] $[with [$hs,*]]? $[using [$ls,*]]?) => do
    let w := hs.map (·.getElems)
    let simpLs := match ls with | some ls => ls.getElems | none => #[]
    let goal :: rest ← getGoals | throwNoGoalsToBeSolved
    let rem ← runMetricChain goal links.getElems w simpLs
    setGoals (rem.toList ++ rest)

  | `(tactic| ipra_bound_arith $[with [$hs,*]]? $[using [$ls,*]]?) => do
    let simpLs := match ls with | some ls => ls.getElems | none => #[]
    let goal :: rest ← getGoals | throwNoGoalsToBeSolved
    let (n, Γ, goalφ) ← parsePrfGoal goal
    let ctx ← mkMetricCtx goal n Γ (hs.map (·.getElems)) simpLs
    goal.withContext do
      let some gForm ← asMetricForm? goalφ ctx.userSet
        | throwError "ipra_bound_arith: expected `bounded` or `distanceBounded` goal, got `{goalφ}`"
      let (targetE, gC, gD) := match gForm with
        | .bound e C D => (e, C, D)
        | .dist z w C D => (mkAppN (mkConst ``LeanProofs.IPRA.Analysis.GaussianRationalMetric.qsub) #[n, z, w], C, D)
      let some synth ← synthesizeBound? ctx targetE
        | throwError "ipra_bound_arith: could not synthesize a bound for `{targetE}`"
      let resPf ← coerceFinish ctx (.bound targetE gC gD) true synth.pf (.bound targetE synth.A synth.B) 4
      goal.assign resPf
    setGoals ((← ctx.subgoals.get).toList ++ rest)

/-! ## Section 4: Self-Tests -/

namespace LeanProofs.IPRA.Analysis.MetricTactics.SelfTests

open_ipra
open LeanProofs.IPRA.Analysis.GaussianRationalMetric (bounded distanceBounded qnegative qsub)
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qzero qadd qmul)
open LeanProofs.IPRA.Analysis.GaussianRationalL1 (rawDen raw_den_positive)
open LeanProofs.IPRA.Analysis.GaussianRationalReciprocal (qone reciprocal power normLower)
open LeanProofs.IPRA.Analysis.GaussianCoefficientNameBounds (unit three)
open LeanProofs.IPRA.Analysis.RationalSupMetric (denominatorOf)
open LeanProofs.IPRA.Analysis.RationalArithmetic (add multiply)

private def testPair {n : ℕ} (k q : PTm n) : PTm n × PTm n :=
  (q, num 64 * (unit (succ k) * (rawDen q * denominatorOf q)))

private def testSlack {n : ℕ} (z A B C m : PTm n) : Fm PTm n :=
  bounded z (A * pw two m + C * B) (B * pw two m)

namespace LocalUnit
private def unit {n : ℕ} (s : PTm n) : PTm n := pw two s
end LocalUnit

private theorem test_pos {n : ℕ} {Γ : List (Fm PTm n)} (k v a b₁ b₂ q : PTm n)
    (hk : Γ ⊢[PRAAx] le one k) (ha : Γ ⊢[PRAAx] le two a)
    (hlt : Γ ⊢[PRAAx] lt zero b₁) (hs : Γ ⊢[PRAAx] b₂ ≐ succ v) :
    Γ ⊢[PRAAx] le one ((k * (a * (unit v * three))) * ((num 64 * (succ q + k)) * (pw k v * (b₁ * (b₂ * (testPair k q).2))))) := by
  let x := b₁
  have _hx : Γ ⊢[PRAAx] le one x := by ipra_metric_pos
  have _hraw : Γ ⊢[PRAAx] le one (rawDen q) := by ipra_metric_pos with [raw_den_positive q]
  have _hlocUnit : Γ ⊢[PRAAx] le one (LocalUnit.unit v) := by ipra_metric_pos
  ipra_metric_pos using [testPair]

private theorem test_pack_unpack {n : ℕ} {Γ : List (Fm PTm n)} (z w B V C : PTm n)
    (hpack : Γ ⊢[PRAAx] le one B ⋏ (le V B ⋏ distanceBounded w z (V * C) B)) :
    Γ ⊢[PRAAx] le one B ⋏ distanceBounded z w (B * C) B := by
  refine .andI ?_ ?_
  · ipra_metric_pos
  · ipra_radius_mono hpack.andE₂.andE₂

private theorem test_qcongr {n : ℕ} {Γ : List (Fm PTm n)} (a a' b b' c c' : PTm n)
    (ha : Γ ⊢[PRAAx] a ≐ a') (hb : Γ ⊢[PRAAx] b' ≐ b) (hc : Γ ⊢[PRAAx] c ≐ c') :
    Γ ⊢[PRAAx] qadd (qmul a (qnegative b)) (qsub (power c two) (multiply c (add a b))) ≐
      qadd (qmul a' (qnegative b')) (qsub (power c' two) (multiply c' (add a' b'))) := by
  ipra_qcongr

private theorem test_metric_congr {n : ℕ} {Γ : List (Fm PTm n)} (z z' w w' A A' B B' : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hz : Γ ⊢[PRAAx] z' ≐ z) (hw : Γ ⊢[PRAAx] w ≐ w')
    (hA : Γ ⊢[PRAAx] A ≐ A') (hBe : Γ ⊢[PRAAx] B ≐ B')
    (hd : Γ ⊢[PRAAx] distanceBounded w z A B) (hb : Γ ⊢[PRAAx] bounded z A B) :
    Γ ⊢[PRAAx] distanceBounded z' w' A' B' ⋏ bounded z' A' B' := by
  refine .andI ?_ ?_
  · ipra_dist_congr hd
  · ipra_bound_congr hb with [hz.eqSymm]

private theorem test_radius_mono {n : ℕ} {Γ : List (Fm PTm n)} (z w A B V C D s : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hD : Γ ⊢[PRAAx] le one D) (hV : Γ ⊢[PRAAx] le V B)
    (hd : Γ ⊢[PRAAx] distanceBounded w z (V * C) B)
    (h0 : Γ ⊢[PRAAx] distanceBounded qzero z A B)
    (hsl : Γ ⊢[PRAAx] bounded z (A * unit s + C * D) (D * unit s)) :
    Γ ⊢[PRAAx] distanceBounded z w (B * C) B ⋏ (bounded z A B ⋏ testSlack z A D C s) := by
  let C' := C
  have _hle : Γ ⊢[PRAAx] distanceBounded z w (B * C') B := by ipra_radius_mono hd
  refine .andI ?_ (.andI ?_ ?_)
  · ipra_radius_mono hd
  · ipra_radius_mono h0
  · ipra_radius_mono hsl using [testSlack]

private theorem test_metric_chain {n : ℕ} {Γ : List (Fm PTm n)} (x x' y z r : PTm n)
    (A B C D E F P U : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] le one F)
    (hU : Γ ⊢[PRAAx] le one U)
    (hxx : Γ ⊢[PRAAx] x ≐ x')
    (h1 : Γ ⊢[PRAAx] distanceBounded y x' A B)
    (h2 : Γ ⊢[PRAAx] distanceBounded y z C D)
    (h3 : Γ ⊢[PRAAx] distanceBounded z (qnegative r) E F)
    (hr : Γ ⊢[PRAAx] bounded r P U) :
    Γ ⊢[PRAAx] distanceBounded x x E B ⋏
      (distanceBounded x z (A * D + C * B) (B * D) ⋏
        bounded x (((A * D + C * B) * F + E * (B * D)) * U + P * ((B * D) * F)) (((B * D) * F) * U)) := by
  refine .andI ?_ (.andI ?_ ?_)
  · ipra_metric_chain []
  · ipra_metric_chain [hxx, h1, h2]
  · ipra_metric_chain [hxx, h1, h2, h3, hr]

private theorem test_chain_v12 {n : ℕ} {Γ : List (Fm PTm n)} (x y z w : PTm n)
    (A B C D S m : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hD : Γ ⊢[PRAAx] le one D) (hS : Γ ⊢[PRAAx] le one S)
    (hs1 : Γ ⊢[PRAAx] distanceBounded x y A (B * S))
    (hs2 : Γ ⊢[PRAAx] distanceBounded y z C (D * S))
    (hsc1 : Γ ⊢[PRAAx] distanceBounded x y A B)
    (hsc2 : Γ ⊢[PRAAx] distanceBounded y w C (D * B))
    (hsll : Γ ⊢[PRAAx] distanceBounded y z C (B * pw two m)) :
    Γ ⊢[PRAAx] distanceBounded x z (A * D + C * B) ((B * D) * S) ⋏
      (distanceBounded x w (A * D + C) (D * B) ⋏
        testSlack (qsub x z) A B C m) := by
  have _hxw : Γ ⊢[PRAAx] distanceBounded x w (A * D + C) (D * B) := by
    ipra_metric_chain [hsc1, hsc2]
  refine .andI ?_ (.andI ?_ ?_)
  · ipra_metric_chain [hs1, hs2]
  · exact _hxw
  · ipra_metric_chain [hsc1, hsll] using [testSlack]

private theorem test_bound_arith {n : ℕ} {Γ : List (Fm PTm n)} (s t u v R A B C D : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] le one R)
    (hs : Γ ⊢[PRAAx] bounded s A B) (ht : Γ ⊢[PRAAx] bounded t C D)
    (hu : Γ ⊢[PRAAx] bounded u A B) (hv : Γ ⊢[PRAAx] normLower v R) :
    Γ ⊢[PRAAx] bounded
      (qmul (qadd (qadd s u) qzero) (qsub (qnegative t) (qmul (reciprocal v) (power qone two))))
      ((A + A) * (C * R + D)) ((B * D) * R) ⋏
    bounded
      (qmul (qadd (qadd s u) qzero) (qsub (qnegative t) (qmul (reciprocal v) (power qone two))))
      ((A + A) * (C * R + D) + B) ((B * D) * R) := by
  have _hd : Γ ⊢[PRAAx] distanceBounded s t (A * D + C * B) (B * D) := by ipra_bound_arith
  refine .andI ?_ ?_
  · ipra_bound_arith
  · ipra_bound_arith

private theorem test_bound_arith_v12 {n : ℕ} {Γ : List (Fm PTm n)} (s t₁ u v A B C D k : PTm n)
    (hD : Γ ⊢[PRAAx] le one D)
    (hs : Γ ⊢[PRAAx] bounded s A B)
    (h0s : Γ ⊢[PRAAx] distanceBounded qzero v C D)
    (hOne : Γ ⊢[PRAAx] bounded t₁ C one)
    (heq : Γ ⊢[PRAAx] qsub (qmul s s) (qmul u u) ≐ s) :
    Γ ⊢[PRAAx] bounded (qsub (qmul s s) (qmul u u)) A B ⋏
      bounded (qadd v (power t₁ k)) (C + pw C k * D) D := by
  refine .andI ?_ ?_
  · ipra_bound_arith with [heq]
  · ipra_bound_arith

private theorem test_v121 {n : ℕ} {Γ : List (Fm PTm n)} (x z z' V C A B : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hV : Γ ⊢[PRAAx] le V B)
    (hz : Γ ⊢[PRAAx] z ≐ z')
    (hcomm : Γ ⊢[PRAAx] distanceBounded x z (B + A) (B * A))
    (hd : Γ ⊢[PRAAx] distanceBounded z x (V * C) B) :
    Γ ⊢[PRAAx] distanceBounded x z (A + B) (A * B) ⋏ distanceBounded z' x (B * C) B := by
  let x' := x
  have _hx' : Γ ⊢[PRAAx] distanceBounded z' x' (B * C) B := by ipra_radius_mono hd with [hz]
  refine .andI ?_ ?_
  · ipra_dist_congr hcomm
  · exact _hx'

end LeanProofs.IPRA.Analysis.MetricTactics.SelfTests
