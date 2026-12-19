import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Core.Parity
import IPRADerivations.Core.MultiSums

/-!
# Regression suite for `Core/RewriteTactics`

Standalone positive and negative regression checks covering:
* `ipra_transport`: arities 0, 1, 2, 5, 10; automatic `.eqSymm` orientation;
  algebraic gap closure via `ipra_lc` (with and without `using [...]`);
  mixed `with [...]` and `ipra_lc`; non-`@[simp]` `subst_*` lemmas;
  unsolved slot subgoal emission; `ZT.eq` (both concrete constructors and
  opaque `ZT` variables); `PTm.app F ![a, b]` and nullary `PTm.app F0 ![]`
  (`subst_vecCons` / `subst_vecEmpty`); nested `⋏`, `⟶`, and preserved `.all`;
  slot deduplication; and structure-parameter predicates (`BallCodes`);
* `ipra_rw` / `ipra_rw!` / `ipra_rw*` / `ipra_rw!*`: single forward/backward (`←`
  and `<-`) rewrites, fixpoint multi-rule rewriting and cycle/step-limit checks,
  quantified rules without placeholders (`fst_pair`, `snd_pair`, `mul_zero`),
  auto-reflexive close, multi-step chains, `_` pattern matching, rewriting at
  local hypotheses (`at h`), `ipra_rw!` / `ipra_rw!*` closing by `ipra_lc`, and
  rewriting inside `PTm.app F ![...]` and `ZT.eq`;
* `ipra_congr!`: with explicit equations (including quantified rules), with
  auto-`ipra_lc`, emitting differing children as subgoals, on `PTm.app F ![...]`,
  on identical terms, and on wrapped definitions with `using [...]`;
* Negative checks (`fail_if_success`): non-`Prf` goal, wrong context, wrong
  theory, non-`Prf` derivations, non-equality `with`/rewrite rules,
  incompatible formula heads, missing/unconstrained patterns and explicit
  `Prf`/`Prop` binders in `ipra_rw`/`ipra_rw*`, cycle and step-limit detection
  in `ipra_rw*`, and non-equality / mismatched-head goals in `ipra_congr!`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs true
set_option linter.unusedVariables true

namespace LeanProofs.IPRA.Checks.RewriteTacticsTests

open_ipra

section Helpers

private def opaqueF {n : ℕ} (x : PTm n) : PTm n := x + x

@[simp] private theorem subst_opaqueF {n m : ℕ} (σ : Fin n → PTm m) (x : PTm n) :
    Syn.subst σ (opaqueF x) = opaqueF (Syn.subst σ x) := by
  simp [opaqueF]

private def wrappedAdd {n : ℕ} (x y : PTm n) : PTm n := x + y

private def manualF {n : ℕ} (x y : PTm n) : PTm n := x * x + y

private theorem subst_manualF {n m : ℕ} (σ : Fin n → PTm m) (x y : PTm n) :
    Syn.subst σ (manualF x y) = manualF (Syn.subst σ x) (Syn.subst σ y) := by
  simp [manualF]

private def pred2 {n : ℕ} (x y : PTm n) : Fm PTm n := le x y ⋏ (x ≐ y)

@[simp] private theorem subst_pred2 {n m : ℕ} (σ : Fin n → PTm m) (x y : PTm n) :
    (pred2 x y).subst σ = pred2 (Syn.subst σ x) (Syn.subst σ y) := by
  simp [pred2]

private def pred5 {n : ℕ} (a b c d e : PTm n) : Fm PTm n :=
  le (a + b) (c + d + e)

@[simp] private theorem subst_pred5 {n m : ℕ} (σ : Fin n → PTm m) (a b c d e : PTm n) :
    (pred5 a b c d e).subst σ =
      pred5 (Syn.subst σ a) (Syn.subst σ b) (Syn.subst σ c) (Syn.subst σ d) (Syn.subst σ e) := by
  simp [pred5]

private def pred10 {n : ℕ} (d A B x q r p t C D : PTm n) : Fm PTm n :=
  (d + A + B + x) ≐ (q + r + p + t + C + D)

private theorem subst_pred10 {n m : ℕ} (σ : Fin n → PTm m) (d A B x q r p t C D : PTm n) :
    (pred10 d A B x q r p t C D).subst σ =
      pred10 (Syn.subst σ d) (Syn.subst σ A) (Syn.subst σ B) (Syn.subst σ x)
        (Syn.subst σ q) (Syn.subst σ r) (Syn.subst σ p) (Syn.subst σ t)
        (Syn.subst σ C) (Syn.subst σ D) := by
  simp [pred10]

private structure BallCodes where
  center : PR 2
  distNum : PR 3
  radDen : PR 2

private def ball {n : ℕ} (B : BallCodes) (k z x : PTm n) : Fm PTm n :=
  lt zero (ap3 B.distNum z (ap2 B.center k x) x) ⋏
    le (ap2 B.radDen k x) (ap3 B.distNum z (ap2 B.center k x) x)

@[simp] private theorem subst_ball {n m : ℕ} (σ : Fin n → PTm m) (B : BallCodes) (k z x : PTm n) :
    (ball B k z x).subst σ = ball B (Syn.subst σ k) (Syn.subst σ z) (Syn.subst σ x) := by
  simp [ball]

private def emptyPr : PR 0 := .comp .zero Fin.elim0

private def binPr : PR 2 := Sym.add

private def altPr : PR 2 := .comp binPr ![.proj 0, .proj 1]

private def errorAlias {n : ℕ} (x y : PTm n) : PTm n := two * x + y

@[simp] private theorem subst_errorAlias {n m : ℕ} (σ : Fin n → PTm m) (x y : PTm n) :
    Syn.subst σ (errorAlias x y) = errorAlias (Syn.subst σ x) (Syn.subst σ y) := by
  simp [errorAlias]

end Helpers

/-! ## `ipra_transport`: positive tests -/

theorem transport_arity0 {n : ℕ} {Γ : List (Fm PTm n)}
    (raw : Γ ⊢[PRAAx] (zero : PTm n) ≐ zero) :
    Γ ⊢[PRAAx] (zero : PTm n) ≐ zero := by
  ipra_transport raw

theorem transport_arity1_symm {n : ℕ} {Γ : List (Fm PTm n)} (a b c : PTm n)
    (h : Γ ⊢[PRAAx] b ≐ a) (raw : Γ ⊢[PRAAx] le a (two * c)) :
    Γ ⊢[PRAAx] le b (two * c) := by
  ipra_transport raw with [h]

theorem transport_arity2_pair {n : ℕ} {Γ : List (Fm PTm n)} (a b c : PTm n)
    (raw : Γ ⊢[PRAAx] fstT (pairT a b) ≐ c) :
    Γ ⊢[PRAAx] a ≐ c := by
  ipra_transport raw with [fst_pair _ _]

theorem transport_arity5_dedup {n : ℕ} {Γ : List (Fm PTm n)} (a a' c : PTm n)
    (h : Γ ⊢[PRAAx] a ≐ a') (raw : Γ ⊢[PRAAx] pred5 a c c a c) :
    Γ ⊢[PRAAx] pred5 a' c c a' c := by
  ipra_transport raw with [h]

theorem transport_arity10_manual_subst {n : ℕ} {Γ : List (Fm PTm n)}
    (d A B x q r p t C D q0 r0 p0 t0 C0 D0 : PTm n)
    (hq : Γ ⊢[PRAAx] q0 ≐ q) (hr : Γ ⊢[PRAAx] r0 ≐ r) (hp : Γ ⊢[PRAAx] p0 ≐ p)
    (ht : Γ ⊢[PRAAx] t0 ≐ t) (hC : Γ ⊢[PRAAx] C0 ≐ C) (hD : Γ ⊢[PRAAx] D0 ≐ D)
    (raw : Γ ⊢[PRAAx] pred10 d A B x q0 r0 p0 t0 C0 D0) :
    Γ ⊢[PRAAx] pred10 d A B x q r p t C D := by
  ipra_transport raw with [hq, hr, hp, ht, hC, hD] using [subst_pred10]

theorem transport_ring_and_def {n : ℕ} {Γ : List (Fm PTm n)} (a b c d : PTm n)
    (h : Γ ⊢[PRAAx] a ≐ b)
    (raw : Γ ⊢[PRAAx] le (opaqueF a) (two * c + d + PTm.num 3)) :
    Γ ⊢[PRAAx] le (opaqueF b) (errorAlias c d + PTm.num 3) := by
  ipra_transport raw with [h] using [errorAlias]

theorem transport_combined_subst_and_ring {n : ℕ} {Γ : List (Fm PTm n)} (a b c d : PTm n)
    (h : Γ ⊢[PRAAx] a ≐ b)
    (raw : Γ ⊢[PRAAx] le (manualF a (two * c + d)) one) :
    Γ ⊢[PRAAx] le (manualF b (errorAlias c d)) one := by
  ipra_transport raw with [h] using [subst_manualF, errorAlias]

theorem transport_subgoals {n : ℕ} {Γ : List (Fm PTm n)} (a b c d : PTm n)
    (h1 : Γ ⊢[PRAAx] a ≐ b) (h2 : Γ ⊢[PRAAx] c ≐ d)
    (raw : Γ ⊢[PRAAx] pred2 (opaqueF a) c) :
    Γ ⊢[PRAAx] pred2 (opaqueF b) d := by
  ipra_transport raw
  · exact h1
  · exact h2

theorem transport_zt_concrete_and_opaque {n : ℕ} {Γ : List (Fm PTm n)}
    (a b : PTm n) (z : ZT n) (h : Γ ⊢[PRAAx] a ≐ b)
    (raw : Γ ⊢[PRAAx] ZT.eq (z + ZT.ofNat (opaqueF a) - ZT.natLit 2) z) :
    Γ ⊢[PRAAx] ZT.eq (z + ZT.ofNat (opaqueF b) - ZT.natLit 2) z := by
  ipra_transport raw with [h]

theorem transport_zt_two_opaque {n : ℕ} {Γ : List (Fm PTm n)}
    (z1 z2 : ZT n) (hpos : Γ ⊢[PRAAx] z1.pos ≐ z2.pos) (hneg : Γ ⊢[PRAAx] z1.neg ≐ z2.neg)
    (raw : Γ ⊢[PRAAx] ZT.eq z1 z1) :
    Γ ⊢[PRAAx] ZT.eq z2 z1 := by
  ipra_transport raw with [hpos, hneg]

theorem transport_app_vec {n : ℕ} {Γ : List (Fm PTm n)} (a a' b b' c : PTm n)
    (ha : Γ ⊢[PRAAx] a ≐ a') (hb : Γ ⊢[PRAAx] b ≐ b')
    (raw : Γ ⊢[PRAAx] le (PTm.app binPr ![a, b]) (PTm.app emptyPr ![] + c)) :
    Γ ⊢[PRAAx] le (PTm.app binPr ![a', b']) (PTm.app emptyPr ![] + c) := by
  ipra_transport raw with [ha, hb]

theorem transport_nested_connectives_and_quant {n : ℕ} {Γ : List (Fm PTm n)}
    (a b c : PTm n) (h : Γ ⊢[PRAAx] a ≐ b)
    (raw : Γ ⊢[PRAAx] (le a c ⟶ (c ≐ opaqueF a)) ⋏ Fm.all (le (var 0) (var 0))) :
    Γ ⊢[PRAAx] (le b c ⟶ (c ≐ opaqueF b)) ⋏ Fm.all (le (var 0) (var 0)) := by
  ipra_transport raw with [h]

theorem transport_ball_struct_param {n : ℕ} {Γ : List (Fm PTm n)}
    (B : BallCodes) (k l z x : PTm n) (eq : Γ ⊢[PRAAx] k ≐ l)
    (member : Γ ⊢[PRAAx] ball B k z x) :
    Γ ⊢[PRAAx] ball B l z x := by
  ipra_transport member with [eq]

theorem transport_local_let_alias {n : ℕ} {Γ : List (Fm PTm n)} (a b c : PTm n)
    (h : Γ ⊢[PRAAx] a ≐ b) (raw : Γ ⊢[PRAAx] pred2 a c) :
    Γ ⊢[PRAAx] pred2 b c := by
  let φm : Fm PTm n := pred2 a c
  have raw' : Γ ⊢[PRAAx] φm := raw
  ipra_transport raw' with [h] using [φm]

/-! ## `ipra_rw` and `ipra_rw!`: positive tests -/

theorem rw_single_fwd_and_refl {n : ℕ} {Γ : List (Fm PTm n)} (a b c : PTm n)
    (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] (a + c) ≐ (b + c) := by
  ipra_rw [h]

theorem rw_backward_arrows {n : ℕ} {Γ : List (Fm PTm n)} (a b c : PTm n)
    (h : Γ ⊢[PRAAx] a ≐ b) (raw : Γ ⊢[PRAAx] le a c) :
    Γ ⊢[PRAAx] le b c := by
  ipra_rw [← h]
  exact raw

theorem rw_ascii_arrow_and_chain {n : ℕ} {Γ : List (Fm PTm n)} (a b c d e : PTm n)
    (h1 : Γ ⊢[PRAAx] a ≐ b) (h2 : Γ ⊢[PRAAx] b ≐ c) (h3 : Γ ⊢[PRAAx] d ≐ c) :
    Γ ⊢[PRAAx] (a + e) ≐ (d + e) := by
  ipra_rw [h1, h2, <- h3]

theorem rw_underscore_pattern {n : ℕ} {Γ : List (Fm PTm n)} (a b x : PTm n) :
    Γ ⊢[PRAAx] (fstT (pairT a b) + x + fstT (pairT a b)) ≐ (a + x + a) := by
  ipra_rw [fst_pair _ _]

theorem rw_at_hypothesis {n : ℕ} {Γ : List (Fm PTm n)} (a b c d : PTm n)
    (h1 : Γ ⊢[PRAAx] a ≐ b) (h2 : Γ ⊢[PRAAx] d ≐ c) (hr : Γ ⊢[PRAAx] le (a + c) d) :
    Γ ⊢[PRAAx] le (b + d) d := by
  ipra_rw [h1, ← h2] at hr
  exact hr

theorem rw_bang_ring_close {n : ℕ} {Γ : List (Fm PTm n)} (a b c : PTm n)
    (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] (two * a + c) ≐ errorAlias b c := by
  ipra_rw! [h] using [errorAlias]

theorem rw_app_vec_and_zt {n : ℕ} {Γ : List (Fm PTm n)} (a b c : PTm n) (z : ZT n)
    (h : Γ ⊢[PRAAx] a ≐ b)
    (raw : Γ ⊢[PRAAx] ZT.eq (z + ZT.ofNat (PTm.app binPr ![a, c])) (z + ZT.ofNat (PTm.app binPr ![b, c]))) :
    Γ ⊢[PRAAx] ZT.eq (z + ZT.ofNat (PTm.app binPr ![b, c])) (z + ZT.ofNat (PTm.app binPr ![b, c])) := by
  ipra_rw [h] at raw
  exact raw

/-- Replacing slot zero leaves both bound variables of the other conjunct alone. -/
theorem rw_beside_closed_quantifiers {n : ℕ} {Γ : List (Fm PTm n)} (a b c : PTm n)
    (h : Γ ⊢[PRAAx] a ≐ b)
    (p : Γ ⊢[PRAAx] le a c ⋏ Fm.all (Fm.ex (var 1 ≐ var 0))) :
    Γ ⊢[PRAAx] le b c ⋏ Fm.all (Fm.ex (var 1 ≐ var 0)) := by
  ipra_rw [h] at p
  exact p

theorem rw_five_slots {n : ℕ} {Γ : List (Fm PTm n)} (a b c d e : PTm n)
    (h : Γ ⊢[PRAAx] a ≐ e) :
    Γ ⊢[PRAAx] (a + b + c + d) ≐ (e + b + c + d) := by
  ipra_rw [h]

/-! ## `ipra_congr!`: positive tests -/

theorem congr_bang_with_eqs {n : ℕ} {Γ : List (Fm PTm n)} (a a' b b' c : PTm n)
    (ha : Γ ⊢[PRAAx] a ≐ a') (hb : Γ ⊢[PRAAx] b ≐ b') :
    Γ ⊢[PRAAx] ((a + c) * b) ≐ ((a' + c) * b') := by
  ipra_congr! with [ha, hb]

theorem congr_bang_auto_ring {n : ℕ} {Γ : List (Fm PTm n)} (a b : PTm n) :
    Γ ⊢[PRAAx] ((a + zero) * b) ≐ (a * b) := by
  ipra_congr!

theorem congr_bang_subgoals {n : ℕ} {Γ : List (Fm PTm n)} (a a' b c c' : PTm n)
    (ha : Γ ⊢[PRAAx] a ≐ a') (hc : Γ ⊢[PRAAx] c ≐ c') :
    Γ ⊢[PRAAx] ((a + b) * c) ≐ ((a' + b) * c') := by
  ipra_congr!
  · exact ha
  · exact hc

theorem congr_bang_app_vec {n : ℕ} {Γ : List (Fm PTm n)} (a a' b : PTm n)
    (ha : Γ ⊢[PRAAx] a ≐ a') :
    Γ ⊢[PRAAx] PTm.app binPr ![a, b] ≐ PTm.app binPr ![a', b] := by
  ipra_congr! with [ha]

theorem congr_bang_identical {n : ℕ} {Γ : List (Fm PTm n)} (a b : PTm n) :
    Γ ⊢[PRAAx] (a + b) ≐ (a + b) := by
  ipra_congr!

theorem congr_bang_wrapped {n : ℕ} {Γ : List (Fm PTm n)} (a b c : PTm n)
    (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] wrappedAdd a c ≐ wrappedAdd b c := by
  ipra_congr! with [h] using [wrappedAdd]

theorem rw_large_num {n : ℕ} {Γ : List (Fm PTm n)} (a b : PTm n)
    (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] (PTm.num 16383 + PTm.succ (PTm.num 16383) + a) ≐
      (PTm.num 16383 + PTm.succ (PTm.num 16383) + b) := by
  ipra_rw! [h]

theorem rw_large_num_match {n : ℕ} {Γ : List (Fm PTm n)} (j : PTm n)
    (h : Γ ⊢[PRAAx] PTm.succ (PTm.num 16383) ≐ j) :
    Γ ⊢[PRAAx] (PTm.num 16383 + PTm.succ (PTm.num 16383)) ≐ (PTm.num 16383 + j) := by
  ipra_rw [h]

theorem rw_local_def_folded {n : ℕ} {Γ : List (Fm PTm n)} (a b y z : PTm n)
    (h : Γ ⊢[PRAAx] a ≐ b)
    (goalHyp : Γ ⊢[PRAAx] (wrappedAdd b y + wrappedAdd y z) ≐ (wrappedAdd y z + wrappedAdd b y)) :
    Γ ⊢[PRAAx] (wrappedAdd a y + wrappedAdd y z) ≐ (wrappedAdd y z + wrappedAdd b y) := by
  ipra_rw [h]
  exact goalHyp

private def wrappedAdd2 {n : ℕ} (x y : PTm n) : PTm n := wrappedAdd x y + y

theorem rw_nested_local_def_folded {n : ℕ} {Γ : List (Fm PTm n)} (a b y : PTm n)
    (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] wrappedAdd2 a y ≐ wrappedAdd2 b y := by
  ipra_rw [h]

private abbrev A2 : PTm 2 := Syn.var 0
private abbrev B2 : PTm 2 := Syn.var 1

theorem rw_fixed_arity_consts {Γ : List (Fm PTm 2)} (H G : PTm 2)
    (hA : Γ ⊢[PRAAx] A2 ≐ H)
    (e : Γ ⊢[PRAAx] (A2 * A2 + B2 * B2) ≐ G) :
    Γ ⊢[PRAAx] (H * H + B2 * B2) ≐ G := by
  ipra_rw [hA] at e
  exact e

theorem transport_shift_vs_subst_with_large_num {n : ℕ} {Γ : List (Fm PTm n)}
    (x x' : PTm n)
    (e : List.map Fm.shift Γ ⊢[PRAAx] Syn.subst (fun i => Syn.var i.succ) x ≐ Syn.subst (fun i => Syn.var i.succ) x')
    (raw : List.map Fm.shift Γ ⊢[PRAAx] le (PTm.num 16383 + Syn.shift x) (PTm.num 16383 + Syn.var 0)) :
    List.map Fm.shift Γ ⊢[PRAAx] le (PTm.num 16383 + Syn.shift x') (PTm.num 16383 + Syn.var 0) := by
  ipra_transport raw with [e]

/-! ## Negative checks (`fail_if_success`) -/

private example : (1 : ℕ) = 1 := by
  fail_if_success ipra_congr!
  rfl

private example {n : ℕ} {Γ : List (Fm PTm n)} (a b c : PTm n) (bad : Nat)
    (h : Γ ⊢[PRAAx] a ≐ b)
    (hWrongCtx : ((zero : PTm n) ≐ zero) :: Γ ⊢[PRAAx] a ≐ b)
    (hWrongTheory : Γ ⊢[(fun _ _ => False : Theory PTm)] a ≐ b)
    (hNonEq : Γ ⊢[PRAAx] le a b)
    (raw : Γ ⊢[PRAAx] le a c)
    (rawWrongCtx : ((zero : PTm n) ≐ zero) :: Γ ⊢[PRAAx] le a c)
    (rawWrongTheory : Γ ⊢[(fun _ _ => False : Theory PTm)] le a c) :
    Γ ⊢[PRAAx] le b c := by
  let _ := bad
  let _ := hWrongCtx
  let _ := hWrongTheory
  let _ := hNonEq
  let _ := rawWrongCtx
  let _ := rawWrongTheory
  -- `ipra_transport` negative cases
  fail_if_success ipra_transport bad
  fail_if_success ipra_transport rawWrongCtx
  fail_if_success ipra_transport rawWrongTheory
  fail_if_success ipra_transport raw with [bad]
  fail_if_success ipra_transport raw with [hNonEq]
  fail_if_success ipra_transport raw with [hWrongCtx]
  fail_if_success ipra_transport raw with [hWrongTheory]
  fail_if_success ipra_transport h
  -- `ipra_rw` negative cases
  fail_if_success ipra_rw [h] at missingHyp
  fail_if_success ipra_rw [hNonEq]
  fail_if_success ipra_rw [hWrongCtx]
  fail_if_success ipra_rw [hWrongTheory]
  fail_if_success ipra_rw [Prf.eqRefl _]
  fail_if_success ipra_rw [fst_pair _ _]
  fail_if_success ipra_rw [h]
  fail_if_success ipra_rw [← h] at raw
  -- `ipra_congr!` negative cases (not an equality goal)
  fail_if_success ipra_congr!
  ipra_transport raw with [h]

private example {n : ℕ} {Γ : List (Fm PTm n)} (a b c : PTm n)
    (hGoal : Γ ⊢[PRAAx] (a + b) ≐ (a * c)) :
    Γ ⊢[PRAAx] (a + b) ≐ (a * c) := by
  fail_if_success ipra_congr!
  exact hGoal

private example {n : ℕ} {Γ : List (Fm PTm n)} (a b c : PTm n)
    (hAppMismatch : Γ ⊢[PRAAx] PTm.app binPr ![a, b] ≐ PTm.app altPr ![a, c]) :
    Γ ⊢[PRAAx] PTm.app binPr ![a, b] ≐ PTm.app altPr ![a, c] := by
  fail_if_success ipra_congr!
  exact hAppMismatch

/-! ## Regression tests: `ipra_rw` / `ipra_rw!` inside `refine` branches (`instantiateMVars` in `parsePrfGoal`) -/

private example {n : ℕ} {Γ : List (Fm PTm n)} (a b c : PTm n)
    (d : Γ ⊢[PRAAx] (a ≐ b) ⋎ (a ≐ c)) :
    Γ ⊢[PRAAx] (a + a ≐ b + b) ⋎ (a ≐ c) := by
  refine .orE d (.orI₁ ?_) (.orI₂ Prf.hyp0)
  have h : ((a ≐ b) :: Γ) ⊢[PRAAx] a ≐ b := Prf.hyp0
  ipra_rw [h]

private example {n : ℕ} {Γ : List (Fm PTm n)} (a b c : PTm n)
    (h1 : Γ ⊢[PRAAx] a ≐ b) (h2 : Γ ⊢[PRAAx] le b c) :
    Γ ⊢[PRAAx] (a + zero ≐ b) ⋏ le a c := by
  refine .andI ?_ ?_
  · ipra_rw! [h1]
  · ipra_rw [h1]
    exact h2

private example {n : ℕ} {Γ : List (Fm PTm n)} (k : PTm n) :
    Γ ⊢[PRAAx] (k + zero ≐ zero) ⋎ (k + zero ≐ PTm.succ (PTm.pred k)) := by
  refine .orE (zero_or_succ k) (.orI₁ ?_) (.orI₂ ?_)
  · have h0 : ((k ≐ PTm.zero) :: Γ) ⊢[PRAAx] k ≐ PTm.zero := Prf.hyp0
    ipra_rw! [h0]
  · have hs : ((k ≐ PTm.succ (PTm.pred k)) :: Γ) ⊢[PRAAx]
        k ≐ PTm.succ (PTm.pred k) := Prf.hyp0
    ipra_rw! [hs, pred_succ _]

/-! ## v1.2 regression tests: quantified rules, `with [...]`, and `ipra_rw*` / `ipra_rw!*` -/

private theorem ruleWithPrfHyp {n : ℕ} {Γ : List (Fm PTm n)} (a b : PTm n)
    (hp : Γ ⊢[PRAAx] a ≐ b) : Γ ⊢[PRAAx] (a + zero) ≐ (b + zero) :=
  congrAdd hp (.eqRefl _)

private theorem ruleWithPropHyp {n : ℕ} {Γ : List (Fm PTm n)} (a : PTm n) (k : ℕ)
    (_hk : 1 ≤ k) : Γ ⊢[PRAAx] (a + zero) ≐ a :=
  add_zero a

theorem rw_quantified_rules {n : ℕ} {Γ : List (Fm PTm n)} (a b c : PTm n) :
    Γ ⊢[PRAAx] (fstT (pairT a b) + zero * c + sndT (pairT a c)) ≐ (a + zero + c) := by
  ipra_rw [fst_pair, snd_pair, zero_mul]

theorem rw_quantified_mul_zero {n : ℕ} {Γ : List (Fm PTm n)} (a b : PTm n) :
    Γ ⊢[PRAAx] (a + b * zero) ≐ a := by
  ipra_rw! [mul_zero]

theorem congr_bang_quantified_with {n : ℕ} {Γ : List (Fm PTm n)} (a b c d : PTm n) :
    Γ ⊢[PRAAx] (fstT (pairT a b) + sndT (pairT c d)) ≐ (a + d) := by
  ipra_congr! with [fst_pair, snd_pair]

theorem transport_quantified_with {n : ℕ} {Γ : List (Fm PTm n)} (a b c : PTm n)
    (raw : Γ ⊢[PRAAx] le (fstT (pairT a b)) c) :
    Γ ⊢[PRAAx] le a c := by
  ipra_transport raw with [fst_pair]

theorem rw_star_nested_pairs {n : ℕ} {Γ : List (Fm PTm n)} (a b c d : PTm n) :
    Γ ⊢[PRAAx] fstT (pairT (sndT (pairT a (fstT (pairT b c)))) d) ≐ b := by
  ipra_rw* [fst_pair, snd_pair]

theorem rw_star_bang_ring_close {n : ℕ} {Γ : List (Fm PTm n)} (a b c d : PTm n) :
    Γ ⊢[PRAAx] (two * fstT (pairT a b) + sndT (pairT d (c + zero))) ≐ errorAlias a c := by
  ipra_rw!* [fst_pair, snd_pair, add_zero] using [errorAlias]

theorem rw_star_at_hyp_multi {n : ℕ} {Γ : List (Fm PTm n)} (a b c d : PTm n)
    (hr : Γ ⊢[PRAAx] le (fstT (pairT a b) + sndT (pairT c d) + fstT (pairT d a)) (a + d)) :
    Γ ⊢[PRAAx] le (a + d + d) (a + d) := by
  ipra_rw* [fst_pair, snd_pair] at hr
  exact hr

theorem rw_star_backward_chain {n : ℕ} {Γ : List (Fm PTm n)} (a b c : PTm n)
    (h1 : Γ ⊢[PRAAx] a ≐ b) (h2 : Γ ⊢[PRAAx] b ≐ c) :
    Γ ⊢[PRAAx] (c + c) ≐ (a + a) := by
  ipra_rw* [← h2, ← h1]

theorem rw_star_fast_def_mismatch {n : ℕ} {Γ : List (Fm PTm n)} (a b : PTm n)
    (h : Γ ⊢[PRAAx] wrappedAdd2 (PTm.num 16383) a ≐ b) :
    Γ ⊢[PRAAx] (opaqueF (wrappedAdd2 (PTm.num 16383) a) + fstT (pairT a b)) ≐ (opaqueF b + a) := by
  ipra_rw* [fst_pair, h]

private example {n : ℕ} {Γ : List (Fm PTm n)} (a b : PTm n)
    (hExpand : Γ ⊢[PRAAx] a ≐ (a + zero)) :
    Γ ⊢[PRAAx] ((a + b) ≐ (b + a)) ⋏ (a ≐ a) := by
  let _ := hExpand
  refine .andI ?_ ?_
  · fail_if_success ipra_rw [Prf.eqRefl]
    fail_if_success ipra_rw [← mul_zero]
    fail_if_success ipra_rw [ruleWithPrfHyp]
    fail_if_success ipra_rw [ruleWithPropHyp]
    fail_if_success ipra_rw* [add_comm]
    fail_if_success ipra_rw* [fst_pair]
    ipra_rw [add_comm a b]
  · fail_if_success ipra_rw* [hExpand]
    fail_if_success ipra_rw* [← add_zero]
    exact .eqRefl a

end LeanProofs.IPRA.Checks.RewriteTacticsTests
