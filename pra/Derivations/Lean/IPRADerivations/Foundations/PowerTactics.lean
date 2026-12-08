import IPRADerivations.Core.Powers
import IPRADerivations.Core.CommonLemmas
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Core.AlgebraTactics
import IPRADerivations.Core.RewriteTactics

/-!
# Power Algebra and Power Order Automation (`ipra_pow_*`)

Zero-fan-out tactic suite over `Core` providing opaque-safe canonical normalization and
automated derivation of multiplicative-power equalities, inequalities, root/exponent lifting,
and multi-hop exponential chains in `Prf PRAAx`:

* `ipra_pow_eq (with [...])? (using [...])?`: proves `Γ ⊢[PRAAx] s ≐ t` modulo semiring
  associativity/commutativity, `pw_mul_bases`, `pw_pow`, `pw_add`, `pw_one`, `pw_zero`,
  `pw_base_one`, `two = num 2`, prime-factorized numerals `≤ 4096`, lightweight `*.unit`
  unfolding, `ipra_alg` exponent/base equalities, and additive polynomial outer terms.
* `ipra_pow_le (with [...])? (using [...])?`: proves `Γ ⊢[PRAAx] le s t` and `lt s t` via
  closed evaluation (`≤ 10^8`), dual-pass factor alignment (preserving compound bases and
  prime-fused exponent powers), `pw_le_pw`, `pw_le_pw_exp`, `le_base_pw`, exponent-gcd
  regrouping, positive RHS factor absorption, and normalized additive `ipra_le!` fallback.
* `ipra_pow_lift (at d)? (with [...])? (using [...])?`: extracts roots (`pw a d ≤ pw b d → a ≤ b`
  when `1 ≤ d`, `lt (pw a d) (pw b d) → lt a b`) or lifts hypotheses via `pw_le_pw d`, leaving
  only an unclosed scaled goal if an explicit `d` cannot yet be auto-discharged.
* `ipra_pow_chain ([m₁, …])? (with [...])? (using [...])?`: proves explicit intermediate
  pivot chains `[m₁, …]` or automatically searches multi-hop multiplicative-power chains
  (including exponent-lifted rewriting and positive/non-positive intermediate pivot
  elimination without spurious base-positivity obligations).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs true
set_option linter.unusedVariables true

namespace LeanProofs.IPRA.PowerTactics

open LeanProofs.ConciseIPRA LeanProofs.IPRA
open Syn
open scoped Fm
open ConciseIPRA.PTm (zero succ)

section KernelHelpers

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem pt_eq_refl {a : PTm n} : Γ ⊢[PRAAx] a ≐ a := .eqRefl a
theorem pt_eq_symm {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) : Γ ⊢[PRAAx] b ≐ a := h.eqSymm
theorem pt_eq_trans {a b c : PTm n} (h1 : Γ ⊢[PRAAx] a ≐ b) (h2 : Γ ⊢[PRAAx] b ≐ c) :
    Γ ⊢[PRAAx] a ≐ c := h1.eqTrans h2

theorem pt_congr_mul {a a' b b' : PTm n}
    (h1 : Γ ⊢[PRAAx] a ≐ a') (h2 : Γ ⊢[PRAAx] b ≐ b') :
    Γ ⊢[PRAAx] a * b ≐ a' * b' := congrMul h1 h2

theorem pt_congr_add {a a' b b' : PTm n}
    (h1 : Γ ⊢[PRAAx] a ≐ a') (h2 : Γ ⊢[PRAAx] b ≐ b') :
    Γ ⊢[PRAAx] a + b ≐ a' + b' := congrAdd h1 h2

theorem pt_congr_succ {a a' : PTm n} (h : Γ ⊢[PRAAx] a ≐ a') :
    Γ ⊢[PRAAx] succ a ≐ succ a' := congrSucc h

theorem pt_congr_pw {a a' m m' : PTm n}
    (ha : Γ ⊢[PRAAx] a ≐ a') (hm : Γ ⊢[PRAAx] m ≐ m') :
    Γ ⊢[PRAAx] pw a m ≐ pw a' m' := congrAp2 powF hm ha

theorem pt_pw_congr_exp (a : PTm n) {m m' : PTm n} (hm : Γ ⊢[PRAAx] m ≐ m') :
    Γ ⊢[PRAAx] pw a m ≐ pw a m' := congrAp2 powF hm (.eqRefl a)

theorem pt_zero_eq_num0 : Γ ⊢[PRAAx] (zero : PTm n) ≐ PTm.num 0 :=
  Q.exact (by simp only [Q.mk_zero, Q.mk_num, Nat.cast_zero])

theorem pt_one_eq_num1 : Γ ⊢[PRAAx] (one : PTm n) ≐ PTm.num 1 :=
  Q.exact (by simp only [Q.mk_one, Q.mk_num, Nat.cast_one])

theorem pt_two_eq_num2 : Γ ⊢[PRAAx] (two : PTm n) ≐ PTm.num 2 :=
  Q.exact (by simp only [Q.mk_succ, Q.mk_num]; norm_num)

theorem pt_num_zero : Γ ⊢[PRAAx] (PTm.num 0 : PTm n) ≐ zero := pt_zero_eq_num0.eqSymm
theorem pt_num_one : Γ ⊢[PRAAx] (PTm.num 1 : PTm n) ≐ one := pt_one_eq_num1.eqSymm

theorem pt_succ_num (k : ℕ) : Γ ⊢[PRAAx] succ (PTm.num k : PTm n) ≐ PTm.num (k + 1) :=
  Q.exact (by simp only [Q.mk_succ, Q.mk_num, Nat.cast_add, Nat.cast_one])

theorem pt_num_add (a b : ℕ) :
    Γ ⊢[PRAAx] (PTm.num a : PTm n) + (PTm.num b : PTm n) ≐ PTm.num (a + b) :=
  Q.exact (by simp only [Q.mk_add, Q.mk_num, Nat.cast_add])

theorem pt_num_mul (a b : ℕ) :
    Γ ⊢[PRAAx] (PTm.num a : PTm n) * (PTm.num b : PTm n) ≐ PTm.num (a * b) :=
  Q.exact (by simp only [Q.mk_mul, Q.mk_num, Nat.cast_mul])

theorem pt_pw_num (a b : ℕ) :
    Γ ⊢[PRAAx] pw (PTm.num a : PTm n) (PTm.num b) ≐ PTm.num (a ^ b) :=
  pw_numeral a b

theorem pt_num_pow_exact {p e c : ℕ} (hc : c = p ^ e) :
    Γ ⊢[PRAAx] (PTm.num c : PTm n) ≐ pw (PTm.num p) (PTm.num e) :=
  hc ▸ (pw_numeral p e).eqSymm

theorem pt_num_pow_split {p e q c : ℕ} (hc : c = p ^ e * q) :
    Γ ⊢[PRAAx] (PTm.num c : PTm n) ≐ pw (PTm.num p) (PTm.num e) * PTm.num q :=
  (hc ▸ (pt_num_mul (p ^ e) q).eqSymm).eqTrans (congrMul (pw_numeral p e).eqSymm (.eqRefl _))

theorem pt_num_split_p1 {p q c : ℕ} (hc : c = p * q) :
    Γ ⊢[PRAAx] (PTm.num c : PTm n) ≐ (PTm.num p : PTm n) * PTm.num q :=
  hc ▸ (pt_num_mul p q).eqSymm

theorem pt_pw_zero {a : PTm n} : Γ ⊢[PRAAx] pw a zero ≐ one := pw_zero a
theorem pt_pw_zero_of_exp {a e : PTm n} (he : Γ ⊢[PRAAx] e ≐ zero) :
    Γ ⊢[PRAAx] pw a e ≐ one := (pt_pw_congr_exp a he).eqTrans (pw_zero a)

theorem pt_pw_base_one {a e : PTm n} (ha : Γ ⊢[PRAAx] a ≐ one) :
    Γ ⊢[PRAAx] pw a e ≐ one := (pt_congr_pw ha (.eqRefl e)).eqTrans (pw_base_one e)

theorem pt_pw_base_zero {a e : PTm n} (ha : Γ ⊢[PRAAx] a ≐ zero) (he : Γ ⊢[PRAAx] le one e) :
    Γ ⊢[PRAAx] pw a e ≐ zero := by
  have hd := Common.pos_of_one_le he
  exact (pt_congr_pw ha hd).eqTrans ((pw_succ zero (PTm.pred e)).eqTrans (mul_zero _))

theorem pt_pw_one_right (a : PTm n) : Γ ⊢[PRAAx] a ≐ pw a one := (pw_one a).eqSymm
theorem pt_pw_one_left {a : PTm n} : Γ ⊢[PRAAx] pw a one ≐ a := pw_one a
theorem pt_pw_mul_bases {a b m : PTm n} : Γ ⊢[PRAAx] pw (a * b) m ≐ pw a m * pw b m :=
  pw_mul_bases a b m
theorem pt_pw_pow {a e d : PTm n} : Γ ⊢[PRAAx] pw (pw a e) d ≐ pw a (e * d) :=
  pw_pow a e d
theorem pt_pw_pow_one {a d : PTm n} : Γ ⊢[PRAAx] pw (pw a one) d ≐ pw a d :=
  (pw_pow a one d).eqTrans (pt_pw_congr_exp a (one_mul d))
theorem pt_pw_add_merge {a e₁ e₂ : PTm n} :
    Γ ⊢[PRAAx] pw a e₁ * pw a e₂ ≐ pw a (e₁ + e₂) := (pw_add a e₁ e₂).eqSymm
theorem pt_pw_add_split {a e₁ e₂ : PTm n} :
    Γ ⊢[PRAAx] pw a (e₁ + e₂) ≐ pw a e₁ * pw a e₂ := pw_add a e₁ e₂

theorem pt_pw_succ {a m : PTm n} : Γ ⊢[PRAAx] pw a (succ m) ≐ pw a m * a := pw_succ a m

theorem pt_pw_split_of_le {b eA eC : PTm n} (h : Γ ⊢[PRAAx] le eA eC) :
    Γ ⊢[PRAAx] pw b eC ≐ pw b eA * pw b (PTm.monus eC eA) :=
  (pt_pw_congr_exp b (eq_add_of_le h)).eqTrans (pw_add b eA (PTm.monus eC eA))

theorem pt_pw_split_of_eq {b eA d eC : PTm n} (h : Γ ⊢[PRAAx] eC ≐ eA + d) :
    Γ ⊢[PRAAx] pw b eC ≐ pw b eA * pw b d :=
  (pt_pw_congr_exp b h).eqTrans (pw_add b eA d)

theorem pt_mul_one_left {a : PTm n} : Γ ⊢[PRAAx] one * a ≐ a := one_mul a
theorem pt_mul_one_right {a : PTm n} : Γ ⊢[PRAAx] a * one ≐ a := Common.mul_one_right a
theorem pt_mul_zero_left {a : PTm n} : Γ ⊢[PRAAx] zero * a ≐ zero := zero_mul a
theorem pt_mul_zero_right {a : PTm n} : Γ ⊢[PRAAx] a * zero ≐ zero := mul_zero a

theorem pt_mul_swap_head {X Y R : PTm n} :
    Γ ⊢[PRAAx] (X * R) * Y ≐ (X * Y) * R := by ipra_ring

theorem pt_mul_push_right {H R Y : PTm n} :
    Γ ⊢[PRAAx] (H * R) * Y ≐ H * (R * Y) := by ipra_ring

theorem pt_pull_head {H X R : PTm n} :
    Γ ⊢[PRAAx] H * (X * R) ≐ X * (H * R) := by ipra_ring

theorem pt_pull_last {H X : PTm n} :
    Γ ⊢[PRAAx] H * X ≐ X * H := mul_comm H X

theorem pt_le_refl {a : PTm n} : Γ ⊢[PRAAx] le a a := le_refl a
theorem pt_le_trans {a b c : PTm n} (h1 : Γ ⊢[PRAAx] le a b) (h2 : Γ ⊢[PRAAx] le b c) :
    Γ ⊢[PRAAx] le a c := le_trans h1 h2
theorem pt_lt_of_lt_of_le {a b c : PTm n} (h1 : Γ ⊢[PRAAx] lt a b) (h2 : Γ ⊢[PRAAx] le b c) :
    Γ ⊢[PRAAx] lt a c := le_trans h1 h2
theorem pt_lt_of_le_of_lt {a b c : PTm n} (h1 : Γ ⊢[PRAAx] le a b) (h2 : Γ ⊢[PRAAx] lt b c) :
    Γ ⊢[PRAAx] lt a c := lt_of_le_of_lt h1 h2

theorem pt_le_of_eq {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) : Γ ⊢[PRAAx] le a b :=
  le_congr (.eqRefl a) h (le_refl a)

theorem pt_le_of_norm {a a' b b' : PTm n}
    (ha : Γ ⊢[PRAAx] a ≐ a') (hb : Γ ⊢[PRAAx] b ≐ b') (h : Γ ⊢[PRAAx] le a' b') :
    Γ ⊢[PRAAx] le a b := le_congr ha.eqSymm hb.eqSymm h

theorem pt_lt_of_norm {a a' b b' : PTm n}
    (ha : Γ ⊢[PRAAx] a ≐ a') (hb : Γ ⊢[PRAAx] b ≐ b') (h : Γ ⊢[PRAAx] lt a' b') :
    Γ ⊢[PRAAx] lt a b := pt_le_of_norm (congrSucc ha) hb h

theorem pt_zero_le {b : PTm n} : Γ ⊢[PRAAx] le zero b := zero_le b

theorem pt_num_le_num {a b : ℕ} (h : Nat.ble a b = true) :
    Γ ⊢[PRAAx] le (PTm.num a) (PTm.num b) :=
  OrderTactics.num_le_num (Nat.le_of_ble_eq_true h)

theorem pt_num_lt_num {a b : ℕ} (h : Nat.ble (a + 1) b = true) :
    Γ ⊢[PRAAx] lt (PTm.num a) (PTm.num b) :=
  le_congr (pt_succ_num a).eqSymm (.eqRefl _) (pt_num_le_num h)

theorem pt_one_le_num {k : ℕ} (h : Nat.ble 1 k = true) :
    Γ ⊢[PRAAx] le one (PTm.num k) :=
  OrderTactics.one_le_num (Nat.le_of_ble_eq_true h)

theorem pt_pw_le_pw (m : PTm n) {a b : PTm n} (h : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] le (pw a m) (pw b m) := pw_le_pw m h

theorem pt_pw_le_pw_exp {a m k : PTm n} (ha : Γ ⊢[PRAAx] le one a) (hmk : Γ ⊢[PRAAx] le m k) :
    Γ ⊢[PRAAx] le (pw a m) (pw a k) := pw_le_pw_exp ha hmk

theorem pt_pw_le_pw_both {a b m k : PTm n}
    (hab : Γ ⊢[PRAAx] le a b) (hb : Γ ⊢[PRAAx] le one b) (hmk : Γ ⊢[PRAAx] le m k) :
    Γ ⊢[PRAAx] le (pw a m) (pw b k) :=
  le_trans (pw_le_pw m hab) (pw_le_pw_exp hb hmk)

theorem pt_le_base_pw {a e : PTm n} (he : Γ ⊢[PRAAx] le one e) :
    Γ ⊢[PRAAx] le a (pw a e) := le_base_pw he

theorem pt_pw_one_le (m : PTm n) {a : PTm n} (ha : Γ ⊢[PRAAx] le one a) :
    Γ ⊢[PRAAx] le one (pw a m) := pw_one_le ha m

theorem pt_mul_le_mul {a b c d : PTm n}
    (h1 : Γ ⊢[PRAAx] le a b) (h2 : Γ ⊢[PRAAx] le c d) :
    Γ ⊢[PRAAx] le (a * c) (b * d) := Common.mul_le_mul h1 h2

theorem pt_mul_le_mul_left_one (a : PTm n) {c : PTm n} (hc : Γ ⊢[PRAAx] le one c) :
    Γ ⊢[PRAAx] le a (a * c) :=
  le_congr (Common.mul_one_right a) (.eqRefl _) (mul_le_mul_left a hc)

theorem pt_mul_le_mul_right_one (a : PTm n) {c : PTm n} (hc : Γ ⊢[PRAAx] le one c) :
    Γ ⊢[PRAAx] le a (c * a) :=
  le_congr (one_mul a) (.eqRefl _) (mul_le_mul_right a hc)

theorem pt_mul_le_mul_left (c : PTm n) {a b : PTm n} (h : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] le (c * a) (c * b) := mul_le_mul_left c h

theorem pt_mul_cancel_le {c a b : PTm n} (hc : Γ ⊢[PRAAx] le one c)
    (h : Γ ⊢[PRAAx] le (c * a) (c * b)) : Γ ⊢[PRAAx] le a b :=
  Common.mul_cancel_le hc h

/-- Strict monotonicity of exponentiation when the exponent is positive (`1 ≤ d`). -/
theorem pt_pw_lt_pw_succ {a b d : PTm n}
    (hab : Γ ⊢[PRAAx] lt a b) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] lt (pw a d) (pw b d) := by
  have hdpos := Common.pos_of_one_le hd
  have hpa : Γ ⊢[PRAAx] pw a d ≐ pw a (PTm.pred d) * a :=
    (pt_pw_congr_exp a hdpos).eqTrans (pw_succ a (PTm.pred d))
  have hpb : Γ ⊢[PRAAx] pw b d ≐ pw b (PTm.pred d) * b :=
    (pt_pw_congr_exp b hdpos).eqTrans (pw_succ b (PTm.pred d))
  have h1 : Γ ⊢[PRAAx] le (pw a (PTm.pred d)) (pw b (PTm.pred d)) :=
    pw_le_pw (PTm.pred d) (le_of_lt hab)
  have h2 : Γ ⊢[PRAAx] le one (pw b (PTm.pred d)) :=
    pw_one_le (le_trans (Common.one_le_succ a) hab) (PTm.pred d)
  have hlt : Γ ⊢[PRAAx] lt (pw a (PTm.pred d) * a) (pw b (PTm.pred d) * b) := by
    ipra_le! with [h1, h2, hab]
  exact pt_lt_of_norm hpa hpb hlt

/-- Root extraction for `≤` when the common exponent satisfies `1 ≤ d`. -/
theorem pt_le_of_pw_le_pw {a b d : PTm n} (hd : Γ ⊢[PRAAx] le one d)
    (h : Γ ⊢[PRAAx] le (pw a d) (pw b d)) : Γ ⊢[PRAAx] le a b :=
  .orE (lt_or_le b a) (le_lt_absurd _ h.wk (pt_pw_lt_pw_succ Prf.hyp0 hd.wk)) Prf.hyp0

/-- Root extraction for `<` (no exponent positivity needed). -/
theorem pt_lt_of_pw_lt_pw {a b d : PTm n}
    (h : Γ ⊢[PRAAx] lt (pw a d) (pw b d)) : Γ ⊢[PRAAx] lt a b :=
  .orE (lt_or_le a b) Prf.hyp0 (le_lt_absurd _ (pw_le_pw d Prf.hyp0) h.wk)

theorem pt_pw_combine_two {a₁ a₂ c e₁ e₂ e : PTm n}
    (h1 : Γ ⊢[PRAAx] le a₁ c) (h2 : Γ ⊢[PRAAx] le a₂ c)
    (hc : Γ ⊢[PRAAx] le one c) (he : Γ ⊢[PRAAx] le (e₁ + e₂) e) :
    Γ ⊢[PRAAx] le (pw a₁ e₁ * pw a₂ e₂) (pw c e) :=
  le_trans
    (le_congr (.eqRefl _) (pw_add c e₁ e₂).eqSymm
      (Common.mul_le_mul (pw_le_pw e₁ h1) (pw_le_pw e₂ h2)))
    (pw_le_pw_exp hc he)

theorem pt_pw_split_two {b c₁ c₂ e e₁ e₂ : PTm n}
    (h1 : Γ ⊢[PRAAx] le b c₁) (h2 : Γ ⊢[PRAAx] le b c₂)
    (hb : Γ ⊢[PRAAx] le one b) (he : Γ ⊢[PRAAx] le e (e₁ + e₂)) :
    Γ ⊢[PRAAx] le (pw b e) (pw c₁ e₁ * pw c₂ e₂) :=
  le_trans (pw_le_pw_exp hb he)
    (le_congr (pw_add b e₁ e₂).eqSymm (.eqRefl _)
      (Common.mul_le_mul (pw_le_pw e₁ h1) (pw_le_pw e₂ h2)))

theorem pt_pos_of_lt {a b : PTm n} (h : Γ ⊢[PRAAx] lt a b) : Γ ⊢[PRAAx] le one b :=
  le_trans (Common.one_le_succ a) h

theorem pt_pos_of_eq_succ {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ succ b) : Γ ⊢[PRAAx] le one a :=
  Order.zero_lt_of_eq_succ h

theorem pt_pos_of_eq {a b : PTm n} (h : Γ ⊢[PRAAx] b ≐ a) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] le one a := le_congr (.eqRefl _) h hb

theorem pt_pos_mul {a b : PTm n} (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] le one (a * b) := Common.one_le_mul a b ha hb

theorem pt_pos_add_l (b : PTm n) {a : PTm n} (ha : Γ ⊢[PRAAx] le one a) :
    Γ ⊢[PRAAx] le one (a + b) := OrderTactics.one_le_add_right ha

theorem pt_pos_add_r (a : PTm n) {b : PTm n} (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] le one (a + b) := OrderTactics.one_le_add_left hb

theorem pt_andI {φ ψ : Fm PTm n} (h1 : Γ ⊢[PRAAx] φ) (h2 : Γ ⊢[PRAAx] ψ) :
    Γ ⊢[PRAAx] φ ⋏ ψ := .andI h1 h2

end KernelHelpers

/-! ## MetaM Infrastructure (Opaque-Safe) -/

open Lean Elab Tactic Meta

private def isDefEqFast (a b : Expr) : MetaM Bool := do
  let a ← instantiateMVars a
  let b ← instantiateMVars b
  if a == b then return true
  withTransparency .reducible (withNewMCtxDepth (isDefEq a b))

private partial def natLitOf? : Expr → Option Nat
  | .lit (.natVal k) => some k
  | .const ``Nat.zero _ => some 0
  | .app (.const ``Nat.succ _) k => (natLitOf? k).map (· + 1)
  | e =>
    if e.isAppOfArity ``OfNat.ofNat 3 then
      natLitOf? e.getAppArgs[1]!
    else
      none

private def matchPTmBin? (n1 n2 n3 : Name) (e : Expr) : Option (Expr × Expr) :=
  if e.isAppOfArity n1 6 then
    let a := e.getAppArgs; some (a[4]!, a[5]!)
  else if e.isAppOfArity n2 4 then
    let a := e.getAppArgs; some (a[2]!, a[3]!)
  else if e.isAppOfArity n3 3 then
    let a := e.getAppArgs; some (a[1]!, a[2]!)
  else
    none

private def matchPTmZero? (e : Expr) : Bool :=
  e.isAppOfArity ``LeanProofs.ConciseIPRA.PTm.zero 1

private def matchPTmSucc? (e : Expr) : Option Expr :=
  if e.isAppOfArity ``LeanProofs.ConciseIPRA.PTm.succ 2 then
    some e.getAppArgs[1]!
  else
    none

private def matchPTmOne? (e : Expr) : Bool :=
  if e.isAppOfArity ``LeanProofs.IPRA.one 1 then
    true
  else if let some x := matchPTmSucc? e then
    matchPTmZero? x
  else
    false

private def matchPTmTwo? (e : Expr) : Bool :=
  if e.isAppOfArity ``LeanProofs.IPRA.two 1 then
    true
  else if let some x := matchPTmSucc? e then
    matchPTmOne? x
  else
    false

private def matchPTmNum? (e : Expr) : Option Nat :=
  if e.isAppOfArity ``LeanProofs.IPRA.PTm.num 2 then
    natLitOf? e.getAppArgs[1]!
  else
    none

private def matchPTmAdd? (e : Expr) : Option (Expr × Expr) :=
  matchPTmBin? ``HAdd.hAdd ``Add.add `LeanProofs.IPRA.PTm.add e

private def matchPTmMul? (e : Expr) : Option (Expr × Expr) :=
  matchPTmBin? ``HMul.hMul ``Mul.mul `LeanProofs.IPRA.PTm.mul e

private def matchPw? (e : Expr) : Option (Expr × Expr) :=
  if e.isAppOfArity ``LeanProofs.IPRA.pw 3 then
    let a := e.getAppArgs; some (a[1]!, a[2]!)
  else if e.isAppOfArity ``LeanProofs.IPRA.ap2 4 then
    let a := e.getAppArgs
    if a[1]!.isConstOf ``LeanProofs.IPRA.powF then
      some (a[3]!, a[2]!)
    else
      none
  else
    none

private def matchFactF? (e : Expr) : Option (Expr × Expr) :=
  if e.isAppOfArity ``LeanProofs.IPRA.ap2 4 then
    let a := e.getAppArgs
    if a[1]!.isConstOf ``LeanProofs.IPRA.factF then
      some (a[2]!, a[3]!)
    else
      none
  else
    none

private def matchIsqrtSucc? (e : Expr) : Option Expr :=
  if e.isAppOfArity ``LeanProofs.IPRA.isqrt 2 then
    matchPTmSucc? e.getAppArgs[1]!
  else
    none

private def matchLe? (φ : Expr) : Option (Expr × Expr) :=
  if φ.isAppOfArity ``LeanProofs.IPRA.le 3 then
    let a := φ.getAppArgs; some (a[1]!, a[2]!)
  else
    none

private def matchLt? (φ : Expr) : Option (Expr × Expr) :=
  if φ.isAppOfArity ``LeanProofs.IPRA.lt 3 then
    let a := φ.getAppArgs; some (a[1]!, a[2]!)
  else
    none

private def matchFmEq? (φ : Expr) : Option (Expr × Expr) :=
  if φ.isAppOfArity ``LeanProofs.ConciseIPRA.Fm.eq 4 then
    let a := φ.getAppArgs; some (a[2]!, a[3]!)
  else
    none

private def matchFmAnd? (φ : Expr) : Option (Expr × Expr) :=
  if φ.isAppOfArity ``LeanProofs.ConciseIPRA.Fm.and 4 then
    let a := φ.getAppArgs; some (a[2]!, a[3]!)
  else
    none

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
    throwError "{label} has type `{ty}`, expected `Γ ⊢[PRAAx] φ`"

private def isProtectedHead (fn : Name) : Bool :=
  fn == ``LeanProofs.IPRA.PTm.num ||
  fn == ``LeanProofs.ConciseIPRA.PTm.zero ||
  fn == ``LeanProofs.ConciseIPRA.PTm.succ ||
  fn == ``LeanProofs.ConciseIPRA.PTm.app ||
  fn == ``LeanProofs.ConciseIPRA.Syn.var ||
  fn == ``LeanProofs.ConciseIPRA.Syn.subst ||
  fn == ``LeanProofs.ConciseIPRA.Syn.shift ||
  fn == ``LeanProofs.IPRA.one ||
  fn == ``LeanProofs.IPRA.two ||
  fn == ``LeanProofs.IPRA.ap1 ||
  fn == ``LeanProofs.IPRA.ap2 ||
  fn == ``LeanProofs.IPRA.isqrt ||
  fn == ``LeanProofs.IPRA.PTm.monus ||
  fn == ``LeanProofs.IPRA.PTm.pred ||
  fn == ``LeanProofs.IPRA.pw ||
  fn == ``HAdd.hAdd || fn == ``Add.add || fn == `LeanProofs.IPRA.PTm.add ||
  fn == ``HMul.hMul || fn == ``Mul.mul || fn == `LeanProofs.IPRA.PTm.mul

private def exprContainsConst (e : Expr) (target : Name) : Bool :=
  (e.find? (fun sub => sub.isConstOf target)).isSome

private def isLightweightUnitHead (fn : Name) : MetaM Bool := do
  if fn.getString! != "unit" then
    return false
  let env ← getEnv
  match env.find? fn with
  | some (.defnInfo info) =>
    return exprContainsConst info.value ``LeanProofs.IPRA.pw
  | _ => return false

private def unfoldOneSafe? (extraUnfold : NameSet) (e : Expr) : MetaM (Option Expr) := do
  let e ← instantiateMVars e
  if e.isFVar then
    let decl ← e.fvarId!.getDecl
    if let some v := decl.value? then
      return some (← instantiateMVars v)
    return none
  if let some fn := e.getAppFn.constName? then
    if isProtectedHead fn then
      return none
    if extraUnfold.contains fn || (← isReducible fn) || (← isLightweightUnitHead fn) then
      if let some e' ← unfoldDefinition? e then
        return some (← instantiateMVars e')
  return none

private partial def unfoldHeadSafe (extraUnfold : NameSet) (e : Expr) (fuel : Nat := 16) :
    MetaM Expr := do
  let mut cur ← instantiateMVars e
  for _ in [:fuel] do
    let some nxt ← unfoldOneSafe? extraUnfold cur | break
    cur := nxt
  return cur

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

private def parsePtWithClause (w? : Option (TSyntax `ipraWithClause)) :
    Option (Array Term) × Bool :=
  match w? with
  | none => (none, true)
  | some w =>
    match w with
    | `(ipraWithClause| with [*]) => (none, true)
    | `(ipraWithClause| with [*, $hs,*]) => (some hs.getElems, true)
    | `(ipraWithClause| with [$hs,*]) => (some hs.getElems, false)
    | _ => (none, true)

private def mkPTmOne (n : Expr) : MetaM Expr :=
  mkAppOptM ``LeanProofs.IPRA.one #[some n]

private def mkPTmZero (n : Expr) : MetaM Expr :=
  mkAppOptM ``LeanProofs.ConciseIPRA.PTm.zero #[some n]

private def mkPTmNum (n : Expr) (k : Nat) : MetaM Expr :=
  mkAppOptM ``LeanProofs.IPRA.PTm.num #[some n, some (mkNatLit k)]

private def mkPTmMul (a b : Expr) : MetaM Expr :=
  mkAppM ``HMul.hMul #[a, b]

private def mkPTmAdd (a b : Expr) : MetaM Expr :=
  mkAppM ``HAdd.hAdd #[a, b]

private def mkPTmPw (a m : Expr) : MetaM Expr :=
  mkAppM ``LeanProofs.IPRA.pw #[a, m]

private def mkPTmLe (a b : Expr) : MetaM Expr :=
  mkAppM ``LeanProofs.IPRA.le #[a, b]

private def mkPTmLt (a b : Expr) : MetaM Expr :=
  mkAppM ``LeanProofs.IPRA.lt #[a, b]

private def mkPTmEq (a b : Expr) : MetaM Expr :=
  mkAppM ``LeanProofs.ConciseIPRA.Fm.eq #[a, b]

private def mkPrfTy (n Γ φ : Expr) : MetaM Expr :=
  mkAppOptM ``LeanProofs.ConciseIPRA.Prf
    #[some (mkConst ``LeanProofs.ConciseIPRA.PTm), none,
      some (mkConst ``LeanProofs.ConciseIPRA.PRAAx), some n, some Γ, some φ]

private def mkNatBleTrue (_ _ : Nat) : MetaM Expr :=
  mkEqRefl (mkConst ``Bool.true)

private def mkEqReflPTm (n Γ t : Expr) : MetaM Expr :=
  mkAppOptM ``pt_eq_refl #[some n, some Γ, some t]

private def mkLeReflPTm (n Γ t : Expr) : MetaM Expr :=
  mkAppOptM ``pt_le_refl #[some n, some Γ, some t]

/-! ### Closed Natural Arithmetic Evaluation -/

private def natPowCapped (a b cap : Nat) : Option Nat := Id.run do
  if b == 0 then return some 1
  if a == 0 then return some 0
  if a == 1 then return some 1
  let mut res := 1
  let mut base := a
  let mut exp := b
  while exp > 0 do
    if exp % 2 == 1 then
      if res > cap / base then return none
      res := res * base
      if res > cap then return none
    exp := exp / 2
    if exp > 0 then
      if base > cap / base then return none
      base := base * base
      if base > cap then return none
  return some res

/-- Evaluate a purely constant `PTm` term (≤ `cap`) and build `e ≐ PTm.num v` structurally. -/
private partial def closedNatEval? (n Γ : Expr) (extraUnfold : NameSet) (e : Expr)
    (cap : Nat := 4096) (fuel : Nat := 32) : MetaM (Option (Nat × Expr)) := do
  if fuel == 0 then return none
  let e ← unfoldHeadSafe extraUnfold e
  if matchPTmZero? e then
    let pf ← mkAppOptM ``pt_zero_eq_num0 #[some n, some Γ]
    return some (0, pf)
  if matchPTmOne? e then
    if 1 ≤ cap then
      let pf ← mkAppOptM ``pt_one_eq_num1 #[some n, some Γ]
      return some (1, pf)
    return none
  if matchPTmTwo? e then
    if 2 ≤ cap then
      let pf ← mkAppOptM ``pt_two_eq_num2 #[some n, some Γ]
      return some (2, pf)
    return none
  if let some k := matchPTmNum? e then
    if k ≤ cap then
      return some (k, ← mkEqReflPTm n Γ e)
    return none
  if let some x := matchPTmSucc? e then
    let some (vx, pfx) ← closedNatEval? n Γ extraUnfold x cap (fuel - 1) | return none
    let v := vx + 1
    if v ≤ cap then
      let pfCongr ← mkAppM ``pt_congr_succ #[pfx]
      let pfSucc ← mkAppOptM ``pt_succ_num #[some n, some Γ, some (mkNatLit vx)]
      return some (v, ← mkAppM ``pt_eq_trans #[pfCongr, pfSucc])
    return none
  if let some (a, b) := matchPTmAdd? e then
    let some (va, pfa) ← closedNatEval? n Γ extraUnfold a cap (fuel - 1) | return none
    let some (vb, pfb) ← closedNatEval? n Γ extraUnfold b cap (fuel - 1) | return none
    let v := va + vb
    if v ≤ cap then
      let pfCongr ← mkAppM ``pt_congr_add #[pfa, pfb]
      let pfAdd ← mkAppOptM ``pt_num_add #[some n, some Γ, some (mkNatLit va), some (mkNatLit vb)]
      return some (v, ← mkAppM ``pt_eq_trans #[pfCongr, pfAdd])
    return none
  if let some (a, b) := matchPTmMul? e then
    let some (va, pfa) ← closedNatEval? n Γ extraUnfold a cap (fuel - 1) | return none
    let some (vb, pfb) ← closedNatEval? n Γ extraUnfold b cap (fuel - 1) | return none
    if va == 0 || vb <= cap / va then
      let v := va * vb
      let pfCongr ← mkAppM ``pt_congr_mul #[pfa, pfb]
      let pfMul ← mkAppOptM ``pt_num_mul #[some n, some Γ, some (mkNatLit va), some (mkNatLit vb)]
      return some (v, ← mkAppM ``pt_eq_trans #[pfCongr, pfMul])
    return none
  if let some (a, b) := matchPw? e then
    let some (vb, pfb) ← closedNatEval? n Γ extraUnfold b cap (fuel - 1) | return none
    let some (va, pfa) ← closedNatEval? n Γ extraUnfold a cap (fuel - 1) | return none
    let some v := natPowCapped va vb cap | return none
    let pfCongr ← mkAppM ``pt_congr_pw #[pfa, pfb]
    let pfPw ← mkAppOptM ``pt_pw_num #[some n, some Γ, some (mkNatLit va), some (mkNatLit vb)]
    return some (v, ← mkAppM ``pt_eq_trans #[pfCongr, pfPw])
  return none

private def factorNatPrimes (k : Nat) : Array (Nat × Nat) := Id.run do
  if k ≤ 1 then return #[]
  let mut rem := k
  let mut out : Array (Nat × Nat) := #[]
  let mut p := 2
  while p * p ≤ rem do
    if rem % p == 0 then
      let mut e := 0
      while rem % p == 0 do
        rem := rem / p
        e := e + 1
      out := out.push (p, e)
    p := if p == 2 then 3 else p + 2
  if rem > 1 then
    out := out.push (rem, 1)
  return out

/-! ### Harvested Hypotheses & Local Sub-Solver Bridges -/

private structure EnvState where
  n           : Expr
  Γ           : Expr
  includeCtx  : Bool
  withTerms?  : Option (Array Term)
  simpLs      : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)
  extraUnfold : NameSet
  hyps        : Array (Expr × Expr)  -- (proofExpr, formula)
  posCache    : Array (Expr × Expr)  -- (term, le one term)

private def collectHypotheses (n Γ : Expr) (w? : Option (TSyntax `ipraWithClause)) :
    TacticM (Option (Array Term) × Bool × Array (Expr × Expr)) := do
  let (withTerms?, includeCtx) := parsePtWithClause w?
  let mut raw : Array (Expr × Expr) := #[]
  let pushUnique := fun (arr : Array (Expr × Expr)) (h φ : Expr) => do
    for (_, ψ) in arr do
      if ← isDefEqFast φ ψ then
        return arr
    return arr.push (h, φ)
  if includeCtx then
    let lctx ← getLCtx
    for ldecl in lctx do
      if !ldecl.isImplementationDetail then
        if let some φ ← checkPrfExpr? ldecl.toExpr n Γ then
          raw ← pushUnique raw ldecl.toExpr φ
  if let some ts := withTerms? then
    for tStx in ts do
      let h ← elabTerm tStx none
      let φ ← checkPrfExprStrict m!"hypothesis `{tStx}`" h n Γ
      raw ← pushUnique raw h φ
  return (withTerms?, includeCtx, raw)

private def findPosInList? (list : Array (Expr × Expr)) (t : Expr) : MetaM (Option Expr) := do
  for (a, pf) in list do
    if a == t then return some pf
  for (a, pf) in list do
    if ← isDefEqFast a t then return some pf
  return none

private partial def provePos? (st : EnvState) (t : Expr) (fuel : Nat := 8)
    (visited : Array Expr := #[]) : MetaM (Option Expr) := do
  if fuel == 0 then return none
  let t ← unfoldHeadSafe st.extraUnfold t
  for v in visited do
    if ← isDefEqFast v t then return none
  if let some pf ← findPosInList? st.posCache t then
    return some pf
  for (h, φ) in st.hyps do
    if let some (a, b) := matchLe? φ then
      let aU ← unfoldHeadSafe st.extraUnfold a
      if matchPTmOne? aU || matchPTmTwo? aU then
        if ← isDefEqFast b t then
          if matchPTmOne? aU then return some h
          let p2 ← mkAppOptM ``Common.one_le_two #[some st.n, some st.Γ]
          return some (← mkAppM ``pt_le_trans #[p2, h])
      if let some k := matchPTmNum? aU then
        if k ≥ 1 then
          if ← isDefEqFast b t then
            let pN ← mkAppOptM ``pt_one_le_num
              #[some st.n, some st.Γ, some (mkNatLit k), some (← mkNatBleTrue 1 k)]
            return some (← mkAppM ``pt_le_trans #[pN, h])
    else if let some (_, b) := matchLt? φ then
      if ← isDefEqFast b t then
        return some (← mkAppM ``pt_pos_of_lt #[h])
    else if let some (a, b) := matchFmEq? φ then
      if ← isDefEqFast a t then
        if (matchPTmSucc? (← unfoldHeadSafe st.extraUnfold b)).isSome then
          return some (← mkAppM ``pt_pos_of_eq_succ #[h])
  if matchPTmOne? t then
    return some (← mkLeReflPTm st.n st.Γ (← mkPTmOne st.n))
  if matchPTmTwo? t then
    return some (← mkAppOptM ``Common.one_le_two #[some st.n, some st.Γ])
  if let some k := matchPTmNum? t then
    if k ≥ 1 then
      return some (← mkAppOptM ``pt_one_le_num
        #[some st.n, some st.Γ, some (mkNatLit k), some (← mkNatBleTrue 1 k)])
  if let some a := matchPTmSucc? t then
    return some (← mkAppOptM ``Common.one_le_succ #[some st.n, some st.Γ, some a])
  if let some (x, y) := matchFactF? t then
    return some (← mkAppOptM ``OrderTactics.factF_one_le #[some st.n, some st.Γ, some x, some y])
  if let some z := matchIsqrtSucc? t then
    return some (← mkAppOptM ``Isqrt.one_le_succ #[some st.n, some st.Γ, some z])
  let visited' := visited.push t
  if let some (a, b) := matchPTmMul? t then
    if let some pa ← provePos? st a (fuel - 1) visited' then
      if let some pb ← provePos? st b (fuel - 1) visited' then
        return some (← mkAppM ``pt_pos_mul #[pa, pb])
  if let some (a, b) := matchPTmAdd? t then
    if let some pa ← provePos? st a (fuel - 1) visited' then
      return some (← mkAppM ``pt_pos_add_l #[b, pa])
    if let some pb ← provePos? st b (fuel - 1) visited' then
      return some (← mkAppM ``pt_pos_add_r #[a, pb])
  if let some (a, m) := matchPw? t then
    if let some pa ← provePos? st a (fuel - 1) visited' then
      return some (← mkAppM ``pt_pw_one_le #[m, pa])
  -- Transitivity across harvested `le` / `eq` chains
  for (h, φ) in st.hyps do
    if let some (a, b) := matchLe? φ then
      if ← isDefEqFast b t then
        if let some pa ← provePos? st a (fuel - 1) visited' then
          return some (← mkAppM ``pt_le_trans #[pa, h])
    else if let some (a, b) := matchFmEq? φ then
      if ← isDefEqFast b t then
        if let some pa ← provePos? st a (fuel - 1) visited' then
          return some (← mkAppM ``pt_pos_of_eq #[h, pa])
      if ← isDefEqFast a t then
        if let some pb ← provePos? st b (fuel - 1) visited' then
          return some (← mkAppM ``pt_pos_of_eq #[← mkAppM ``pt_eq_symm #[h], pb])
  return none

private def runSubTactic (goalTy : Expr) (tac : TacticM Unit) : TacticM (Option Expr) := do
  let saved ← saveState
  let savedGoals ← getGoals
  try
    let mv ← mkFreshExprSyntheticOpaqueMVar goalTy
    setGoals [mv.mvarId!]
    tac
    if (← getGoals).isEmpty then
      let pf ← instantiateMVars mv
      setGoals savedGoals
      return some pf
    restoreState saved
    return none
  catch _ =>
    restoreState saved
    return none

private def callIpraAlg? (st : EnvState) (a b : Expr) : TacticM (Option Expr) := do
  if ← isDefEqFast a b then
    return some (← mkEqReflPTm st.n st.Γ a)
  for (h, φ) in st.hyps do
    if let some (a', b') := matchFmEq? φ then
      if (← isDefEqFast a' a) && (← isDefEqFast b' b) then
        return some h
      if (← isDefEqFast a' b) && (← isDefEqFast b' a) then
        return some (← mkAppM ``pt_eq_symm #[h])
  let cA? ← closedNatEval? st.n st.Γ st.extraUnfold a 100_000_000
  let cB? ← closedNatEval? st.n st.Γ st.extraUnfold b 100_000_000
  if let (some (va, pfa), some (vb, pfb)) := (cA?, cB?) then
    if va == vb then
      return some (← mkAppM ``pt_eq_trans #[pfa, ← mkAppM ``pt_eq_symm #[pfb]])
    else
      return none
  let aU ← unfoldHeadSafe st.extraUnfold a
  let bU ← unfoldHeadSafe st.extraUnfold b
  if !(st.hyps.any fun (_, φ) => (matchFmEq? φ).isSome) &&
      (aU.isFVar || cA?.isSome) && (bU.isFVar || cB?.isSome) then
    return none
  let eqTy ← mkPrfTy st.n st.Γ (← mkPTmEq a b)
  runSubTactic eqTy do
    match st.withTerms?, st.includeCtx with
    | some ts, true =>
      if st.simpLs.isEmpty then
        evalTactic (← `(tactic| ipra_alg with [*, $ts,*]))
      else
        evalTactic (← `(tactic| ipra_alg with [*, $ts,*] using [$st.simpLs,*]))
    | some ts, false =>
      if ts.isEmpty then
        if st.simpLs.isEmpty then
          evalTactic (← `(tactic| ipra_alg with []))
        else
          evalTactic (← `(tactic| ipra_alg with [] using [$st.simpLs,*]))
      else
        if st.simpLs.isEmpty then
          evalTactic (← `(tactic| ipra_alg with [$ts,*]))
        else
          evalTactic (← `(tactic| ipra_alg with [$ts,*] using [$st.simpLs,*]))
    | none, _ =>
      if st.simpLs.isEmpty then
        evalTactic (← `(tactic| ipra_alg))
      else
        evalTactic (← `(tactic| ipra_alg using [$st.simpLs,*]))

private def callIpraLe? (st : EnvState) (isLt : Bool) (a b : Expr) : TacticM (Option Expr) := do
  if !isLt then
    if ← isDefEqFast a b then
      return some (← mkLeReflPTm st.n st.Γ a)
  for (h, φ) in st.hyps do
    if !isLt then
      if let some (a', b') := matchLe? φ then
        if (← isDefEqFast a' a) && (← isDefEqFast b' b) then
          return some h
      else if let some (a', b') := matchLt? φ then
        if (← isDefEqFast a' a) && (← isDefEqFast b' b) then
          return some (← mkAppM ``LeanProofs.IPRA.le_of_lt #[h])
    else
      if let some (a', b') := matchLt? φ then
        if (← isDefEqFast a' a) && (← isDefEqFast b' b) then
          return some h
  let cA? ← closedNatEval? st.n st.Γ st.extraUnfold a 100_000_000
  let cB? ← closedNatEval? st.n st.Γ st.extraUnfold b 100_000_000
  if let (some (va, pfa), some (vb, pfb)) := (cA?, cB?) then
    if !isLt then
      if va ≤ vb then
        let pfNum ← mkAppOptM ``pt_num_le_num
          #[some st.n, some st.Γ, some (mkNatLit va), some (mkNatLit vb), some (← mkNatBleTrue va vb)]
        return some (← mkAppM ``pt_le_of_norm #[pfa, pfb, pfNum])
      else
        return none
    else
      if va < vb then
        let pfNum ← mkAppOptM ``pt_num_lt_num
          #[some st.n, some st.Γ, some (mkNatLit va), some (mkNatLit vb), some (← mkNatBleTrue (va + 1) vb)]
        return some (← mkAppM ``pt_lt_of_norm #[pfa, pfb, pfNum])
      else
        return none
  let φ ← if isLt then mkPTmLt a b else mkPTmLe a b
  let leTy ← mkPrfTy st.n st.Γ φ
  runSubTactic leTy do
    match st.withTerms?, st.includeCtx with
    | some ts, false =>
      if ts.isEmpty then
        if st.simpLs.isEmpty then evalTactic (← `(tactic| ipra_le! with []))
        else evalTactic (← `(tactic| ipra_le! with [] using [$st.simpLs,*]))
      else
        if st.simpLs.isEmpty then evalTactic (← `(tactic| ipra_le! with [$ts,*]))
        else evalTactic (← `(tactic| ipra_le! with [$ts,*] using [$st.simpLs,*]))
    | _, _ =>
      -- `ipra_le!` harvests context when `with` is omitted; also check explicit `withTerms?` if any
      if let some ts := st.withTerms? then
        let allTerms ← do
          let lctx ← getLCtx
          let mut arr := ts
          for ldecl in lctx do
            if !ldecl.isImplementationDetail then
              if (← checkPrfExpr? ldecl.toExpr st.n st.Γ).isSome then
                let id := mkIdent ldecl.userName
                arr := arr.push (← `($id))
          pure arr
        if allTerms.isEmpty then
          if st.simpLs.isEmpty then evalTactic (← `(tactic| ipra_le!))
          else evalTactic (← `(tactic| ipra_le! using [$st.simpLs,*]))
        else
          if st.simpLs.isEmpty then evalTactic (← `(tactic| ipra_le! with [$allTerms,*]))
          else evalTactic (← `(tactic| ipra_le! with [$allTerms,*] using [$st.simpLs,*]))
      else
        if st.simpLs.isEmpty then evalTactic (← `(tactic| ipra_le!))
        else evalTactic (← `(tactic| ipra_le! using [$st.simpLs,*]))

private def callIpraPos? (st : EnvState) (t : Expr) : TacticM (Option Expr) := do
  if let some pf ← provePos? st t then
    return some pf
  let posTy ← mkPrfTy st.n st.Γ (← mkPTmLe (← mkPTmOne st.n) t)
  runSubTactic posTy do
    match st.withTerms?, st.includeCtx with
    | some ts, false =>
      if ts.isEmpty then
        if st.simpLs.isEmpty then evalTactic (← `(tactic| ipra_pos []))
        else evalTactic (← `(tactic| ipra_pos [] using [$st.simpLs,*]))
      else
        if st.simpLs.isEmpty then evalTactic (← `(tactic| ipra_pos [$ts,*]))
        else evalTactic (← `(tactic| ipra_pos [$ts,*] using [$st.simpLs,*]))
    | some ts, true =>
      -- Fallback tries context `ipra_pos`, or with extra hints
      try
        if st.simpLs.isEmpty then evalTactic (← `(tactic| ipra_pos))
        else evalTactic (← `(tactic| ipra_pos using [$st.simpLs,*]))
      catch _ =>
        if st.simpLs.isEmpty then evalTactic (← `(tactic| ipra_pos [$ts,*]))
        else evalTactic (← `(tactic| ipra_pos [$ts,*] using [$st.simpLs,*]))
    | none, _ =>
      if st.simpLs.isEmpty then evalTactic (← `(tactic| ipra_pos))
      else evalTactic (← `(tactic| ipra_pos using [$st.simpLs,*]))

/-! ### `PowProd` Representation and Normalization -/

private structure PowFactor where
  base : Expr
  exp  : Expr
  deriving Inhabited

private inductive PowNorm where
  | zero (orig proofToZero : Expr)
  | prod (orig canonTerm proof : Expr) (factors : Array PowFactor)
  deriving Inhabited

private def PowNorm.term : PowNorm → MetaM Expr
  | .zero _ _ => pure (mkConst ``Unit) -- replaced cleanly below
  | .prod _ c _ _ => pure c

private def factorExpr (f : PowFactor) : MetaM Expr :=
  mkPTmPw f.base f.exp

private def buildFactorProdTerm (n : Expr) (fs : Array PowFactor) : MetaM Expr := do
  if fs.isEmpty then
    mkPTmOne n
  else
    let mut acc ← factorExpr fs.back!
    let mut idx := fs.size - 1
    while idx > 0 do
      idx := idx - 1
      let lhs ← factorExpr fs[idx]!
      acc ← mkPTmMul lhs acc
    return acc

/-- Append `(b, e)` (represented as `fac = pw b e`) into right-associated `(acc, term)`. -/
private partial def insertPowFactor (st : EnvState)
    (acc : Array PowFactor) (accTerm : Expr) (f : PowFactor) (facTerm : Expr) :
    MetaM (Array PowFactor × Expr × Expr) := do
  if acc.isEmpty then
    let pf ← mkAppOptM ``pt_mul_one_left #[some st.n, some st.Γ, some facTerm]
    return (#[f], facTerm, pf)
  let h0 := acc[0]!
  let sameBase ← isDefEqFast h0.base f.base
  if sameBase then
    let f' : PowFactor := { base := h0.base, exp := ← mkPTmAdd h0.exp f.exp }
    let eqF ← mkAppM ``pt_congr_pw #[← mkEqReflPTm st.n st.Γ h0.base, ← mkEqReflPTm st.n st.Γ f.exp]
    if acc.size == 1 then
      let pfStep ← mkAppM ``pt_congr_mul #[← mkEqReflPTm st.n st.Γ accTerm, eqF]
      let pfMerge ← mkAppOptM ``pt_pw_add_merge #[some st.n, some st.Γ, some h0.base, some h0.exp, some f.exp]
      let newTerm ← factorExpr f'
      return (#[f'], newTerm, ← mkAppM ``pt_eq_trans #[pfStep, pfMerge])
    else
      let tail := acc.extract 1 acc.size
      let headExpr ← factorExpr h0
      let tailExpr ← buildFactorProdTerm st.n tail
      let pfR ← mkAppM ``pt_congr_mul #[← mkEqReflPTm st.n st.Γ accTerm, eqF]
      let pfSwap ← mkAppOptM ``pt_mul_swap_head
        #[some st.n, some st.Γ, some headExpr, some facTerm, some tailExpr]
      let pfMerge ← mkAppM ``pt_congr_mul
        #[← mkAppOptM ``pt_pw_add_merge #[some st.n, some st.Γ, some h0.base, some h0.exp, some f.exp],
          ← mkEqReflPTm st.n st.Γ tailExpr]
      let pfAll ← mkAppM ``pt_eq_trans #[pfR, ← mkAppM ``pt_eq_trans #[pfSwap, pfMerge]]
      let newHead ← factorExpr f'
      let newTerm ← mkPTmMul newHead tailExpr
      return (#[f'] ++ tail, newTerm, pfAll)
  else
    if acc.size == 1 then
      let newTerm ← mkPTmMul accTerm facTerm
      let pf ← mkEqReflPTm st.n st.Γ newTerm
      return (acc.push f, newTerm, pf)
    else
      let tail := acc.extract 1 acc.size
      let headExpr ← factorExpr h0
      let tailExpr ← buildFactorProdTerm st.n tail
      let (newTail, newTailTerm, pfTail) ← insertPowFactor st tail tailExpr f facTerm
      let pfPush ← mkAppOptM ``pt_mul_push_right
        #[some st.n, some st.Γ, some headExpr, some tailExpr, some facTerm]
      let pfCongr ← mkAppM ``pt_congr_mul #[← mkEqReflPTm st.n st.Γ headExpr, pfTail]
      let newTerm ← mkPTmMul headExpr newTailTerm
      return (#[h0] ++ newTail, newTerm, ← mkAppM ``pt_eq_trans #[pfPush, pfCongr])

/-- Pull factor at index `idx` (`< fs.size`) to the front: `term ≐ factor(idx) * rest` (or `factor(0)`). -/
private partial def pullFactorAt (st : EnvState) (fs : Array PowFactor) (term : Expr) (idx : Nat) :
    MetaM (PowFactor × Array PowFactor × Expr × Expr) := do
  if fs.size == 1 then
    return (fs[0]!, #[], term, ← mkEqReflPTm st.n st.Γ term)
  if idx == 0 then
    let rest := fs.extract 1 fs.size
    let rTerm ← buildFactorProdTerm st.n rest
    return (fs[0]!, rest, rTerm, ← mkEqReflPTm st.n st.Γ term)
  let h0 := fs[0]!
  let headExpr ← factorExpr h0
  let tail := fs.extract 1 fs.size
  let tailExpr ← buildFactorProdTerm st.n tail
  let (pulled, restTail, restTailExpr, pfTail) ← pullFactorAt st tail tailExpr (idx - 1)
  let pulledExpr ← factorExpr pulled
  let pfCongr ← mkAppM ``pt_congr_mul #[← mkEqReflPTm st.n st.Γ headExpr, pfTail]
  if restTail.isEmpty then
    let pfLast ← mkAppOptM ``pt_pull_last #[some st.n, some st.Γ, some headExpr, some pulledExpr]
    let restTerm := headExpr
    return (pulled, #[h0], restTerm, ← mkAppM ``pt_eq_trans #[pfCongr, pfLast])
  else
    let pfHead ← mkAppOptM ``pt_pull_head
      #[some st.n, some st.Γ, some headExpr, some pulledExpr, some restTailExpr]
    let restTerm ← mkPTmMul headExpr restTailExpr
    return (pulled, #[h0] ++ restTail, restTerm, ← mkAppM ``pt_eq_trans #[pfCongr, pfHead])

private def buildFactorListFromNat (n Γ : Expr) (k : Nat) :
    MetaM (Array PowFactor × Expr × Expr) := do
  let pfs := factorNatPrimes k
  let oneE ← mkPTmOne n
  if pfs.isEmpty then
    return (#[], oneE, ← mkEqReflPTm n Γ oneE)
  let rec go (idx : Nat) (rem : Nat) : MetaM (Array PowFactor × Expr × Expr) := do
    if idx + 1 >= pfs.size then
      let (p, e) := pfs[idx]!
      let baseE ← mkPTmNum n p
      if e == 1 then
        let f : PowFactor := { base := baseE, exp := oneE }
        let ft ← factorExpr f
        let pf ← mkAppOptM ``pt_pw_one_right #[some n, some Γ, some baseE]
        return (#[f], ft, pf)
      else
        let expE ← mkPTmNum n e
        let f : PowFactor := { base := baseE, exp := expE }
        let ft ← factorExpr f
        let pf ← mkAppOptM ``pt_num_pow_exact
          #[some n, some Γ, some (mkNatLit p), some (mkNatLit e), some (mkNatLit rem),
            some (← mkEqRefl (mkNatLit rem))]
        return (#[f], ft, pf)
    else
      let (p, e) := pfs[idx]!
      let q := rem / (p ^ e)
      let (restFs, restTerm, pfRest) ← go (idx + 1) q
      let baseE ← mkPTmNum n p
      let expE ← if e == 1 then pure oneE else mkPTmNum n e
      let f : PowFactor := { base := baseE, exp := expE }
      let ft ← factorExpr f
      let pfSplit ←
        if e == 1 then
          let pf1 ← mkAppOptM ``pt_num_split_p1
            #[some n, some Γ, some (mkNatLit p), some (mkNatLit q), some (mkNatLit rem),
              some (← mkEqRefl (mkNatLit rem))]
          let pfOne ← mkAppOptM ``pt_pw_one_right #[some n, some Γ, some baseE]
          let numQ ← mkPTmNum n q
          let pfC ← mkAppM ``pt_congr_mul #[pfOne, ← mkEqReflPTm n Γ numQ]
          mkAppM ``pt_eq_trans #[pf1, pfC]
        else
          mkAppOptM ``pt_num_pow_split
            #[some n, some Γ, some (mkNatLit p), some (mkNatLit e), some (mkNatLit q),
              some (mkNatLit rem), some (← mkEqRefl (mkNatLit rem))]
      let pfCongr ← mkAppM ``pt_congr_mul #[← mkEqReflPTm n Γ ft, pfRest]
      let outTerm ← mkPTmMul ft restTerm
      return (#[f] ++ restFs, outTerm, ← mkAppM ``pt_eq_trans #[pfSplit, pfCongr])
  termination_by pfs.size - idx
  go 0 k

mutual
private partial def normExpSub (st : EnvState) (factorComps : Bool) (e : Expr) (fuel : Nat := 12) :
    TacticM (Expr × Expr) := do
  let e ← unfoldHeadSafe st.extraUnfold e
  if fuel == 0 then
    return (e, ← mkEqReflPTm st.n st.Γ e)
  if matchPTmTwo? e && !(e.isAppOfArity ``LeanProofs.ConciseIPRA.PTm.succ 2) then
    return (← mkPTmNum st.n 2, ← mkAppOptM ``pt_two_eq_num2 #[some st.n, some st.Γ])
  if let some _ := matchPw? e then
    let pn ← normalizePowProd st factorComps e (fuel - 1)
    match pn with
    | .zero _ pf => return (← mkPTmZero st.n, pf)
    | .prod _ cTerm pf _ => return (cTerm, pf)
  if let some (a, b) := matchPTmMul? e then
    let (a', pa) ← normExpSub st factorComps a (fuel - 1)
    let (b', pb) ← normExpSub st factorComps b (fuel - 1)
    return (← mkPTmMul a' b', ← mkAppM ``pt_congr_mul #[pa, pb])
  if let some (a, b) := matchPTmAdd? e then
    let (a', pa) ← normExpSub st factorComps a (fuel - 1)
    let (b', pb) ← normExpSub st factorComps b (fuel - 1)
    return (← mkPTmAdd a' b', ← mkAppM ``pt_congr_add #[pa, pb])
  if let some a := matchPTmSucc? e then
    let (a', pa) ← normExpSub st factorComps a (fuel - 1)
    return (← mkAppM ``LeanProofs.ConciseIPRA.PTm.succ #[a'], ← mkAppM ``pt_congr_succ #[pa])
  return (e, ← mkEqReflPTm st.n st.Γ e)

private partial def normArithSub (st : EnvState) (factorComps : Bool) (e : Expr) (fuel : Nat := 16) :
    TacticM (Expr × Expr) := do
  let e ← unfoldHeadSafe st.extraUnfold e
  if fuel == 0 then
    return (e, ← mkEqReflPTm st.n st.Γ e)
  if matchPTmTwo? e && !(e.isAppOfArity ``LeanProofs.ConciseIPRA.PTm.succ 2) then
    let num2 ← mkPTmNum st.n 2
    let pf ← mkAppOptM ``pt_two_eq_num2 #[some st.n, some st.Γ]
    return (num2, pf)
  if let some _ := matchPw? e then
    let pn ← normalizePowProd st factorComps e (fuel - 1)
    match pn with
    | .zero _ pf => return (← mkPTmZero st.n, pf)
    | .prod _ cTerm pf _ => return (cTerm, pf)
  if let some _ := matchPTmMul? e then
    let pn ← normalizePowProd st factorComps e (fuel - 1)
    match pn with
    | .zero _ pf => return (← mkPTmZero st.n, pf)
    | .prod _ cTerm pf _ => return (cTerm, pf)
  if let some (a, b) := matchPTmAdd? e then
    let (a', pa) ← normArithSub st factorComps a (fuel - 1)
    let (b', pb) ← normArithSub st factorComps b (fuel - 1)
    return (← mkPTmAdd a' b', ← mkAppM ``pt_congr_add #[pa, pb])
  if let some a := matchPTmSucc? e then
    let (a', pa) ← normArithSub st factorComps a (fuel - 1)
    return (← mkAppM ``LeanProofs.ConciseIPRA.PTm.succ #[a'], ← mkAppM ``pt_congr_succ #[pa])
  return (e, ← mkEqReflPTm st.n st.Γ e)

private partial def mergePowNorms (st : EnvState) (orig : Expr) (l r : PowNorm) :
    TacticM PowNorm := do
  match l, r with
  | .zero _ pfL, _ =>
    let (_, rhs) := matchPTmMul? orig |>.getD (orig, orig)
    let pfMul ← mkAppM ``pt_congr_mul #[pfL, ← mkEqReflPTm st.n st.Γ rhs]
    let pfZero ← mkAppOptM ``pt_mul_zero_left #[some st.n, some st.Γ, some rhs]
    return .zero orig (← mkAppM ``pt_eq_trans #[pfMul, pfZero])
  | _, .zero _ pfR =>
    let (lhs, _) := matchPTmMul? orig |>.getD (orig, orig)
    let pfMul ← mkAppM ``pt_congr_mul #[← mkEqReflPTm st.n st.Γ lhs, pfR]
    let pfZero ← mkAppOptM ``pt_mul_zero_right #[some st.n, some st.Γ, some lhs]
    return .zero orig (← mkAppM ``pt_eq_trans #[pfMul, pfZero])
  | .prod _ cL pfL fsL, .prod _ cR pfR fsR =>
    if fsL.isEmpty then
      let pfMul ← mkAppM ``pt_congr_mul #[pfL, pfR]
      let pf1 ← mkAppOptM ``pt_mul_one_left #[some st.n, some st.Γ, some cR]
      return .prod orig cR (← mkAppM ``pt_eq_trans #[pfMul, pf1]) fsR
    if fsR.isEmpty then
      let pfMul ← mkAppM ``pt_congr_mul #[pfL, pfR]
      let pf1 ← mkAppOptM ``pt_mul_one_right #[some st.n, some st.Γ, some cL]
      return .prod orig cL (← mkAppM ``pt_eq_trans #[pfMul, pf1]) fsL
    let mut curFs := fsL
    let mut curTerm := cL
    let mut curPf ← mkAppM ``pt_congr_mul #[pfL, pfR]
    for idx in [:fsR.size] do
      let f := fsR[idx]!
      let ft ← factorExpr f
      let (newFs, newTerm, pfIns) ← insertPowFactor st curFs curTerm f ft
      if idx + 1 < fsR.size then
        let rest := fsR.extract (idx + 1) fsR.size
        let restTerm ← buildFactorProdTerm st.n rest
        let pfPush ← mkAppOptM ``pt_mul_push_right #[some st.n, some st.Γ, some curTerm, some ft, some restTerm]
        let pfCongr ← mkAppM ``pt_congr_mul #[pfIns, ← mkEqReflPTm st.n st.Γ restTerm]
        let pfInv ← mkAppM ``pt_eq_symm #[pfPush]
        curPf ← mkAppM ``pt_eq_trans #[curPf, ← mkAppM ``pt_eq_trans #[pfInv, pfCongr]]
        curFs := newFs
        curTerm := newTerm
      else
        curPf ← mkAppM ``pt_eq_trans #[curPf, pfIns]
        curFs := newFs
        curTerm := newTerm
    return .prod orig curTerm curPf curFs

/-- Distribute exponent `e` over `prod _ canonB pfB bFactors` (`pw origBase e`). -/
private partial def distributePowNorm (st : EnvState) (_factorComps : Bool)
    (orig origBase expE : Expr) (pfExp : Expr) (baseNorm : PowNorm) :
    TacticM PowNorm := do
  match baseNorm with
  | .zero _ pfBase =>
    if let some hPos ← callIpraPos? st expE then
      let pf0 ← mkAppOptM ``pt_pw_base_zero #[some st.n, some st.Γ, some origBase, some expE, some pfBase, some hPos]
      let pfC ← mkAppM ``pt_pw_congr_exp #[origBase, pfExp]
      return .zero orig (← mkAppM ``pt_eq_trans #[pfC, pf0])
    else
      let f : PowFactor := { base := ← mkPTmZero st.n, exp := expE }
      let ft ← factorExpr f
      let pf ← mkAppM ``pt_congr_pw #[pfBase, pfExp]
      return .prod orig ft pf #[f]
  | .prod _ _ pfB bFs =>
    if bFs.isEmpty then
      let pfBase1 ← mkAppOptM ``pt_pw_base_one
        #[some st.n, some st.Γ, some origBase, some expE, some pfB]
      let pfC ← mkAppM ``pt_pw_congr_exp #[origBase, pfExp]
      let oneE ← mkPTmOne st.n
      return .prod orig oneE (← mkAppM ``pt_eq_trans #[pfC, pfBase1]) #[]
    let rec distRec (idx : Nat) : MetaM (Array PowFactor × Expr × Expr) := do
      let f := bFs[idx]!
      let ft ← factorExpr f
      let newExp ← if matchPTmOne? f.exp then pure expE else mkPTmMul f.exp expE
      let nf : PowFactor := { base := f.base, exp := newExp }
      let nft ← factorExpr nf
      let pfSingle ←
        if matchPTmOne? f.exp then
          mkAppOptM ``pt_pw_pow_one #[some st.n, some st.Γ, some f.base, some expE]
        else
          mkAppOptM ``pt_pw_pow #[some st.n, some st.Γ, some f.base, some f.exp, some expE]
      if idx + 1 >= bFs.size then
        return (#[nf], nft, pfSingle)
      else
        let rest := bFs.extract (idx + 1) bFs.size
        let restTerm ← buildFactorProdTerm st.n rest
        let (restNewFs, restNewTerm, pfRest) ← distRec (idx + 1)
        let pfSplit ← mkAppOptM ``pt_pw_mul_bases #[some st.n, some st.Γ, some ft, some restTerm, some expE]
        let pfCongr ← mkAppM ``pt_congr_mul #[pfSingle, pfRest]
        let outTerm ← mkPTmMul nft restNewTerm
        return (#[nf] ++ restNewFs, outTerm, ← mkAppM ``pt_eq_trans #[pfSplit, pfCongr])
    let (newFs, newTerm, pfDist) ← distRec 0
    let pfPowBase ← mkAppM ``pt_congr_pw #[pfB, pfExp]
    return .prod orig newTerm (← mkAppM ``pt_eq_trans #[pfPowBase, pfDist]) newFs

private partial def normalizePowProd (st : EnvState) (factorComps : Bool) (e : Expr)
    (fuel : Nat := 24) : TacticM PowNorm := do
  let eOrig ← instantiateMVars e
  let e ← unfoldHeadSafe st.extraUnfold eOrig
  if fuel == 0 then
    let oneE ← mkPTmOne st.n
    let f : PowFactor := { base := e, exp := oneE }
    return .prod eOrig (← factorExpr f) (← mkAppOptM ``pt_pw_one_right #[some st.n, some st.Γ, some e]) #[f]
  -- Closed numerals ≤ 4096 (when factoring composites is enabled, or for 0, 1, 2)
  if factorComps then
    if let some (k, pfNum) ← closedNatEval? st.n st.Γ st.extraUnfold e 4096 (fuel - 1) then
      if k == 0 then
        let pfZ ← mkAppOptM ``pt_num_zero #[some st.n, some st.Γ]
        return .zero eOrig (← mkAppM ``pt_eq_trans #[pfNum, pfZ])
      if k == 1 then
        let pf1 ← mkAppOptM ``pt_num_one #[some st.n, some st.Γ]
        return .prod eOrig (← mkPTmOne st.n) (← mkAppM ``pt_eq_trans #[pfNum, pf1]) #[]
      let (fs, cTerm, pfFac) ← buildFactorListFromNat st.n st.Γ k
      return .prod eOrig cTerm (← mkAppM ``pt_eq_trans #[pfNum, pfFac]) fs
  else
    -- Even without factoring composites, collapse 0, 1, and canonicalize `two` -> `num 2`!
    if matchPTmZero? e then
      return .zero eOrig (← mkEqReflPTm st.n st.Γ e)
    if matchPTmOne? e then
      return .prod eOrig (← mkPTmOne st.n) (← mkEqReflPTm st.n st.Γ e) #[]
    if matchPTmTwo? e then
      let num2 ← mkPTmNum st.n 2
      let oneE ← mkPTmOne st.n
      let pf2 ← mkAppOptM ``pt_two_eq_num2 #[some st.n, some st.Γ]
      let f : PowFactor := { base := num2, exp := oneE }
      let pfW ← mkAppOptM ``pt_pw_one_right #[some st.n, some st.Γ, some num2]
      return .prod eOrig (← factorExpr f) (← mkAppM ``pt_eq_trans #[pf2, pfW]) #[f]
    if let some k := matchPTmNum? e then
      if k == 0 then
        return .zero eOrig (← mkAppOptM ``pt_num_zero #[some st.n, some st.Γ])
      if k == 1 then
        return .prod eOrig (← mkPTmOne st.n) (← mkAppOptM ``pt_num_one #[some st.n, some st.Γ]) #[]
  if let some (a, b) := matchPTmMul? e then
    let na ← normalizePowProd st factorComps a (fuel - 1)
    let nb ← normalizePowProd st factorComps b (fuel - 1)
    return ← mergePowNorms st eOrig na nb
  if let some (base, exp) := matchPw? e then
    let (expN, pfExp) ← normExpSub st factorComps exp (fuel - 1)
    if matchPTmZero? expN || (matchPTmNum? expN == some 0) then
      let pfExp0 ←
        if matchPTmZero? expN then pure pfExp
        else mkAppM ``pt_eq_trans #[pfExp, ← mkAppOptM ``pt_num_zero #[some st.n, some st.Γ]]
      let pfZ ← mkAppOptM ``pt_pw_zero_of_exp #[some st.n, some st.Γ, some base, some exp, some pfExp0]
      return .prod eOrig (← mkPTmOne st.n) pfZ #[]
    let baseN ← normalizePowProd st factorComps base (fuel - 1)
    return ← distributePowNorm st factorComps eOrig base expN pfExp baseN
  -- Atomic base
  let oneE ← mkPTmOne st.n
  let f : PowFactor := { base := e, exp := oneE }
  let ft ← factorExpr f
  let pf ← mkAppOptM ``pt_pw_one_right #[some st.n, some st.Γ, some e]
  return .prod eOrig ft pf #[f]

end

/-! ### `ipra_pow_eq` Solver -/

private partial def solvePowProdEq (st : EnvState) (l r : PowNorm) : TacticM (Option Expr) := do
  match l, r with
  | .zero _ pfL, .zero _ pfR =>
    return some (← mkAppM ``pt_eq_trans #[pfL, ← mkAppM ``pt_eq_symm #[pfR]])
  | .zero _ _, .prod _ _ _ _ => return none
  | .prod _ _ _ _, .zero _ _ => return none
  | .prod _ cL pfL fsL, .prod _ cR pfR fsR =>
    let rec go (curFsL : Array PowFactor) (curTermL : Expr)
               (curFsR : Array PowFactor) (curTermR : Expr) : TacticM (Option Expr) := do
      if curFsL.isEmpty && curFsR.isEmpty then
        return some (← mkEqReflPTm st.n st.Γ curTermL)
      let zeroE ← mkPTmZero st.n
      if curFsL.isEmpty then
        let fR := curFsR[0]!
        let some he0 ← callIpraAlg? st fR.exp zeroE | return none
        let pf0 ← mkAppOptM ``pt_pw_zero_of_exp #[some st.n, some st.Γ, some fR.base, some fR.exp, some he0]
        let restR := curFsR.extract 1 curFsR.size
        let restTermR ← buildFactorProdTerm st.n restR
        if restR.isEmpty then
          return some (← mkAppM ``pt_eq_symm #[pf0])
        else
          let some pfRest ← go #[] curTermL restR restTermR | return none
          let pfMul1 ← mkAppOptM ``pt_mul_one_left #[some st.n, some st.Γ, some restTermR]
          let pfRStep ← mkAppM ``pt_eq_trans #[← mkAppM ``pt_congr_mul #[pf0, ← mkEqReflPTm st.n st.Γ restTermR], pfMul1]
          return some (← mkAppM ``pt_eq_trans #[pfRest, ← mkAppM ``pt_eq_symm #[pfRStep]])
      let fL := curFsL[0]!
      let restL := curFsL.extract 1 curFsL.size
      let restTermL ← buildFactorProdTerm st.n restL
      let mut matchIdx? : Option (Nat × Expr) := none
      for i in [:curFsR.size] do
        if ← isDefEqFast fL.base curFsR[i]!.base then
          matchIdx? := some (i, ← mkEqReflPTm st.n st.Γ fL.base)
          break
      if matchIdx?.isNone then
        for i in [:curFsR.size] do
          if let some eqB ← callIpraAlg? st fL.base curFsR[i]!.base then
            matchIdx? := some (i, eqB)
            break
      match matchIdx? with
      | some (idxR, eqB) =>
        let (fR, restR, restTermR, pfPullR) ← pullFactorAt st curFsR curTermR idxR
        let some eqExp ← callIpraAlg? st fL.exp fR.exp | return none
        let pfFac ← mkAppM ``pt_congr_pw #[eqB, eqExp]
        if restL.isEmpty && restR.isEmpty then
          return some (← mkAppM ``pt_eq_trans #[pfFac, ← mkAppM ``pt_eq_symm #[pfPullR]])
        else if restL.isEmpty then
          let fHead ← factorExpr fL
          let oneE ← mkPTmOne st.n
          let some pfRest ← go #[] oneE restR restTermR | return none
          let pf1 ← mkAppOptM ``pt_mul_one_right #[some st.n, some st.Γ, some fHead]
          let pfL' ← mkAppM ``pt_eq_symm #[pf1]
          let pfMid ← mkAppM ``pt_congr_mul #[pfFac, pfRest]
          return some (← mkAppM ``pt_eq_trans #[pfL', ← mkAppM ``pt_eq_trans #[pfMid, ← mkAppM ``pt_eq_symm #[pfPullR]]])
        else if restR.isEmpty then
          let fRHead ← factorExpr fR
          let oneE ← mkPTmOne st.n
          let some pfRest ← go restL restTermL #[] oneE | return none
          let pf1 ← mkAppOptM ``pt_mul_one_right #[some st.n, some st.Γ, some fRHead]
          let pfMid ← mkAppM ``pt_congr_mul #[pfFac, pfRest]
          return some (← mkAppM ``pt_eq_trans #[pfMid, ← mkAppM ``pt_eq_trans #[pf1, ← mkAppM ``pt_eq_symm #[pfPullR]]])
        else
          let some pfRest ← go restL restTermL restR restTermR | return none
          let pfMid ← mkAppM ``pt_congr_mul #[pfFac, pfRest]
          return some (← mkAppM ``pt_eq_trans #[pfMid, ← mkAppM ``pt_eq_symm #[pfPullR]])
      | none =>
        -- Check if fL.exp ≐ zero
        let some he0 ← callIpraAlg? st fL.exp zeroE | return none
        let pf0 ← mkAppOptM ``pt_pw_zero_of_exp #[some st.n, some st.Γ, some fL.base, some fL.exp, some he0]
        if restL.isEmpty then
          let oneE ← mkPTmOne st.n
          let some pfRest ← go #[] oneE curFsR curTermR | return none
          return some (← mkAppM ``pt_eq_trans #[pf0, pfRest])
        else
          let some pfRest ← go restL restTermL curFsR curTermR | return none
          let pf1 ← mkAppOptM ``pt_mul_one_left #[some st.n, some st.Γ, some restTermL]
          let pfLStep ← mkAppM ``pt_eq_trans #[← mkAppM ``pt_congr_mul #[pf0, ← mkEqReflPTm st.n st.Γ restTermL], pf1]
          return some (← mkAppM ``pt_eq_trans #[pfLStep, pfRest])
    let some pfCore ← go fsL cL fsR cR | return none
    return some (← mkAppM ``pt_eq_trans #[pfL, ← mkAppM ``pt_eq_trans #[pfCore, ← mkAppM ``pt_eq_symm #[pfR]]])

private partial def runPowEqGoal (st : EnvState) (φ : Expr) : TacticM (Option Expr) := do
  if let some (φ1, φ2) := matchFmAnd? φ then
    let some p1 ← runPowEqGoal st φ1 | return none
    let some p2 ← runPowEqGoal st φ2 | return none
    return some (← mkAppM ``pt_andI #[p1, p2])
  let some (lhs, rhs) := matchFmEq? φ | return none
  if let (some (a1, b1), some (a2, b2)) := (matchPTmAdd? lhs, matchPTmAdd? rhs) then
    if let some p1 ← runPowEqGoal st (← mkPTmEq a1 a2) then
      if let some p2 ← runPowEqGoal st (← mkPTmEq b1 b2) then
        return some (← mkAppM ``pt_congr_add #[p1, p2])
  if let (some a1, some a2) := (matchPTmSucc? lhs, matchPTmSucc? rhs) then
    if let some p ← runPowEqGoal st (← mkPTmEq a1 a2) then
      return some (← mkAppM ``pt_congr_succ #[p])
  let nL ← normalizePowProd st true lhs
  let nR ← normalizePowProd st true rhs
  if let some pf ← solvePowProdEq st nL nR then
    return some pf
  let (lhs', pL) ← normArithSub st true lhs
  let (rhs', pR) ← normArithSub st true rhs
  if let some pfMid ← callIpraAlg? st lhs' rhs' then
    return some (← mkAppM ``pt_eq_trans #[pL, ← mkAppM ``pt_eq_trans #[pfMid, ← mkAppM ``pt_eq_symm #[pR]]])
  return none

/-! ### `ipra_pow_le` Solver -/

private def callPosOrAlg (st : EnvState) (t : Expr) : TacticM (Option Expr) := callIpraPos? st t

private def evalProdToNat? (st : EnvState) (fs : Array PowFactor) (cap : Nat := 100_000_000) :
    TacticM (Option (Nat × Expr × Expr)) := do
  if fs.isEmpty then
    return some (1, ← mkPTmNum st.n 1, ← mkAppOptM ``pt_one_eq_num1 #[some st.n, some st.Γ])
  let rec go (idx : Nat) : TacticM (Option (Nat × Expr × Expr)) := do
    let f := fs[idx]!
    let ft ← factorExpr f
    let some (v0, pf0) ← closedNatEval? st.n st.Γ st.extraUnfold ft cap | return none
    if idx + 1 >= fs.size then
      return some (v0, ← mkPTmNum st.n v0, pf0)
    else
      let some (vR, _, pfR) ← go (idx + 1) | return none
      if v0 == 0 || vR <= cap / v0 then
        let v := v0 * vR
        let pfC ← mkAppM ``pt_congr_mul #[pf0, pfR]
        let pfM ← mkAppOptM ``pt_num_mul #[some st.n, some st.Γ, some (mkNatLit v0), some (mkNatLit vR)]
        return some (v, ← mkPTmNum st.n v, ← mkAppM ``pt_eq_trans #[pfC, pfM])
      return none
  termination_by fs.size - idx
  go 0

private def proveAllPos (st : EnvState) (fs : Array PowFactor) (_term : Expr) :
    TacticM (Option Expr) := do
  if fs.isEmpty then
    return some (← mkLeReflPTm st.n st.Γ (← mkPTmOne st.n))
  let mut proofs : Array Expr := #[]
  for f in fs do
    let some hb ← callPosOrAlg st f.base | return none
    proofs := proofs.push (← mkAppM ``pt_pw_one_le #[f.exp, hb])
  if proofs.isEmpty then
    return some (← mkLeReflPTm st.n st.Γ (← mkPTmOne st.n))
  let rec go (idx : Nat) : MetaM Expr := do
    if idx + 1 >= proofs.size then
      return proofs[idx]!
    else
      let pRest ← go (idx + 1)
      mkAppM ``pt_pos_mul #[proofs[idx]!, pRest]
  termination_by proofs.size - idx
  return some (← go 0)

/-- Match a single factor `(bL, eL)` against `(bR, eR)` for `pw bL eL ≤ pw bR eR`. -/
private def proveSingleFactorLe? (st : EnvState) (fL fR : PowFactor) : TacticM (Option Expr) := do
  let ftL ← factorExpr fL
  let ftR ← factorExpr fR
  if ← isDefEqFast fL.base fR.base then
    if ← isDefEqFast fL.exp fR.exp then
      return some (← mkLeReflPTm st.n st.Γ ftL)
    if matchPTmOne? fL.exp then
      if let some he1 ← callIpraLe? st false (← mkPTmOne st.n) fR.exp then
        let pf1 ← mkAppOptM ``pt_pw_one_left #[some st.n, some st.Γ, some fL.base]
        let pfBase ← mkAppOptM ``pt_le_base_pw #[some st.n, some st.Γ, some fL.base, some fR.exp, some he1]
        return some (← mkAppM ``pt_le_of_norm #[pf1, ← mkEqReflPTm st.n st.Γ ftR, pfBase])
    if let some hPos ← callPosOrAlg st fL.base then
      if let some he ← callIpraLe? st false fL.exp fR.exp then
        return some (← mkAppM ``pt_pw_le_pw_exp #[hPos, he])
    if let some eqE ← callIpraAlg? st fL.exp fR.exp then
      let pf ← mkAppM ``pt_congr_pw #[← mkEqReflPTm st.n st.Γ fL.base, eqE]
      return some (← mkAppM ``pt_le_of_eq #[pf])
    return none
  -- Distinct bases: fast-path numerals vs general `le fL.base fR.base`
  let baseLeOpt? ← do
    let vp? := matchPTmNum? fL.base <|> (if matchPTmTwo? fL.base then some 2 else if matchPTmOne? fL.base then some 1 else none)
    let vq? := matchPTmNum? fR.base <|> (if matchPTmTwo? fR.base then some 2 else if matchPTmOne? fR.base then some 1 else none)
    if let (some vp, some vq) := (vp?, vq?) then
      if vp ≤ vq then
        if (matchPTmNum? fL.base).isSome && (matchPTmNum? fR.base).isSome then
          pure (some (← mkAppOptM ``pt_num_le_num
            #[some st.n, some st.Γ, some (mkNatLit vp), some (mkNatLit vq), some (← mkNatBleTrue vp vq)]))
        else
          callIpraLe? st false fL.base fR.base
      else
        pure none
    else
      callIpraLe? st false fL.base fR.base
  if let some hBase := baseLeOpt? then
    if let some eqE ← callIpraAlg? st fL.exp fR.exp then
      let pfP ← mkAppM ``pt_pw_le_pw #[fL.exp, hBase]
      let pfEq ← mkAppM ``pt_congr_pw #[← mkEqReflPTm st.n st.Γ fR.base, ← mkAppM ``pt_eq_symm #[eqE]]
      return some (← mkAppM ``pt_le_of_norm #[← mkEqReflPTm st.n st.Γ ftL, pfEq, pfP])
    if let some hPosR ← callPosOrAlg st fR.base then
      if let some he ← callIpraLe? st false fL.exp fR.exp then
        return some (← mkAppM ``pt_pw_le_pw_both #[hBase, hPosR, he])
  -- Exponent-grouped numeral comparison `(num p, c1 * e1) ≤ (num q, c2 * e2)`
  if let (some vp, some vq) := (matchPTmNum? fL.base, matchPTmNum? fR.base) then
    let rE1 ← closedNatEval? st.n st.Γ st.extraUnfold fL.exp 100_000
    let rE2 ← closedNatEval? st.n st.Γ st.extraUnfold fR.exp 100_000
    if let (some (e1, pfE1), some (e2, pfE2)) := (rE1, rE2) then
      if let (some lhsV, some rhsV) := (natPowCapped vp e1 100_000_000, natPowCapped vq e2 100_000_000) then
        if lhsV ≤ rhsV then
          let pfExpL ← mkAppM ``pt_pw_congr_exp #[fL.base, pfE1]
          let pfPowL ← mkAppOptM ``pt_pw_num #[some st.n, some st.Γ, some (mkNatLit vp), some (mkNatLit e1)]
          let pfLAll ← mkAppM ``pt_eq_trans #[pfExpL, pfPowL]
          let pfExpR ← mkAppM ``pt_pw_congr_exp #[fR.base, pfE2]
          let pfPowR ← mkAppOptM ``pt_pw_num #[some st.n, some st.Γ, some (mkNatLit vq), some (mkNatLit e2)]
          let pfRAll ← mkAppM ``pt_eq_trans #[pfExpR, pfPowR]
          let pfNum ← mkAppOptM ``pt_num_le_num
            #[some st.n, some st.Γ, some (mkNatLit lhsV), some (mkNatLit rhsV),
              some (← mkNatBleTrue lhsV rhsV)]
          return some (← mkAppM ``pt_le_of_norm #[pfLAll, pfRAll, pfNum])
      let g := Nat.gcd e1 e2
      if g > 1 then
        let c1 := e1 / g
        let c2 := e2 / g
        if let (some b1, some b2) := (natPowCapped vp c1 100_000_000, natPowCapped vq c2 100_000_000) then
          if b1 ≤ b2 then
            let nC1 ← mkPTmNum st.n c1; let nC2 ← mkPTmNum st.n c2; let nG ← mkPTmNum st.n g
            let pfExpL ← callIpraAlg? st fL.exp (← mkPTmMul nC1 nG)
            let pfExpR ← callIpraAlg? st fR.exp (← mkPTmMul nC2 nG)
            if let (some pEL, some pER) := (pfExpL, pfExpR) then
              let pfL1 ← mkAppM ``pt_eq_trans
                #[← mkAppM ``pt_pw_congr_exp #[fL.base, pEL],
                  ← mkAppM ``pt_eq_symm #[← mkAppOptM ``pt_pw_pow #[some st.n, some st.Γ, some fL.base, some nC1, some nG]]]
              let pfL2 ← mkAppM ``pt_congr_pw
                #[← mkAppOptM ``pt_pw_num #[some st.n, some st.Γ, some (mkNatLit vp), some (mkNatLit c1)],
                  ← mkEqReflPTm st.n st.Γ nG]
              let pfLAll ← mkAppM ``pt_eq_trans #[pfL1, pfL2]
              let pfR1 ← mkAppM ``pt_eq_trans
                #[← mkAppM ``pt_pw_congr_exp #[fR.base, pER],
                  ← mkAppM ``pt_eq_symm #[← mkAppOptM ``pt_pw_pow #[some st.n, some st.Γ, some fR.base, some nC2, some nG]]]
              let pfR2 ← mkAppM ``pt_congr_pw
                #[← mkAppOptM ``pt_pw_num #[some st.n, some st.Γ, some (mkNatLit vq), some (mkNatLit c2)],
                  ← mkEqReflPTm st.n st.Γ nG]
              let pfRAll ← mkAppM ``pt_eq_trans #[pfR1, pfR2]
              let pfBaseLe ← mkAppOptM ``pt_num_le_num
                #[some st.n, some st.Γ, some (mkNatLit b1), some (mkNatLit b2), some (← mkNatBleTrue b1 b2)]
              let pfPwLe ← mkAppM ``pt_pw_le_pw #[nG, pfBaseLe]
              return some (← mkAppM ``pt_le_of_norm #[pfLAll, pfRAll, pfPwLe])
  -- Pattern `(num p, num c1 * u1) ≤ (num q, num c2 * u2)`
  if let (some vp, some vq) := (matchPTmNum? fL.base, matchPTmNum? fR.base) then
    let extractScaled (e : Expr) : Option (Nat × Expr) :=
      match matchPTmMul? e with
      | some (x, y) =>
        if let some k := matchPTmNum? x then some (k, y)
        else if let some k := matchPTmNum? y then some (k, x)
        else if matchPTmTwo? x then some (2, y)
        else if matchPTmTwo? y then some (2, x)
        else some (1, e)
      | none => some (1, e)
    if let (some (c1, u1), some (c2, u2)) := (extractScaled fL.exp, extractScaled fR.exp) then
      if let (some b1, some b2) := (natPowCapped vp c1 100_000_000, natPowCapped vq c2 100_000_000) then
        if b1 ≤ b2 && b2 ≥ 1 then
          if let some heU ← callIpraLe? st false u1 u2 then
            let nC1 ← mkPTmNum st.n c1; let nC2 ← mkPTmNum st.n c2
            let pfL1 ← callIpraAlg? st fL.exp (← mkPTmMul nC1 u1)
            let pfR1 ← callIpraAlg? st fR.exp (← mkPTmMul nC2 u2)
            if let (some pEL, some pER) := (pfL1, pfR1) then
              let pfPowL ← mkAppM ``pt_eq_trans
                #[← mkAppM ``pt_pw_congr_exp #[fL.base, pEL],
                  ← mkAppM ``pt_eq_symm #[← mkAppOptM ``pt_pw_pow #[some st.n, some st.Γ, some fL.base, some nC1, some u1]]]
              let pfB1 ← mkAppM ``pt_congr_pw
                #[← mkAppOptM ``pt_pw_num #[some st.n, some st.Γ, some (mkNatLit vp), some (mkNatLit c1)],
                  ← mkEqReflPTm st.n st.Γ u1]
              let pfPowR ← mkAppM ``pt_eq_trans
                #[← mkAppM ``pt_pw_congr_exp #[fR.base, pER],
                  ← mkAppM ``pt_eq_symm #[← mkAppOptM ``pt_pw_pow #[some st.n, some st.Γ, some fR.base, some nC2, some u2]]]
              let pfB2 ← mkAppM ``pt_congr_pw
                #[← mkAppOptM ``pt_pw_num #[some st.n, some st.Γ, some (mkNatLit vq), some (mkNatLit c2)],
                  ← mkEqReflPTm st.n st.Γ u2]
              let numB1 ← mkPTmNum st.n b1; let numB2 ← mkPTmNum st.n b2
              let pfBaseLe ← mkAppOptM ``pt_num_le_num
                #[some st.n, some st.Γ, some (mkNatLit b1), some (mkNatLit b2), some (← mkNatBleTrue b1 b2)]
              let pfInner ←
                match (← callIpraAlg? st u1 u2) with
                | some eu =>
                  let pPw ← mkAppM ``pt_pw_le_pw #[u1, pfBaseLe]
                  let pCg ← mkAppM ``pt_pw_congr_exp #[numB2, ← mkAppM ``pt_eq_symm #[eu]]
                  mkAppM ``pt_le_of_norm #[← mkEqReflPTm st.n st.Γ (← mkPTmPw numB1 u1), pCg, pPw]
                | none =>
                  let hPosB2 ← mkAppOptM ``pt_one_le_num
                    #[some st.n, some st.Γ, some (mkNatLit b2), some (← mkNatBleTrue 1 b2)]
                  mkAppM ``pt_pw_le_pw_both #[pfBaseLe, hPosB2, heU]
              return some (← mkAppM ``pt_le_of_norm
                #[← mkAppM ``pt_eq_trans #[pfPowL, pfB1],
                  ← mkAppM ``pt_eq_trans #[pfPowR, pfB2], pfInner])
  return none

private partial def solvePowProdLe (st : EnvState) (nL nR : PowNorm) : TacticM (Option Expr) := do
  match nL, nR with
  | .zero _ pfL, .zero _ pfR =>
    let pfEq ← mkAppM ``pt_eq_trans #[pfL, ← mkAppM ``pt_eq_symm #[pfR]]
    return some (← mkAppM ``pt_le_of_eq #[pfEq])
  | .zero _ pfL, .prod origR _ _ _ =>
    let pf0 ← mkAppOptM ``pt_zero_le #[some st.n, some st.Γ, some origR]
    return some (← mkAppM ``pt_le_of_norm #[pfL, ← mkEqReflPTm st.n st.Γ origR, pf0])
  | .prod _ _ _ _, .zero _ _ => return none
  | .prod _ cL pfL fsL, .prod _ cR pfR fsR =>
    let rec matchRec (curL : Array PowFactor) (curTermL : Expr)
                     (curR : Array PowFactor) (curTermR : Expr) : TacticM (Option Expr) := do
      if curL.isEmpty then
        if curR.isEmpty then
          return some (← mkLeReflPTm st.n st.Γ curTermL)
        return ← proveAllPos st curR curTermR
      if curR.isEmpty then
        if let some (vL, _, pfEvalL) ← evalProdToNat? st curL then
          if vL ≤ 1 then
            let pfNum ← mkAppOptM ``pt_num_le_num
              #[some st.n, some st.Γ, some (mkNatLit vL), some (mkNatLit 1), some (← mkNatBleTrue vL 1)]
            let pf1 ← mkAppOptM ``pt_one_eq_num1 #[some st.n, some st.Γ]
            return some (← mkAppM ``pt_le_of_norm #[pfEvalL, pf1, pfNum])
        let f0 := curL[0]!
        let restL := curL.extract 1 curL.size
        let zeroE ← mkPTmZero st.n
        let some he0 ← callIpraAlg? st f0.exp zeroE | return none
        let pf0 ← mkAppOptM ``pt_pw_zero_of_exp #[some st.n, some st.Γ, some f0.base, some f0.exp, some he0]
        if restL.isEmpty then
          return some (← mkAppM ``pt_le_of_eq #[pf0])
        else
          let restTermL ← buildFactorProdTerm st.n restL
          let some pfRest ← matchRec restL restTermL #[] curTermR | return none
          let pfStep ← mkAppM ``pt_eq_trans
            #[← mkAppM ``pt_congr_mul #[pf0, ← mkEqReflPTm st.n st.Γ restTermL],
              ← mkAppOptM ``pt_mul_one_left #[some st.n, some st.Γ, some restTermL]]
          return some (← mkAppM ``pt_le_of_norm #[pfStep, ← mkEqReflPTm st.n st.Γ curTermR, pfRest])
      let evL? ← evalProdToNat? st curL
      let evR? ← evalProdToNat? st curR
      if let (some (vL, _, pfEvL), some (vR, _, pfEvR)) := (evL?, evR?) then
        if vL ≤ vR then
          let pfNum ← mkAppOptM ``pt_num_le_num
            #[some st.n, some st.Γ, some (mkNatLit vL), some (mkNatLit vR), some (← mkNatBleTrue vL vR)]
          return some (← mkAppM ``pt_le_of_norm #[pfEvL, pfEvR, pfNum])
      let fL := curL[0]!
      let restL := curL.extract 1 curL.size
      let restTermL ← buildFactorProdTerm st.n restL
      let isCompoundArith (e : Expr) : Bool :=
        (matchPTmAdd? e).isSome || (matchPTmMul? e).isSome ||
        (matchPTmSucc? e).isSome || e.isAppOfArity ``LeanProofs.IPRA.PTm.monus 3 ||
        e.isAppOfArity ``LeanProofs.IPRA.PTm.pred 2 || (matchPw? e).isSome
      -- Priority 1: Exact or alg-equal compound base in curR
      for idxR in [:curR.size] do
        let bR := curR[idxR]!.base
        let sameBase ←
          if ← isDefEqFast fL.base bR then pure true
          else if isCompoundArith fL.base && isCompoundArith bR then
            pure (← callIpraAlg? st fL.base bR).isSome
          else pure false
        if sameBase then
          let (fR, restR, restTermR, pfPullR) ← pullFactorAt st curR curTermR idxR
          if let some pfHead ← proveSingleFactorLe? st fL fR then
            if restL.isEmpty && restR.isEmpty then
              return some (← mkAppM ``pt_le_of_norm
                #[← mkEqReflPTm st.n st.Γ curTermL, pfPullR, pfHead])
            else if restL.isEmpty then
              if let some pfPosTail ← proveAllPos st restR restTermR then
                let fRExpr ← factorExpr fR
                let pfScale ← mkAppM ``pt_mul_le_mul_left_one #[fRExpr, pfPosTail]
                let pfHeadFull ← mkAppM ``pt_le_trans #[pfHead, pfScale]
                return some (← mkAppM ``pt_le_of_norm
                  #[← mkEqReflPTm st.n st.Γ curTermL, pfPullR, pfHeadFull])
            else if restR.isEmpty then
              if let some pfRest ← matchRec restL restTermL #[] (← mkPTmOne st.n) then
                let fRExpr ← factorExpr fR
                let pfOne ← mkAppOptM ``pt_mul_one_right #[some st.n, some st.Γ, some fRExpr]
                let pfMul ← mkAppM ``pt_mul_le_mul #[pfHead, pfRest]
                return some (← mkAppM ``pt_le_of_norm
                  #[← mkEqReflPTm st.n st.Γ curTermL,
                    ← mkAppM ``pt_eq_trans #[pfPullR, ← mkAppM ``pt_eq_symm #[pfOne]], pfMul])
            else
              if let some pfRest ← matchRec restL restTermL restR restTermR then
                let pfMul ← mkAppM ``pt_mul_le_mul #[pfHead, pfRest]
                return some (← mkAppM ``pt_le_of_norm
                  #[← mkEqReflPTm st.n st.Γ curTermL, pfPullR, pfMul])
          if ← isDefEqFast fL.base fR.base then
            if let some hSplitExp ← callIpraLe? st false fR.exp fL.exp then
              let pfSplit ← mkAppOptM ``pt_pw_split_of_le
                #[some st.n, some st.Γ, some fL.base, some fR.exp, some fL.exp, some hSplitExp]
              let remExp ← mkAppM ``LeanProofs.IPRA.PTm.monus #[fL.exp, fR.exp]
              let remFactor : PowFactor := { base := fL.base, exp := remExp }
              let remExpr ← factorExpr remFactor
              let newTermL ← if restL.isEmpty then pure remExpr else mkPTmMul remExpr restTermL
              if !(← isDefEqFast fL.exp fR.exp) && (← closedNatEval? st.n st.Γ st.extraUnfold remExp 4096).isSome then
                let targetR ← if restR.isEmpty then mkPTmOne st.n else pure restTermR
                if let some pfRest ← matchRec (#[remFactor] ++ restL) newTermL restR targetR then
                  let fRExpr ← factorExpr fR
                  let pfHead ← mkLeReflPTm st.n st.Γ fRExpr
                  let pfSwapL ←
                    if restL.isEmpty then pure pfSplit
                    else
                      let pfC ← mkAppM ``pt_congr_mul #[pfSplit, ← mkEqReflPTm st.n st.Γ restTermL]
                      let pfP ← mkAppOptM ``pt_mul_push_right
                        #[some st.n, some st.Γ, some fRExpr, some remExpr, some restTermL]
                      mkAppM ``pt_eq_trans #[pfC, pfP]
                  let pfMul ← mkAppM ``pt_mul_le_mul #[pfHead, pfRest]
                  if restR.isEmpty then
                    let pfOne ← mkAppOptM ``pt_mul_one_right #[some st.n, some st.Γ, some fRExpr]
                    return some (← mkAppM ``pt_le_of_norm
                      #[pfSwapL, ← mkAppM ``pt_eq_trans #[pfPullR, ← mkAppM ``pt_eq_symm #[pfOne]], pfMul])
                  else
                    return some (← mkAppM ``pt_le_of_norm #[pfSwapL, pfPullR, pfMul])
      -- Priority 2: Check if single fL splits into two RHS factors `c1^e1 * c2^e2`
      if curL.size == 1 && curR.size == 2 then
        let f1 := curR[0]!; let f2 := curR[1]!
        let h1? ← callIpraLe? st false fL.base f1.base
        let h2? ← callIpraLe? st false fL.base f2.base
        let hb? ← callPosOrAlg st fL.base
        if let (some h1, some h2, some hb) := (h1?, h2?, hb?) then
          if let some he ← callIpraLe? st false fL.exp (← mkPTmAdd f1.exp f2.exp) then
            return some (← mkAppM ``pt_pw_split_two #[h1, h2, hb, he])
      -- Priority 3: Check if two LHS factors combine into single RHS factor `c^e`
      if curL.size == 2 && curR.size == 1 then
        let f1 := curL[0]!; let f2 := curL[1]!; let fR := curR[0]!
        let h1? ← callIpraLe? st false f1.base fR.base
        let h2? ← callIpraLe? st false f2.base fR.base
        let hc? ← callPosOrAlg st fR.base
        if let (some h1, some h2, some hc) := (h1?, h2?, hc?) then
          if let some he ← callIpraLe? st false (← mkPTmAdd f1.exp f2.exp) fR.exp then
            return some (← mkAppM ``pt_pw_combine_two #[h1, h2, hc, he])
      -- Priority 4: Pair fL with a distinct monotone RHS factor fR
      for idxR in [:curR.size] do
        let fR := curR[idxR]!
        if ← isDefEqFast fL.base fR.base then continue
        if let some pfHead ← proveSingleFactorLe? st fL fR then
          let (_, restR, restTermR, pfPullR) ← pullFactorAt st curR curTermR idxR
          if restL.isEmpty && restR.isEmpty then
            return some (← mkAppM ``pt_le_of_norm #[← mkEqReflPTm st.n st.Γ curTermL, pfPullR, pfHead])
          else if restL.isEmpty then
            if let some pfPosTail ← proveAllPos st restR restTermR then
              let fRExpr ← factorExpr fR
              let pfScale ← mkAppM ``pt_mul_le_mul_left_one #[fRExpr, pfPosTail]
              return some (← mkAppM ``pt_le_of_norm
                #[← mkEqReflPTm st.n st.Γ curTermL, pfPullR, ← mkAppM ``pt_le_trans #[pfHead, pfScale]])
          else if restR.isEmpty then
            if let some pfRest ← matchRec restL restTermL #[] (← mkPTmOne st.n) then
              let fRExpr ← factorExpr fR
              let pfOne ← mkAppOptM ``pt_mul_one_right #[some st.n, some st.Γ, some fRExpr]
              let pfMul ← mkAppM ``pt_mul_le_mul #[pfHead, pfRest]
              return some (← mkAppM ``pt_le_of_norm
                #[← mkEqReflPTm st.n st.Γ curTermL,
                  ← mkAppM ``pt_eq_trans #[pfPullR, ← mkAppM ``pt_eq_symm #[pfOne]], pfMul])
          else
            if let some pfRest ← matchRec restL restTermL restR restTermR then
              let pfMul ← mkAppM ``pt_mul_le_mul #[pfHead, pfRest]
              return some (← mkAppM ``pt_le_of_norm #[← mkEqReflPTm st.n st.Γ curTermL, pfPullR, pfMul])
      -- Priority 5: Drop fL if `fL.exp ≐ zero`
      let zeroE ← mkPTmZero st.n
      if let some he0 ← callIpraAlg? st fL.exp zeroE then
        let pf0 ← mkAppOptM ``pt_pw_zero_of_exp #[some st.n, some st.Γ, some fL.base, some fL.exp, some he0]
        if restL.isEmpty then
          if let some pfPosR ← proveAllPos st curR curTermR then
            return some (← mkAppM ``pt_le_of_norm
              #[pf0, ← mkEqReflPTm st.n st.Γ curTermR, pfPosR])
        else if let some pfRest ← matchRec restL restTermL curR curTermR then
          let pfStep ← mkAppM ``pt_eq_trans
            #[← mkAppM ``pt_congr_mul #[pf0, ← mkEqReflPTm st.n st.Γ restTermL],
              ← mkAppOptM ``pt_mul_one_left #[some st.n, some st.Γ, some restTermL]]
          return some (← mkAppM ``pt_le_of_norm #[pfStep, ← mkEqReflPTm st.n st.Γ curTermR, pfRest])
      return none
    let some pfCore ← matchRec fsL cL fsR cR | return none
    return some (← mkAppM ``pt_le_of_norm #[pfL, pfR, pfCore])

/-- Expand `pw b (succ e) ≐ pw b e * b` and constant additive tails `pw b (x + k)` at leaves for `ipra_le!`. -/
private partial def expandSuccPwSub (st : EnvState) (e : Expr) (fuel : Nat := 12) :
    TacticM (Expr × Expr) := do
  let e ← unfoldHeadSafe st.extraUnfold e
  if fuel == 0 then return (e, ← mkEqReflPTm st.n st.Γ e)
  if matchPTmTwo? e && !(e.isAppOfArity ``LeanProofs.ConciseIPRA.PTm.succ 2) then
    return (← mkPTmNum st.n 2, ← mkAppOptM ``pt_two_eq_num2 #[some st.n, some st.Γ])
  if let some (b, exp) := matchPw? e then
    if let some inner := matchPTmSucc? exp then
      let (b', pb) ← expandSuccPwSub st b (fuel - 1)
      let (in', pi) ← expandSuccPwSub st inner (fuel - 1)
      let pfCongr ← mkAppM ``pt_congr_pw #[pb, ← mkAppM ``pt_congr_succ #[pi]]
      let pfSucc ← mkAppOptM ``pt_pw_succ #[some st.n, some st.Γ, some b', some in']
      return (← mkPTmMul (← mkPTmPw b' in') b', ← mkAppM ``pt_eq_trans #[pfCongr, pfSucc])
    if let some (x, y) := matchPTmAdd? exp then
      if let some (ky, _) ← closedNatEval? st.n st.Γ st.extraUnfold y 8 then
        if 1 ≤ ky && ky ≤ 8 then
          let (b', pb) ← expandSuccPwSub st b (fuel - 1)
          let (x', px) ← normArithSub st true x (fuel - 1)
          let (y', py) ← normArithSub st true y (fuel - 1)
          let pfC ← mkAppM ``pt_congr_pw #[pb, ← mkAppM ``pt_congr_add #[px, py]]
          let pfAdd ← mkAppOptM ``pt_pw_add_split #[some st.n, some st.Γ, some b', some x', some y']
          let tailPw ← mkPTmPw b' y'
          let (tailE, pfTail) ←
            if ky == 1 then
              let rY1 ← closedNatEval? st.n st.Γ st.extraUnfold y' 8
              let (_, pfY1) := rY1.getD (1, ← mkEqReflPTm st.n st.Γ y')
              let pfOne ← mkAppOptM ``pt_num_one #[some st.n, some st.Γ]
              let pfExp1 ← mkAppM ``pt_pw_congr_exp #[b', ← mkAppM ``pt_eq_trans #[pfY1, pfOne]]
              let pf1 ← mkAppOptM ``pt_pw_one_left #[some st.n, some st.Γ, some b']
              pure (b', ← mkAppM ``pt_eq_trans #[pfExp1, pf1])
            else if let some (vc, pfTailNum) ← closedNatEval? st.n st.Γ st.extraUnfold tailPw 100_000_000 then
              pure (← mkPTmNum st.n vc, pfTailNum)
            else
              pure (tailPw, ← mkEqReflPTm st.n st.Γ tailPw)
          let pfMul ← mkAppM ``pt_congr_mul #[← mkEqReflPTm st.n st.Γ (← mkPTmPw b' x'), pfTail]
          return (← mkPTmMul (← mkPTmPw b' x') tailE, ← mkAppM ``pt_eq_trans #[pfC, ← mkAppM ``pt_eq_trans #[pfAdd, pfMul]])
    let (b', pb) ← expandSuccPwSub st b (fuel - 1)
    let (exp', pExp) ← normArithSub st true exp (fuel - 1)
    return (← mkPTmPw b' exp', ← mkAppM ``pt_congr_pw #[pb, pExp])
  if let some (a, b) := matchPTmMul? e then
    let (a', pa) ← expandSuccPwSub st a (fuel - 1)
    let (b', pb) ← expandSuccPwSub st b (fuel - 1)
    return (← mkPTmMul a' b', ← mkAppM ``pt_congr_mul #[pa, pb])
  if let some (a, b) := matchPTmAdd? e then
    let (a', pa) ← expandSuccPwSub st a (fuel - 1)
    let (b', pb) ← expandSuccPwSub st b (fuel - 1)
    return (← mkPTmAdd a' b', ← mkAppM ``pt_congr_add #[pa, pb])
  if let some a := matchPTmSucc? e then
    let (a', pa) ← expandSuccPwSub st a (fuel - 1)
    return (← mkAppM ``LeanProofs.ConciseIPRA.PTm.succ #[a'], ← mkAppM ``pt_congr_succ #[pa])
  return (e, ← mkEqReflPTm st.n st.Γ e)

private partial def collectPwAtoms (e : Expr) (out : Array Expr := #[]) : Array Expr :=
  let out := match matchPw? e with | some _ => out.push e | none => out
  match e with
  | .app f a => collectPwAtoms a (collectPwAtoms f out)
  | _ => out

private def callAdditiveOrderFallback? (st : EnvState) (isLt : Bool) (lhs rhs : Expr) :
    TacticM (Option Expr) := do
  for expandSucc in #[false, true] do
    let (lhs', pfL) ← if expandSucc then expandSuccPwSub st lhs else normArithSub st true lhs
    let (rhs', pfR) ← if expandSucc then expandSuccPwSub st rhs else normArithSub st true rhs
    let atoms := (collectPwAtoms lhs' #[] ++ collectPwAtoms rhs' #[])
    let mut posTerms : Array Expr := #[]
    for pwE in atoms do
      if let some (b, exp) := matchPw? pwE then
        if let some hb ← callPosOrAlg st b then
          posTerms := posTerms.push (← mkAppM ``pt_pw_one_le #[exp, hb])
    let φ ← if isLt then mkPTmLt lhs' rhs' else mkPTmLe lhs' rhs'
    let goalTy ← mkPrfTy st.n st.Γ φ
    let pfMid? ← runSubTactic goalTy do
      let mut allHints : Array Term := #[]
      if st.includeCtx then
        let lctx ← getLCtx
        for ldecl in lctx do
          if !ldecl.isImplementationDetail then
            if (← checkPrfExpr? ldecl.toExpr st.n st.Γ).isSome then
              let id := mkIdent ldecl.userName
              allHints := allHints.push (← `($id))
      if let some ts := st.withTerms? then
        allHints := allHints ++ ts
      for i in [:posTerms.size] do
        let pPf := posTerms[i]!
        let pTy ← inferType pPf
        let uName := Name.mkSimple s!"__pt_pos_hint_{i}"
        let gCur ← getMainGoal
        let gAssert ← gCur.assert uName pTy pPf
        let (fv, gNext) ← gAssert.intro1P
        setGoals [gNext]
        let fName ← gNext.withContext do fv.getUserName
        let id := mkIdent fName
        allHints := allHints.push (← `($id))
      withMainContext do
        if allHints.isEmpty && !st.includeCtx then
          if st.simpLs.isEmpty then evalTactic (← `(tactic| ipra_le! with []))
          else evalTactic (← `(tactic| ipra_le! with [] using [$st.simpLs,*]))
        else if allHints.isEmpty then
          if st.simpLs.isEmpty then evalTactic (← `(tactic| ipra_le!))
          else evalTactic (← `(tactic| ipra_le! using [$st.simpLs,*]))
        else
          if st.simpLs.isEmpty then evalTactic (← `(tactic| ipra_le! with [$allHints,*]))
          else evalTactic (← `(tactic| ipra_le! with [$allHints,*] using [$st.simpLs,*]))
    if let some pfMid := pfMid? then
      let normName := if isLt then ``pt_lt_of_norm else ``pt_le_of_norm
      return some (← mkAppM normName #[pfL, pfR, pfMid])
  return none

private partial def solveLeDirect (st : EnvState) (lhs rhs : Expr) : TacticM (Option Expr) := do
  let cL? ← closedNatEval? st.n st.Γ st.extraUnfold lhs 100_000_000
  let cR? ← closedNatEval? st.n st.Γ st.extraUnfold rhs 100_000_000
  if let (some (vL, pfL), some (vR, pfR)) := (cL?, cR?) then
    if vL ≤ vR then
      let pfNum ← mkAppOptM ``pt_num_le_num
        #[some st.n, some st.Γ, some (mkNatLit vL), some (mkNatLit vR), some (← mkNatBleTrue vL vR)]
      return some (← mkAppM ``pt_le_of_norm #[pfL, pfR, pfNum])
  for (h, φ) in st.hyps do
    if let some (a, b) := matchLe? φ then
      if (← isDefEqFast a lhs) && (← isDefEqFast b rhs) then
        return some h
  for factorComps in #[false, true] do
    let nL ← normalizePowProd st factorComps lhs
    let nR ← normalizePowProd st factorComps rhs
    if let some pf ← solvePowProdLe st nL nR then
      return some pf
  callAdditiveOrderFallback? st false lhs rhs

private def solveLtDirect (st : EnvState) (lhs rhs : Expr) : TacticM (Option Expr) := do
  let cL? ← closedNatEval? st.n st.Γ st.extraUnfold lhs 100_000_000
  let cR? ← closedNatEval? st.n st.Γ st.extraUnfold rhs 100_000_000
  if let (some (vL, pfL), some (vR, pfR)) := (cL?, cR?) then
    if vL < vR then
      let pfNum ← mkAppOptM ``pt_num_lt_num
        #[some st.n, some st.Γ, some (mkNatLit vL), some (mkNatLit vR), some (← mkNatBleTrue (vL + 1) vR)]
      return some (← mkAppM ``pt_lt_of_norm #[pfL, pfR, pfNum])
  if let (some (bL, eL), some (bR, eR)) := (matchPw? lhs, matchPw? rhs) then
    if let some he ← callIpraAlg? st eL eR then
      let hLt? ← callIpraLe? st true bL bR
      let hd? ← callPosOrAlg st eL
      if let (some hLt, some hd) := (hLt?, hd?) then
        let pfPw ← mkAppM ``pt_pw_lt_pw_succ #[hLt, hd]
        let pfR ← mkAppM ``pt_pw_congr_exp #[bR, ← mkAppM ``pt_eq_symm #[he]]
        return some (← mkAppM ``pt_lt_of_norm #[← mkEqReflPTm st.n st.Γ lhs, pfR, pfPw])
  callAdditiveOrderFallback? st true lhs rhs

private partial def runPowLeGoal (st : EnvState) (φ : Expr) : TacticM (Option Expr) := do
  if let some (φ1, φ2) := matchFmAnd? φ then
    let some p1 ← runPowLeGoal st φ1 | return none
    let some p2 ← runPowLeGoal st φ2 | return none
    return some (← mkAppM ``pt_andI #[p1, p2])
  if let some (lhs, rhs) := matchLe? φ then
    return ← solveLeDirect st lhs rhs
  if let some (lhs, rhs) := matchLt? φ then
    return ← solveLtDirect st lhs rhs
  return none

/-! ### `ipra_pow_chain`: Pivot Rewriting & Exponent-Lifting Solver -/

private structure NormIneq where
  pf : Expr
  lhs : Expr
  rhs : Expr
  nL : PowNorm
  nR : PowNorm
  deriving Inhabited

private def buildNormIneqs (st : EnvState) (factorComps : Bool) : TacticM (Array NormIneq) := do
  let mut out : Array NormIneq := #[]
  for (h, φ) in st.hyps do
    if let some (a, b) := matchLe? φ then
      let nL ← normalizePowProd st factorComps a
      let nR ← normalizePowProd st factorComps b
      out := out.push { pf := h, lhs := a, rhs := b, nL, nR }
    else if let some (a, b) := matchLt? φ then
      let pfLe ← mkAppM ``LeanProofs.IPRA.le_of_lt #[h]
      let nL ← normalizePowProd st factorComps a
      let nR ← normalizePowProd st factorComps b
      out := out.push { pf := pfLe, lhs := a, rhs := b, nL, nR }
    else if let some (a, b) := matchFmEq? φ then
      let pfAB ← mkAppM ``pt_le_of_eq #[h]
      let pfBA ← mkAppM ``pt_le_of_eq #[← mkAppM ``pt_eq_symm #[h]]
      let nA ← normalizePowProd st factorComps a
      let nB ← normalizePowProd st factorComps b
      out := out.push { pf := pfAB, lhs := a, rhs := b, nL := nA, nR := nB }
      out := out.push { pf := pfBA, lhs := b, rhs := a, nL := nB, nR := nA }
  return out

private partial def flattenMulExpr (e : Expr) (out : Array Expr := #[]) : Array Expr :=
  match matchPTmMul? e with
  | some (x, y) => flattenMulExpr y (flattenMulExpr x out)
  | none => out.push e

private def rebuildMulExpr (n : Expr) (fs : Array Expr) : MetaM Expr := do
  if fs.isEmpty then
    mkPTmOne n
  else
    let mut acc := fs[0]!
    for i in [1:fs.size] do
      acc ← mkPTmMul acc fs[i]!
    return acc

private def extractDivQuotient (st : EnvState) (eCur eA : Expr) : TacticM (Array Expr) := do
  let mut cands : Array Expr := #[]
  if matchPTmOne? eA then
    return #[eCur]
  if ← isDefEqFast eCur eA then
    return #[← mkPTmOne st.n]
  let fs := flattenMulExpr eCur #[]
  for i in [:fs.size] do
    if ← isDefEqFast fs[i]! eA then
      let rem := (fs.extract 0 i) ++ (fs.extract (i + 1) fs.size)
      cands := cands.push (← rebuildMulExpr st.n rem)
  let vA? := matchPTmNum? eA <|> (if matchPTmTwo? eA then some 2 else none)
  if let some vA := vA? then
    if vA > 0 then
      for i in [:fs.size] do
        let kx? := matchPTmNum? fs[i]! <|> (if matchPTmTwo? fs[i]! then some 2 else none)
        if let some kx := kx? then
          if kx % vA == 0 then
            let q := kx / vA
            let pre := fs.extract 0 i
            let post := fs.extract (i + 1) fs.size
            let rem ← if q == 1 then pure (pre ++ post) else pure (pre ++ #[← mkPTmNum st.n q] ++ post)
            cands := cands.push (← rebuildMulExpr st.n rem)
  return cands

/-- Check if `PowNorm` pattern `patFs` divides `curFs`.
    Returns `(remFs, remTerm, pfSplit)` where `pfSplit : curTerm ≐ patTerm` if `remFs.isEmpty`,
    else `pfSplit : curTerm ≐ remTerm * patTerm`. -/
private partial def dividePowFactors? (st : EnvState)
    (curFs : Array PowFactor) (curTerm : Expr) (patFs : Array PowFactor) :
    TacticM (Option (Array PowFactor × Expr × Expr)) := do
  if patFs.isEmpty then
    return some (curFs, curTerm,
      ← mkAppM ``pt_eq_symm #[← mkAppOptM ``pt_mul_one_right #[some st.n, some st.Γ, some curTerm]])
  let rec splitDirect (cFs : Array PowFactor) (cTerm : Expr) (pIdx : Nat) :
      TacticM (Option (Array PowFactor × Expr × Expr)) := do
    if pIdx >= patFs.size then
      return none
    let target := patFs[pIdx]!
    let tExpr ← factorExpr target
    let isLast := pIdx + 1 == patFs.size
    let subTail := patFs.extract (pIdx + 1) patFs.size
    let subTailTerm ← buildFactorProdTerm st.n subTail
    for i in [:cFs.size] do
      let eqBOpt ← if ← isDefEqFast cFs[i]!.base target.base then
          pure (some (← mkEqReflPTm st.n st.Γ cFs[i]!.base))
        else
          callIpraAlg? st cFs[i]!.base target.base
      let some eqB := eqBOpt | continue
      let (m, rest1, restTerm1, pfPull) ← pullFactorAt st cFs cTerm i
      if let some eqE ← callIpraAlg? st m.exp target.exp then
        let pfMT ← mkAppM ``pt_congr_pw #[eqB, eqE]
        if isLast then
          if rest1.isEmpty then
            return some (#[], ← mkPTmOne st.n, ← mkAppM ``pt_eq_trans #[pfPull, pfMT])
          else
            let pfStep ← mkAppM ``pt_congr_mul #[pfMT, ← mkEqReflPTm st.n st.Γ restTerm1]
            let pfComm ← mkAppOptM ``pt_pull_last #[some st.n, some st.Γ, some tExpr, some restTerm1]
            return some (rest1, restTerm1,
              ← mkAppM ``pt_eq_trans #[pfPull, ← mkAppM ``pt_eq_trans #[pfStep, pfComm]])
        else if !rest1.isEmpty then
          if let some (remFs, remTerm, pfRem) ← splitDirect rest1 restTerm1 (pIdx + 1) then
            let pfStart ← mkAppM ``pt_eq_trans #[pfPull,
              ← mkAppM ``pt_congr_mul #[pfMT, ← mkEqReflPTm st.n st.Γ restTerm1]]
            let pfC ← mkAppM ``pt_congr_mul #[← mkEqReflPTm st.n st.Γ tExpr, pfRem]
            if remFs.isEmpty then
              return some (#[], ← mkPTmOne st.n, ← mkAppM ``pt_eq_trans #[pfStart, pfC])
            else
              let pfHead ← mkAppOptM ``pt_pull_head
                #[some st.n, some st.Γ, some tExpr, some remTerm, some subTailTerm]
              return some (remFs, remTerm,
                ← mkAppM ``pt_eq_trans #[pfStart, ← mkAppM ``pt_eq_trans #[pfC, pfHead]])
      else if let some hLe ← callIpraLe? st false target.exp m.exp then
        let pfB ← mkAppM ``pt_congr_pw #[eqB, ← mkEqReflPTm st.n st.Γ m.exp]
        let pfSplit ← mkAppOptM ``pt_pw_split_of_le
          #[some st.n, some st.Γ, some target.base, some target.exp, some m.exp, some hLe]
        let pfSplitM ← mkAppM ``pt_eq_trans #[pfB, pfSplit]
        let diffExp ← mkAppM ``LeanProofs.IPRA.PTm.monus #[m.exp, target.exp]
        let diffF : PowFactor := { base := target.base, exp := diffExp }
        let diffExpr ← factorExpr diffF
        let nextFs := #[diffF] ++ rest1
        let nextTerm ← if rest1.isEmpty then pure diffExpr else mkPTmMul diffExpr restTerm1
        let pfStart ←
          if rest1.isEmpty then pure (← mkAppM ``pt_eq_trans #[pfPull, pfSplitM])
          else
            let pfC ← mkAppM ``pt_congr_mul #[pfSplitM, ← mkEqReflPTm st.n st.Γ restTerm1]
            let pfP ← mkAppOptM ``pt_mul_push_right #[some st.n, some st.Γ, some tExpr, some diffExpr, some restTerm1]
            pure (← mkAppM ``pt_eq_trans #[pfPull, ← mkAppM ``pt_eq_trans #[pfC, pfP]])
        if isLast then
          let pfComm ← mkAppOptM ``pt_pull_last #[some st.n, some st.Γ, some tExpr, some nextTerm]
          return some (nextFs, nextTerm, ← mkAppM ``pt_eq_trans #[pfStart, pfComm])
        else if let some (remFs, remTerm, pfRem) ← splitDirect nextFs nextTerm (pIdx + 1) then
          let pfC ← mkAppM ``pt_congr_mul #[← mkEqReflPTm st.n st.Γ tExpr, pfRem]
          if remFs.isEmpty then
            return some (#[], ← mkPTmOne st.n, ← mkAppM ``pt_eq_trans #[pfStart, pfC])
          else
            let pfHead ← mkAppOptM ``pt_pull_head
              #[some st.n, some st.Γ, some tExpr, some remTerm, some subTailTerm]
            return some (remFs, remTerm,
              ← mkAppM ``pt_eq_trans #[pfStart, ← mkAppM ``pt_eq_trans #[pfC, pfHead]])
    return none
  splitDirect curFs curTerm 0

private def liftIneqByExp (st : EnvState) (factorComps : Bool) (ineq : NormIneq) (d : Expr) :
    TacticM NormIneq := do
  if matchPTmOne? d then return ineq
  let lhsD ← mkPTmPw ineq.lhs d
  let rhsD ← mkPTmPw ineq.rhs d
  let pfLifted ← mkAppOptM ``pt_pw_le_pw
    #[some st.n, some st.Γ, some d, some ineq.lhs, some ineq.rhs, some ineq.pf]
  let nL ← normalizePowProd st factorComps lhsD
  let nR ← normalizePowProd st factorComps rhsD
  return { pf := pfLifted, lhs := lhsD, rhs := rhsD, nL, nR }

private partial def solveChainAuto (st : EnvState) (lhs rhs : Expr) (maxDepth : Nat := 3) :
    TacticM (Option Expr) := do
  if let some pf ← solveLeDirect st lhs rhs then
    return some pf
  for factorComps in #[false, true] do
    let ineqs ← buildNormIneqs st factorComps
    if ineqs.isEmpty then continue
    let nL0 ← normalizePowProd st factorComps lhs
    let nR0 ← normalizePowProd st factorComps rhs
    let mut rawExtra : Array Expr := #[← mkPTmOne st.n]
    if let .prod _ _ _ rFs := nR0 then
      for f in rFs do rawExtra := rawExtra.push f.exp
    for iq in ineqs do
      if let .prod _ _ _ lFs := iq.nL then
        for f in lFs do rawExtra := rawExtra.push f.exp
      if let .prod _ _ _ rFs := iq.nR then
        for f in rFs do rawExtra := rawExtra.push f.exp
    let mut extraCands : Array Expr := #[]
    for e in rawExtra do
      let mut seen := false
      for u in extraCands do
        if ← isDefEqFast e u then seen := true; break
      if !seen then extraCands := extraCands.push e
    let stepsRef ← IO.mkRef 0
    let rec dfs (depth : Nat) (curTerm : Expr) (curNorm : PowNorm) (visited : Array Expr) :
        TacticM (Option Expr) := do
      let steps ← stepsRef.get
      if steps ≥ 30 then return none
      stepsRef.set (steps + 1)
      if let some pfEnd ← solvePowProdLe st curNorm nR0 then
        return some pfEnd
      if let some pfEnd ← solveLeDirect st curTerm rhs then
        return some pfEnd
      if depth == 0 then return none
      let .prod _ cCur _ fsCur := curNorm | return none
      for iq in ineqs do
        let .prod _ _ _ fsPat := iq.nL | continue
        let mut hasOverlap := false
        for fP in fsPat do
          for fC in fsCur do
            if ← isDefEqFast fP.base fC.base then
              hasOverlap := true; break
          if hasOverlap then break
        if !hasOverlap then continue
        let mut dCands : Array Expr := #[]
        for fP in fsPat do
          for fC in fsCur do
            if ← isDefEqFast fP.base fC.base then
              let qs ← extractDivQuotient st fC.exp fP.exp
              dCands := dCands ++ qs
        let foundQuot := !dCands.isEmpty
        dCands := dCands.push (← mkPTmOne st.n)
        if !foundQuot && fsPat.size == 1 && !extraCands.isEmpty then
          for i in [:Nat.min extraCands.size 4] do
            dCands := dCands.push extraCands[i]!
        let mut uniqD : Array Expr := #[]
        for d in dCands do
          if uniqD.size >= 6 then break
          let mut seen := false
          for u in uniqD do
            if ← isDefEqFast d u then seen := true; break
          if !seen then uniqD := uniqD.push d
        for d in uniqD do
          if (← stepsRef.get) ≥ 30 then return none
          let iqD ← liftIneqByExp st factorComps iq d
          let .prod _ _ pfPat fsPatD := iqD.nL | continue
          let .prod _ cNextR pfNextR _ := iqD.nR | continue
          if let some (remFs, remTerm, pfSplit) ← dividePowFactors? st fsCur cCur fsPatD then
            let pfPatR ← mkAppM ``pt_le_of_norm
              #[← mkAppM ``pt_eq_symm #[pfPat], ← mkAppM ``pt_eq_symm #[pfNextR], iqD.pf]
            let nextRawTerm ← if remFs.isEmpty then pure cNextR else mkPTmMul remTerm cNextR
            let mut already := false
            for v in visited do
              if ← isDefEqFast v nextRawTerm then already := true; break
            if already then continue
            let pfStep ←
              if remFs.isEmpty then
                mkAppM ``pt_le_of_norm #[pfSplit, ← mkEqReflPTm st.n st.Γ cNextR, pfPatR]
              else
                mkAppM ``pt_le_of_norm #[pfSplit, ← mkEqReflPTm st.n st.Γ nextRawTerm,
                  ← mkAppM ``pt_mul_le_mul_left #[remTerm, pfPatR]]
            let nextNorm ← normalizePowProd st factorComps nextRawTerm
            if let some pfTail ← dfs (depth - 1) nextRawTerm nextNorm (visited.push nextRawTerm) then
              return some (← mkAppM ``pt_le_trans #[pfStep, pfTail])
      if let .prod _ cR0 _ fsR0 := nR0 then
        for iq in ineqs do
          let .prod _ _ _ fsR := iq.nR | continue
          let mut hasOverlap := false
          for fP in fsR do
            for fR in fsR0 do
              if ← isDefEqFast fP.base fR.base then
                hasOverlap := true; break
            if hasOverlap then break
          if !hasOverlap then continue
          let mut dCands : Array Expr := #[]
          for fP in fsR do
            for fR in fsR0 do
              if ← isDefEqFast fP.base fR.base then
                let qs ← extractDivQuotient st fR.exp fP.exp
                dCands := dCands ++ qs
          dCands := dCands.push (← mkPTmOne st.n)
          let mut uniqD : Array Expr := #[]
          for d in dCands do
            if uniqD.size >= 6 then break
            let mut seen := false
            for u in uniqD do
              if ← isDefEqFast d u then seen := true; break
            if !seen then uniqD := uniqD.push d
          for d in uniqD do
            if (← stepsRef.get) ≥ 30 then return none
            let iqD ← liftIneqByExp st factorComps iq d
            let .prod _ cPatL pfPatL _ := iqD.nL | continue
            let .prod _ _ pfPatR fsPatR := iqD.nR | continue
            if let some (remFs, remTerm, pfSplitR) ← dividePowFactors? st fsR0 cR0 fsPatR then
              let pfPatLR ← mkAppM ``pt_le_of_norm
                #[← mkAppM ``pt_eq_symm #[pfPatL], ← mkAppM ``pt_eq_symm #[pfPatR], iqD.pf]
              let prevRhsRaw ← if remFs.isEmpty then pure cPatL else mkPTmMul remTerm cPatL
              let pfBack ←
                if remFs.isEmpty then
                  mkAppM ``pt_le_of_norm #[← mkEqReflPTm st.n st.Γ cPatL, pfSplitR, pfPatLR]
                else
                  mkAppM ``pt_le_of_norm #[← mkEqReflPTm st.n st.Γ prevRhsRaw, pfSplitR,
                    ← mkAppM ``pt_mul_le_mul_left #[remTerm, pfPatLR]]
              let prevRhsNorm ← normalizePowProd st factorComps prevRhsRaw
              if let some pfFront ← solvePowProdLe st curNorm prevRhsNorm then
                return some (← mkAppM ``pt_le_trans #[pfFront, pfBack])
      return none
    if let .prod _ cL0 pfL0 _ := nL0 then
      if let some pfBody ← dfs maxDepth cL0 nL0 #[cL0] then
        if let .prod _ _ pfR0 _ := nR0 then
          return some (← mkAppM ``pt_le_of_norm #[pfL0, pfR0, pfBody])
  return none

private def runChainPivots (st : EnvState) (isLt : Bool) (lhs rhs : Expr) (pivots : Array Term) :
    TacticM (Option Expr) := do
  let mut terms : Array Expr := #[lhs]
  for pStx in pivots do
    let pE ← elabTerm pStx (some (← mkAppOptM ``LeanProofs.ConciseIPRA.PTm #[some st.n]))
    terms := terms.push pE
  terms := terms.push rhs
  let solveHop (isLtHop : Bool) (a b : Expr) : TacticM (Option Expr) := do
    if isLtHop then solveLtDirect st a b
    else solveChainAuto st a b
  if !isLt then
    let mut accPf? : Option Expr := none
    for i in [:terms.size - 1] do
      let a := terms[i]!; let b := terms[i + 1]!
      let some pfHop ← solveHop false a b
        | throwError "ipra_pow_chain: could not prove step `{a} ≤ {b}`"
      accPf? ← match accPf? with
        | none => pure (some pfHop)
        | some prev => pure (some (← mkAppM ``pt_le_trans #[prev, pfHop]))
    return accPf?
  else
    let m := terms.size - 1
    for strictIdx in [:m] do
      let mut ok := true
      let mut accPf? : Option Expr := none
      let mut sawStrict := false
      for i in [:m] do
        let a := terms[i]!; let b := terms[i + 1]!
        let useLt := i == strictIdx
        let pfHop? ← solveHop useLt a b
        match pfHop? with
        | none => ok := false; break
        | some pfHop =>
          accPf? ←
            match accPf? with
            | none => pure (some pfHop)
            | some prev =>
              if useLt then pure (some (← mkAppM ``pt_lt_of_le_of_lt #[prev, pfHop]))
              else if sawStrict then pure (some (← mkAppM ``pt_lt_of_lt_of_le #[prev, pfHop]))
              else pure (some (← mkAppM ``pt_le_trans #[prev, pfHop]))
          if useLt then sawStrict := true
      if ok then
        return accPf?
    return none

/-! ### `ipra_pow_lift` Solver -/

private def runPowLiftGoal (st : EnvState) (expStx? : Option Term) (φ : Expr) :
    TacticM Bool := do
  let goal ← getMainGoal
  let some (isLt, lhs, rhs) :=
    (matchLe? φ |>.map fun (a, b) => (false, a, b)) <|>
    (matchLt? φ |>.map fun (a, b) => (true, a, b))
    | return false
  match expStx? with
  | some dStx =>
    let d ← elabTerm dStx (some (← mkAppOptM ``LeanProofs.ConciseIPRA.PTm #[some st.n]))
    let stSave ← saveState
    if isLt then
      let subGoal ← mkPrfTy st.n st.Γ (← mkPTmLt (← mkPTmPw lhs d) (← mkPTmPw rhs d))
      let mvSub ← mkFreshExprSyntheticOpaqueMVar subGoal
      let pfRoot ← mkAppOptM ``pt_lt_of_pw_lt_pw #[some st.n, some st.Γ, some lhs, some rhs, some d, some mvSub]
      goal.assign pfRoot
      replaceMainGoal [mvSub.mvarId!]
      if let some pfAuto ← solveLtDirect st (← mkPTmPw lhs d) (← mkPTmPw rhs d) then
        mvSub.mvarId!.assign pfAuto
        replaceMainGoal []
      return true
    else
      let some hd ← callPosOrAlg st d | do
        restoreState stSave
        throwError "ipra_pow_lift: could not prove `le one {dStx}`"
      let subGoal ← mkPrfTy st.n st.Γ (← mkPTmLe (← mkPTmPw lhs d) (← mkPTmPw rhs d))
      let mvSub ← mkFreshExprSyntheticOpaqueMVar subGoal
      let pfRoot ← mkAppOptM ``pt_le_of_pw_le_pw
        #[some st.n, some st.Γ, some lhs, some rhs, some d, some hd, some mvSub]
      goal.assign pfRoot
      replaceMainGoal [mvSub.mvarId!]
      if let some pfAuto ← solveChainAuto st (← mkPTmPw lhs d) (← mkPTmPw rhs d) then
        mvSub.mvarId!.assign pfAuto
        replaceMainGoal []
      return true
  | none =>
    -- Candidate exponents from goal `lhs`/`rhs` (when comparing lifted hyps) and from harvested hyps
    let mut candExps : Array Expr := #[]
    for (_, hφ) in st.hyps do
      if let some (a, b) := matchLe? hφ then
        if let some (_, d) := matchPw? a then candExps := candExps.push d
        if let some (_, d) := matchPw? b then candExps := candExps.push d
      else if let some (a, b) := matchLt? hφ then
        if let some (_, d) := matchPw? a then candExps := candExps.push d
        if let some (_, d) := matchPw? b then candExps := candExps.push d
    if let some (_, d) := matchPw? lhs then candExps := candExps.push d
    if let some (_, d) := matchPw? rhs then candExps := candExps.push d
    -- First try auto-chain directly (covers forward-lifting `h^d`)
    if !isLt then
      if let some pf ← solveChainAuto st lhs rhs then
        goal.assign pf
        replaceMainGoal []
        return true
    else
      if let some pf ← solveLtDirect st lhs rhs then
        goal.assign pf
        replaceMainGoal []
        return true
    -- Next try root extraction across candidate exponents `d`
    for d in candExps do
      if isLt then
        if let some pfPowLt ← solveLtDirect st (← mkPTmPw lhs d) (← mkPTmPw rhs d) then
          let pf ← mkAppM ``pt_lt_of_pw_lt_pw #[pfPowLt]
          goal.assign pf
          replaceMainGoal []
          return true
      else
        if let some hd ← callPosOrAlg st d then
          if let some pfPow ← solveChainAuto st (← mkPTmPw lhs d) (← mkPTmPw rhs d) then
            let pf ← mkAppM ``pt_le_of_pw_le_pw #[hd, pfPow]
            goal.assign pf
            replaceMainGoal []
            return true
    return false

/-! ## User-Facing Tactic Frontend -/

private def runOptionalUsingDsimp (simpLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) :
    TacticM Unit := do
  if !simpLs.isEmpty then
    withOptions (fun o => o.setBool `linter.unusedSimpArgs false) do
      try
        evalTactic (← `(tactic| dsimp only [$simpLs,*] at *))
      catch _ =>
        try evalTactic (← `(tactic| dsimp only [$simpLs,*])) catch _ => pure ()

private def mkEnvState (w? : Option (TSyntax `ipraWithClause))
    (simpLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) :
    TacticM (MVarId × EnvState × Expr) := do
  let goal ← getMainGoal
  let (n, Γ, φ) ← parsePrfGoal goal
  let (withTerms?, includeCtx, hyps) ← collectHypotheses n Γ w?
  let extraUnfold ← extractUnfoldNames simpLs
  let st : EnvState := {
    n, Γ, includeCtx, withTerms?, simpLs, extraUnfold, hyps, posCache := #[]
  }
  return (goal, st, φ)

/-- `ipra_pow_eq (with [h₁, …] | with [*, h₁, …])? (using [d₁, …])?`:
derive `s ≐ t` (or nested `⋏` conjunctions thereof) modulo semiring associativity/commutativity,
power laws (`pw_mul_bases`, `pw_pow`, `pw_add`, `pw_one`, `pw_zero`, `pw_base_one`),
`two = num 2`, prime factorization of numerals `≤ 4096`, lightweight `*.unit` unfolding,
and `ipra_alg` exponent/base equalities. -/
syntax "ipra_pow_eq" (ipraWithClause)?
  (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

/-- `ipra_pow_le (with [h₁, …] | with [*, h₁, …])? (using [d₁, …])?`:
derive `le s t` or `lt s t` (or nested `⋏` conjunctions thereof) involving powers, products,
and numerals by closed evaluation, dual-pass factor alignment, `pw_le_pw`, `pw_le_pw_exp`,
`le_base_pw`, exponent-gcd regrouping, and normalized additive `ipra_le!` fallback. -/
syntax "ipra_pow_le" (ipraWithClause)?
  (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

/-- `ipra_pow_lift (at d)? (with [h₁, …] | with [*, h₁, …])? (using [d₁, …])?`:
extract roots (`pw a d ≤ pw b d → a ≤ b` when `1 ≤ d`, or `pw a d < pw b d → a < b`) or lift
hypotheses via `pw_le_pw`; if an explicit exponent `d` is given and the lifted power goal
cannot be closed automatically, leaves `le (pw lhs d) (pw rhs d)` (or `lt`) as a subgoal. -/
syntax "ipra_pow_lift" (" at " term)? (ipraWithClause)?
  (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

/-- `ipra_pow_chain ([m₁, m₂, …])? (with [h₁, …] | with [*, h₁, …])? (using [d₁, …])?`:
prove a power-order goal across explicit intermediate pivots `[m₁, …]` or automatically search
multi-hop multiplicative-power chains using exponent lifting and pivot elimination. -/
syntax "ipra_pow_chain" (" [" term,* "]")? (ipraWithClause)?
  (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

elab_rules : tactic
  | `(tactic| ipra_pow_eq $[$w?:ipraWithClause]? $[using [$ls,*]]?) => do
    let simpLs := match ls with | some ls => ls.getElems | none => #[]
    runOptionalUsingDsimp simpLs
    withMainContext do
      let (goal, st, φ) ← mkEnvState w? simpLs
      let some pf ← runPowEqGoal st φ
        | throwError "ipra_pow_eq: could not prove power equality `{φ}`"
      goal.assign pf
      replaceMainGoal []
  | `(tactic| ipra_pow_le $[$w?:ipraWithClause]? $[using [$ls,*]]?) => do
    let simpLs := match ls with | some ls => ls.getElems | none => #[]
    runOptionalUsingDsimp simpLs
    withMainContext do
      let (goal, st, φ) ← mkEnvState w? simpLs
      let some pf ← runPowLeGoal st φ
        | throwError "ipra_pow_le: could not prove power inequality `{φ}`"
      goal.assign pf
      replaceMainGoal []
  | `(tactic| ipra_pow_lift $[at $d?:term]? $[$w?:ipraWithClause]? $[using [$ls,*]]?) => do
    let simpLs := match ls with | some ls => ls.getElems | none => #[]
    runOptionalUsingDsimp simpLs
    withMainContext do
      let (_, st, φ) ← mkEnvState w? simpLs
      let ok ← runPowLiftGoal st d? φ
      unless ok do
        throwError "ipra_pow_lift: could not lift or extract root for `{φ}`"
  | `(tactic| ipra_pow_chain $[[$ps,*]]? $[$w?:ipraWithClause]? $[using [$ls,*]]?) => do
    let simpLs := match ls with | some ls => ls.getElems | none => #[]
    runOptionalUsingDsimp simpLs
    withMainContext do
      let (goal, st, φ) ← mkEnvState w? simpLs
      match ps with
      | some pElems =>
        if let some (lhs, rhs) := matchLe? φ then
          let some pf ← runChainPivots st false lhs rhs pElems.getElems
            | throwError "ipra_pow_chain: explicit chain failed on `{φ}`"
          goal.assign pf
          replaceMainGoal []
        else if let some (lhs, rhs) := matchLt? φ then
          let some pf ← runChainPivots st true lhs rhs pElems.getElems
            | throwError "ipra_pow_chain: explicit chain failed on `{φ}`"
          goal.assign pf
          replaceMainGoal []
        else
          throwError "ipra_pow_chain: expected `le` or `lt` goal, got `{φ}`"
      | none =>
        if let some (φ1, φ2) := matchFmAnd? φ then
          let some p1 ← runPowLeGoal st φ1 <|>
            (match matchLe? φ1 with | some (a, b) => solveChainAuto st a b | none => pure none)
            | throwError "ipra_pow_chain: failed on `{φ1}`"
          let some p2 ← runPowLeGoal st φ2 <|>
            (match matchLe? φ2 with | some (a, b) => solveChainAuto st a b | none => pure none)
            | throwError "ipra_pow_chain: failed on `{φ2}`"
          goal.assign (← mkAppM ``pt_andI #[p1, p2])
          replaceMainGoal []
        else if let some (lhs, rhs) := matchLe? φ then
          let some pf ← solveChainAuto st lhs rhs
            | throwError "ipra_pow_chain: could not find multi-hop power chain for `{φ}`"
          goal.assign pf
          replaceMainGoal []
        else if let some (lhs, rhs) := matchLt? φ then
          let some pf ← solveLtDirect st lhs rhs
            | throwError "ipra_pow_chain: could not prove strict power inequality `{φ}`"
          goal.assign pf
          replaceMainGoal []
        else
          throwError "ipra_pow_chain: expected `le` or `lt` goal, got `{φ}`"

end LeanProofs.IPRA.PowerTactics
