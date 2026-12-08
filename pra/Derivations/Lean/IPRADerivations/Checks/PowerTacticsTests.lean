import IPRADerivations.Foundations.PowerTactics

/-!
# Regression suite for `Foundations/PowerTactics`

Standalone positive and negative regression checks covering all four `ipra_pow_*` tactics:
* `ipra_pow_eq`: multiplicative/power identities (`pw_mul_bases`, `pw_pow`, `pw_add`, `pw_one`,
  `pw_zero`, `pw_base_one`), `two = num 2`, prime-factorized numerals `≤ 4096`, lightweight
  `*.unit` unfolding, `with`/`using` exponent equalities, additive outer fallback, and `⋏`.
* `ipra_pow_le`: closed evaluation (`3^15 ≤ 2^24`, `8 ≤ 20`, `20 * 20 ≤ 2^9`), Pass-1/Pass-2
  mixed symbolic powers (`8 * 2^k ≤ 20 * 2^m`, `16 * 2^k ≤ 2 * 2^(k+3)`, `8^m ≤ 9^m`, `2^60 ≤ 3^40`),
  `pw_le_pw`, `pw_le_pw_exp`, `le_base_pw`, split/combine, positive RHS absorption, and
  additive/strict fallback (`succ (3^k) ≤ 3^(k+1)`, `2^k < 2^(succ k)`, `a < b → a^d < b^d`).
* `ipra_pow_lift`: root extraction for `≤` (`1 ≤ d`) and `<` (auto and explicit `d`, including
  open subgoal generation and forward exponent lifting).
* `ipra_pow_chain`: explicit `[m₁, …]` pivot chains (`≤` and `<`) and automatic multi-hop
  rewriting with exponent lifting and pivot elimination without unused base positivity,
  mirroring `SpreadDecayLogCore`/`Count`/`Bridge`, `SpreadWeightLog*`, `WideCap*`,
  `SelectedLevelRoundedRange`, and `PrimeWindowTowerFinalScale`.
* Negative `fail_if_success` checks verifying soundness (positivity guards, `with` isolation,
  wrong contexts, and non-derivable power bounds).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs true
set_option linter.unusedVariables true

namespace LeanProofs.IPRA.Checks.PowerTacticsTests

open_ipra
open LeanProofs.ConciseIPRA

section Fixtures

private def unit {n : ℕ} (s : PTm n) : PTm n := pw two s
private def customThree {n : ℕ} : PTm n := PTm.num 3
private def customEight {n : ℕ} : PTm n := PTm.num 8

end Fixtures

/-! ## `ipra_pow_eq`: positive checks -/

private example {n : ℕ} {Γ : List (Fm PTm n)} (a b m k d r : PTm n) :
    Γ ⊢[PRAAx] pw (a * b) m ≐ pw a m * pw b m ⋏
      (pw (pw a d) m ≐ pw a (m * d) ⋏
      (pw a (m + k) * pw a r ≐ pw a (r + m + k) ⋏
      (pw a zero ≐ one ⋏ (pw one m ≐ one ⋏ (zero * pw a m ≐ zero))))) := by
  ipra_pow_eq

private example {n : ℕ} {Γ : List (Fm PTm n)} (a k m : PTm n)
    (hm : Γ ⊢[PRAAx] m ≐ k + k) :
    Γ ⊢[PRAAx] pw two (PTm.num 3) ≐ PTm.num 8 ⋏
      (pw (PTm.num 8) a ≐ pw two (PTm.num 3 * a) ⋏
      (pw (PTm.num 20) k ≐ pw two (PTm.num 2 * k) * pw (PTm.num 5) k ⋏
      (PTm.num 4 * pw (unit a) k ≐ pw two (PTm.num 2 + a * k) ⋏
      (pw a m ≐ pw (a * a) k)))) := by
  have _ := hm
  ipra_pow_eq

private example {n : ℕ} {Γ : List (Fm PTm n)} (a b c e e' z : PTm n)
    (he : Γ ⊢[PRAAx] e ≐ e') :
    Γ ⊢[PRAAx] pw (a + b) e ≐ pw (b + a) e' ⋏
      ((pw a (c * two) + z) ≐ (pw (a * a) c + z)) := by
  have _ := he
  refine .andI ?_ ?_
  · ipra_pow_eq with [he]
  · ipra_pow_eq

/-! ## `ipra_pow_le`: closed numerals, Pass 1/Pass 2, and symbolic monotonicity -/

private example {n : ℕ} {Γ : List (Fm PTm n)} (k m : PTm n)
    (hkm : Γ ⊢[PRAAx] le k m) :
    Γ ⊢[PRAAx] le (pw customThree (PTm.num 15)) (pw two (PTm.num 24)) ⋏
      (le customEight (PTm.num 20) ⋏
      (le (PTm.num 20 * PTm.num 20) (pw two (PTm.num 9)) ⋏
      (le (PTm.num 8 * pw two k) (PTm.num 20 * pw two m) ⋏
      le (PTm.num 16 * pw two k) (PTm.num 2 * pw two (k + PTm.num 3))))) := by
  have _ := hkm
  ipra_pow_le using [customThree, customEight]

private example {n : ℕ} {Γ : List (Fm PTm n)} (m : PTm n) :
    Γ ⊢[PRAAx] le (pw (PTm.num 8) m) (pw (PTm.num 20) m) ⋏
      (le (pw two (PTm.num 3 * m)) (pw (PTm.num 3) (two * m)) ⋏
      le (pw two (PTm.num 60)) (pw (PTm.num 3) (PTm.num 40))) := by
  ipra_pow_le

private example {n : ℕ} {Γ : List (Fm PTm n)} (a b c d m k e e1 e2 x y : PTm n)
    (hab : Γ ⊢[PRAAx] le a b) (ha : Γ ⊢[PRAAx] le one a) (hmk : Γ ⊢[PRAAx] le m k)
    (he1 : Γ ⊢[PRAAx] le one e) (hc1 : Γ ⊢[PRAAx] le b c) (hc2 : Γ ⊢[PRAAx] le b d)
    (hee : Γ ⊢[PRAAx] le e (e1 + e2)) (hy : Γ ⊢[PRAAx] le one y) :
    Γ ⊢[PRAAx] le (pw a m) (pw b m) ⋏
      (le (pw a m) (pw a k) ⋏
      (le a (pw a e) ⋏
      (le (pw b e) (pw c e1 * pw d e2) ⋏
      le (pw (unit x) e * y) (pw two (x * e + k) * y * d)))) := by
  have _ := hab; have _ := ha; have _ := hmk; have _ := he1
  have _ := hc1; have _ := hc2; have _ := hee; have _ := hy
  refine .andI (by ipra_pow_le) (.andI (by ipra_pow_le) (.andI (by ipra_pow_le) (.andI ?_ ?_)))
  · ipra_pow_le with [hc1, hc2, ha, hab, hee]
  · -- Note `d` also needs positivity for `pw (unit x) e * y ≤ ... * d`
    have hd : Γ ⊢[PRAAx] le one d := le_trans (le_trans ha hab) hc2
    ipra_pow_le

private example {n : ℕ} {Γ : List (Fm PTm n)} (a b c1 e1 e2 e : PTm n)
    (h1 : Γ ⊢[PRAAx] le a c1) (h2 : Γ ⊢[PRAAx] le b c1)
    (hc : Γ ⊢[PRAAx] le one c1) (he : Γ ⊢[PRAAx] le (e1 + e2) e) :
    Γ ⊢[PRAAx] le (pw a e1 * pw b e2) (pw c1 e) ⋏
      (le (succ (pw (PTm.num 3) e)) (pw (PTm.num 3) (succ e)) ⋏
      (le (pw two (a + b) + one) (pw two (a + b + one)) ⋏
      lt (pw two e) (pw two (succ e)))) := by
  have _ := h1; have _ := h2; have _ := hc; have _ := he
  ipra_pow_le

private example {n : ℕ} {Γ : List (Fm PTm n)} (a b d : PTm n)
    (hlt : Γ ⊢[PRAAx] lt a b) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] lt (pw a d) (pw b d) := by
  have _ := hlt; have _ := hd
  ipra_pow_le

/-! ## `ipra_pow_lift`: root extraction and forward lifting -/

private example {n : ℕ} {Γ : List (Fm PTm n)} (a b d : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) (hpw : Γ ⊢[PRAAx] le (pw a d) (pw b d)) :
    Γ ⊢[PRAAx] le a b ⋏ le a b := by
  have _ := hd; have hloc := hpw
  refine .andI ?_ ?_
  · ipra_pow_lift
  · ipra_pow_lift at d with [hd]
    exact hloc

private example {n : ℕ} {Γ : List (Fm PTm n)} (a b d : PTm n)
    (hpw : Γ ⊢[PRAAx] lt (pw a d) (pw b d)) :
    Γ ⊢[PRAAx] lt a b := by
  have _ := hpw
  ipra_pow_lift

/-! ## `ipra_pow_chain`: explicit pivots & multi-hop pivot elimination -/

private example {n : ℕ} {Γ : List (Fm PTm n)} (a b c d : PTm n)
    (hab : Γ ⊢[PRAAx] le a b) (hbc : Γ ⊢[PRAAx] le b c) (hcd : Γ ⊢[PRAAx] le c d)
    (hlt : Γ ⊢[PRAAx] lt b c) :
    Γ ⊢[PRAAx] le a d ⋏ lt a d := by
  have _ := hab; have _ := hbc; have _ := hcd; have _ := hlt
  refine .andI ?_ ?_
  · ipra_pow_chain [b, c] with [hab, hbc, hcd]
  · ipra_pow_chain [b, c] with [hab, hlt, hcd]

-- Exact mirror of `SpreadDecayLogBridge.log_enough_of_base_three` (no positivity on `u`!)
private example {n : ℕ} {Γ : List (Fm PTm n)} (a k m u v : PTm n)
    (huv : Γ ⊢[PRAAx] le (pw two (PTm.num 8)) (pw u m))
    (hvw : Γ ⊢[PRAAx] le (pw u (m * k)) (pw v (PTm.num 15 * a))) :
    Γ ⊢[PRAAx] le (pw (PTm.num 3) (PTm.num 5 * k)) (pw v (PTm.num 15 * a)) := by
  have _ := huv; have _ := hvw
  ipra_pow_chain [pw two (PTm.num 8 * k), pw u (m * k)]

-- Automatic multi-hop chain eliminating intermediate pivot `u` (no `le one u`!)
private example {n : ℕ} {Γ : List (Fm PTm n)} (a b c m k u v : PTm n)
    (h1 : Γ ⊢[PRAAx] le (pw a b) u)
    (h2 : Γ ⊢[PRAAx] le (pw u k) (pw v m)) :
    Γ ⊢[PRAAx] le (pw a (b * k * c)) (pw v (m * c)) := by
  have _ := h1; have _ := h2
  ipra_pow_chain with [h1, h2]

/-! ## Negative checks (`fail_if_success`) -/

private example {n : ℕ} {Γ : List (Fm PTm n)} (a b m k d : PTm n)
    (hWrongCtx : ((zero : PTm n) ≐ zero) :: Γ ⊢[PRAAx] le a b)
    (hab : Γ ⊢[PRAAx] le a b) (hmk : Γ ⊢[PRAAx] le m k)
    (hpw : Γ ⊢[PRAAx] le (pw a d) (pw b d)) :
    Γ ⊢[PRAAx] le a b ⋏ le m k := by
  let _ := hWrongCtx
  let _ := hpw
  fail_if_success (have _ : Γ ⊢[PRAAx] pw a m ≐ pw b m := by ipra_pow_eq)
  fail_if_success (have _ : Γ ⊢[PRAAx] le (pw a m) (pw a k) := by ipra_pow_le) -- missing `1 ≤ a`
  fail_if_success (have _ : Γ ⊢[PRAAx] le (pw a m) (pw b m) := by ipra_pow_le with [])
  fail_if_success (have _ : Γ ⊢[PRAAx] le a b := by ipra_pow_le with [hWrongCtx])
  fail_if_success (have _ : Γ ⊢[PRAAx] le a b := by ipra_pow_lift at d with [hpw]) -- missing `1 ≤ d`
  exact .andI hab hmk

end LeanProofs.IPRA.Checks.PowerTacticsTests
