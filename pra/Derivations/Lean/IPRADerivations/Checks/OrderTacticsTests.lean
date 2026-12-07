import IPRADerivations.Core.OrderTactics

/-!
# Regression suite for `Core/OrderTactics`

Standalone positive and negative regression checks covering:
* `ipra_pos`: `le one t`, `le (succ zero) t`, `lt zero t`, `t ≐ succ (pred t)`,
  `neg (t ≐ zero)`, `neg (ZT.eq (ZT.ofNat t) (ZT.natLit 0))`, `O(1)` large numerals
  (`PTm.num 8503056`), nested products, sums, powers, `ap2 factF`, `isqrt (succ _)`,
  `monus` from `lt`, factor extraction from `le one (a * b)`, `le`/`eq` propagation,
  `let`/wrapper unfolding (`using [...]`), hints (`[h]` / `with [h]`), and `refine` mvars;
* `ipra_le!`: reflexivity and ring reassociation, `le_add_right` chains, large numerals,
  transitivity, linear combinations with numeral and term multipliers, scaling `a ≤ c * a`
  from `1 ≤ c`, product and cube monotonicity (`pw_le_pw`, `pw_le_pw_exp`), equality
  transport, denominator clearing (`3 * a ≤ 3 * b → a ≤ b`), mixed `zle → le`, `lt` goals,
  and `using [...]`;
* `ipra_zle!`: `zle` reflexivity/transitivity, `zsl`/`sl`/`ZT.toZ_eq`/`natEq` combinations,
  squares `nn_zsq`, halving (`denom = 2`: `-A ≤ a`, `a ≤ A` → `0 ≤ A`), `denom = 3`,
  and `using [...]`;
* Negative `fail_if_success` checks on unprovable goals and invalid hints.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs true
set_option linter.unusedVariables true

namespace LeanProofs.IPRA.Checks.OrderTacticsTests

open_ipra

section Helpers

private def testUnit {n : ℕ} (s : PTm n) : PTm n := pw two s

private def testShiftInt {n : ℕ} (u : ZT n) : ZT n := u + ZT.natLit 1

private theorem pos_hint_helper {n : ℕ} {Γ : List (Fm PTm n)} (x : PTm n) :
    Γ ⊢[PRAAx] le one (testUnit x) := by
  ipra_pos using [testUnit]

end Helpers

/-! ## `ipra_pos`: positive checks -/

private example {n : ℕ} {Γ : List (Fm PTm n)} (a b x y z m c : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hc : Γ ⊢[PRAAx] c ≐ succ (pred c)) :
    Γ ⊢[PRAAx] le one (one : PTm n) ⋏
      (le (succ zero) (two : PTm n) ⋏
      (lt zero (PTm.num 8503056 : PTm n) ⋏
      (le one (a + succ a) ⋏
      (le one (b * succ a * pw (two + c) m * ap2 factF x y * isqrt (succ z)))))) := by
  have _ := hc
  refine .andI (by ipra_pos) (.andI (by ipra_pos) (.andI (by ipra_pos) (.andI (by ipra_pos) ?_)))
  ipra_pos

private example {n : ℕ} {Γ : List (Fm PTm n)} (a b : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] lt a b) :
    Γ ⊢[PRAAx] (PTm.num 8503056 ≐ succ (pred (PTm.num 8503056))) ⋏
      (neg ((two * a) ≐ zero) ⋏
      (neg (ZT.eq (ZT.ofNat (monus b a)) (ZT.natLit 0)))) := by
  refine .andI ?_ (.andI ?_ ?_)
  · ipra_pos
  · ipra_pos
  · ipra_pos

private example {n : ℕ} {Γ : List (Fm PTm n)} (a b c d : PTm n)
    (hProd : Γ ⊢[PRAAx] le one (a * b))
    (hA : Γ ⊢[PRAAx] le (PTm.num 512) a)
    (hBC : Γ ⊢[PRAAx] le b c)
    (hCD : Γ ⊢[PRAAx] c ≐ d) :
    Γ ⊢[PRAAx] le one a ⋏ le one d := by
  have _ := hA
  refine .andI ?_ ?_
  · ipra_pos
  · ipra_pos

private example {n : ℕ} {Γ : List (Fm PTm n)} (a b x : PTm n)
    (hneg : Γ ⊢[PRAAx] neg (a ≐ zero)) (heq : Γ ⊢[PRAAx] b ≐ succ x) :
    Γ ⊢[PRAAx] le one (a * b * testUnit x) := by
  have _ := hneg; have _ := heq
  let w := a * b
  show Γ ⊢[PRAAx] le one (w * testUnit x)
  ipra_pos with [pos_hint_helper x] using [w]

private example {n : ℕ} {Γ : List (Fm PTm n)} (x : PTm n) :
    Γ ⊢[PRAAx] le one (testUnit x) := by
  ipra_pos [pos_hint_helper x]

/-! ## `ipra_le!`: positive checks -/

private example {n : ℕ} {Γ : List (Fm PTm n)} (a b c : PTm n) :
    Γ ⊢[PRAAx] le (a * b) (b * a) ⋏
      (le (a + b) (succ (c + a + b)) ⋏
      le (PTm.num 4 : PTm n) (PTm.num 8503056)) := by
  refine .andI (by ipra_le!) (.andI (by ipra_le!) (by ipra_le!))

private example {n : ℕ} {Γ : List (Fm PTm n)} (a b c d e : PTm n)
    (h1 : Γ ⊢[PRAAx] le a b) (h2 : Γ ⊢[PRAAx] le b c)
    (h3 : Γ ⊢[PRAAx] le c d) (h4 : Γ ⊢[PRAAx] le d e) :
    Γ ⊢[PRAAx] le a e := by
  ipra_le!

private example {n : ℕ} {Γ : List (Fm PTm n)} (a b c d k : PTm n)
    (h1 : Γ ⊢[PRAAx] le a b) (h2 : Γ ⊢[PRAAx] le c d) :
    Γ ⊢[PRAAx] le (PTm.num 3 * a + k * c + two) (PTm.num 3 * b + k * d + PTm.num 5) := by
  ipra_le!

private example {n : ℕ} {Γ : List (Fm PTm n)} (a c : PTm n) (hc : Γ ⊢[PRAAx] le one c) :
    Γ ⊢[PRAAx] le a (c * a) := by
  ipra_le!

private example {n : ℕ} {Γ : List (Fm PTm n)} (a b c d m k : PTm n)
    (hab : Γ ⊢[PRAAx] le a b) (hcd : Γ ⊢[PRAAx] le c d)
    (hpos : Γ ⊢[PRAAx] le one c) (hmk : Γ ⊢[PRAAx] le m k) :
    Γ ⊢[PRAAx] le (a * c) (b * d) ⋏
      (le (a * a * a) (b * b * b) ⋏
      (le (pw a m) (pw b m) ⋏ le (pw c m) (pw c k))) := by
  refine .andI (by ipra_le! with [hab, hcd]) (.andI ?_ (.andI ?_ ?_))
  · ipra_le! with [hab]
  · ipra_le! with [hab]
  · ipra_le! with [hpos, hmk]

private example {n : ℕ} {Γ : List (Fm PTm n)} (a b c : PTm n)
    (h1 : Γ ⊢[PRAAx] le a b) (heq : Γ ⊢[PRAAx] b ≐ c)
    (hmul : Γ ⊢[PRAAx] le (PTm.num 3 * a) (PTm.num 3 * c)) :
    Γ ⊢[PRAAx] le a c ⋏ le a c := by
  refine .andI ?_ ?_
  · ipra_le! with [h1, heq]
  · ipra_le! with [hmul]

private example {n : ℕ} {Γ : List (Fm PTm n)} (a b c : PTm n) (u v : ZT n)
    (hz : Γ ⊢[PRAAx] zle u v) (hl : Γ ⊢[PRAAx] lt a b) (hle : Γ ⊢[PRAAx] le b c) :
    Γ ⊢[PRAAx] le (a + u.pos + v.neg) (b + v.pos + u.neg) ⋏ lt a c := by
  refine .andI ?_ ?_
  · ipra_le! with [hl, hz]
  · ipra_le! with [hl, hle]

/-! ## `ipra_zle!`: positive checks -/

private example {n : ℕ} {Γ : List (Fm PTm n)} (u v w : ZT n) (a b : PTm n)
    (h1 : Γ ⊢[PRAAx] zle u v) (h2 : Γ ⊢[PRAAx] zle v w)
    (hl : Γ ⊢[PRAAx] le a b) (he : Γ ⊢[PRAAx] ZT.eq w (testShiftInt u)) :
    Γ ⊢[PRAAx] zle u u ⋏
      (zle u w ⋏
      (zle (ZT.natLit 2 * u + ZT.ofNat a) (ZT.natLit 2 * testShiftInt u + ZT.ofNat b)) ⋏
      zle (ZT.natLit 0) (ZT.sq u)) := by
  refine .andI (by ipra_zle!) (.andI ?_ (.andI ?_ ?_))
  · ipra_zle! with [h1, h2]
  · ipra_zle! with [h1, h2, hl, he] using [testShiftInt]
  · ipra_zle!

private example {n : ℕ} {Γ : List (Fm PTm n)} (a A u v : ZT n)
    (h1 : Γ ⊢[PRAAx] zle (-A) a) (h2 : Γ ⊢[PRAAx] zle a A)
    (h3 : Γ ⊢[PRAAx] zle (ZT.natLit 3 * u) (ZT.natLit 3 * v)) :
    Γ ⊢[PRAAx] zle (ZT.natLit 0) A ⋏ zle u v := by
  refine .andI ?_ ?_
  · ipra_zle! with [h1, h2]
  · ipra_zle! with [h3]

/-! ## Negative checks (`fail_if_success`) -/

private example {n : ℕ} {Γ : List (Fm PTm n)} (a b : PTm n) (u v : ZT n)
    (hWrongCtx : ((zero : PTm n) ≐ zero) :: Γ ⊢[PRAAx] le one a)
    (h : Γ ⊢[PRAAx] le a b) (hz : Γ ⊢[PRAAx] zle u v) :
    Γ ⊢[PRAAx] le a b ⋏ zle u v := by
  let _ := hWrongCtx
  fail_if_success (have _ : Γ ⊢[PRAAx] le one (zero : PTm n) := by ipra_pos)
  fail_if_success (have _ : Γ ⊢[PRAAx] le one a := by ipra_pos)
  fail_if_success (have _ : Γ ⊢[PRAAx] le one a := by ipra_pos [hWrongCtx])
  fail_if_success (have _ : Γ ⊢[PRAAx] le b a := by ipra_le!)
  fail_if_success (have _ : Γ ⊢[PRAAx] le (PTm.num 5) (PTm.num 4 : PTm n) := by ipra_le!)
  fail_if_success (have _ : Γ ⊢[PRAAx] zle v u := by ipra_zle!)
  fail_if_success (have _ : Γ ⊢[PRAAx] le a b := by ipra_le! with [hWrongCtx])
  exact .andI h hz

end LeanProofs.IPRA.Checks.OrderTacticsTests
