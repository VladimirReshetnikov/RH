import IPRADerivations.Core.Gcd
import IPRADerivations.Core.Parity

/-!
# Basic lemmas used throughout

Small facts about positivity, the order, truncated subtraction, the equality test, the signum and powers that
many modules need. They used to be restated, under various names, in each module that needed them; they are
proved once here, in the namespace `LeanProofs.IPRA.Common`, and the module-local names are aliases.

* semiring: `mul_one_right`, `mul_one_right'`, `two_mul_succ`;
* positivity (`a = succ (pred a)`, equivalently `1 ≤ a`): `succ_pos`, `pos_of_succ`, `pos_of_one_le`, `one_le_of_pos`,
  `one_le_succ`, `pos_mul`, `pos_of_two_le`;
* order: `le_of_eq_zero`, `succ_le_succ`, `le_of_lt_succ`, `lt_succ_of_le`, `ne_of_lt`, `pred_lt`, `add_le_add`,
  `mul_le_mul`, cancellation `mul_cancel_le`, `mul_cancel_eq`, `two_mul_cancel`, and `le_of_sq_le`, `eq_of_sq_eq`, `lt_of_sq_lt`;
* truncated subtraction: `monus_le_self`, `monus_of_eq`, `monus_succ_of_le`, `monus_monus_of_le`, `monus_scale`,
  `add_eq_zero_left`, `add_eq_zero_right`, `monus_one_of_zero`, absolute difference `ad` and its square `ad_sq`;
* `Foundations.NaturalDistance` supplies the scalar bounds, triangle inequality, translation
  and scaling laws for `ad`. The sum estimates are in `Foundations/NaturalDistance`.
* congruences: `congrPairT`, `congrEqb`, `congrSg`;
* the equality test and the signum: `eqb_zero_or_one`, `eqb_le_one`, `eq_of_eqb`, `sg_le_one`,
  `sg_zero_or_one`, `sg_of_one_le`;
* `pw_one`, `pw_two` and `pw_double` evaluate powers. Divisibility is monotone
  in the base (`pw_dvd_of_dvd`) and the exponent (`pw_dvd_of_le`).
* numerals: `one_pos`, `two_pos`, `one_le_two`; positivity with the term explicit: `pos_of_one_le'`,
  `one_le_mul`, `one_le_two_mul`;
* strict differences: `monus_succ_of_lt`, `one_le_monus_of_lt`, `monus_succ_lt`, and `le_add_monus`.
-/

namespace LeanProofs.IPRA.Common

open LeanProofs.ConciseIPRA LeanProofs.IPRA
open Syn
open scoped Fm
open ConciseIPRA.PTm (zero succ)
open LeanProofs.IPRA.PTm (monus pred)
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Semiring -/

theorem mul_one_right (a : PTm n) : Γ ⊢[PRAAx] a * one ≐ a := by ipra_ring

theorem mul_one_right' (a : PTm n) : Γ ⊢[PRAAx] a ≐ a * one := by ipra_ring

theorem two_mul_succ (a : PTm n) : Γ ⊢[PRAAx] two * succ a ≐ succ (succ (two * a)) := by ipra_ring

/-! ## Positivity -/

theorem succ_pos (a : PTm n) : Γ ⊢[PRAAx] succ a ≐ succ (pred (succ a)) := congrSucc (pred_succ _).eqSymm

theorem pos_of_succ {a c : PTm n} (h : Γ ⊢[PRAAx] a ≐ succ c) : Γ ⊢[PRAAx] a ≐ succ (pred a) :=
  h.eqTrans (congrSucc ((congrPred h).eqTrans (pred_succ c)).eqSymm)

theorem pos_of_one_le {a : PTm n} (h : Γ ⊢[PRAAx] le one a) : Γ ⊢[PRAAx] a ≐ succ (pred a) :=
  pos_of_succ ((eq_add_of_le h).eqTrans (succ_add _ _))

theorem one_le_succ (a : PTm n) : Γ ⊢[PRAAx] le one (succ a) := Order.lt_succ_of_le (zero_le a)

theorem one_le_of_pos {a : PTm n} (h : Γ ⊢[PRAAx] a ≐ succ (pred a)) : Γ ⊢[PRAAx] le one a :=
  Order.zero_lt_of_eq_succ h

theorem pos_mul {a b : PTm n} (ha : Γ ⊢[PRAAx] a ≐ succ (pred a)) (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) :
    Γ ⊢[PRAAx] a * b ≐ succ (pred (a * b)) :=
  pos_of_succ (c := pred a * succ (pred b) + pred b) ((congrMul ha hb).eqTrans (by ipra_ring))

theorem pos_of_two_le {a : PTm n} (h : Γ ⊢[PRAAx] le two a) : Γ ⊢[PRAAx] a ≐ succ (pred a) :=
  pos_of_succ ((eq_add_of_le h).eqTrans (succ_add _ _))

/-- Powers preserve positivity of the base. -/
theorem pos_pw {a : PTm n} (ha : Γ ⊢[PRAAx] a ≐ succ (pred a)) (m : PTm n) :
    Γ ⊢[PRAAx] pw a m ≐ succ (pred (pw a m)) :=
  pos_of_one_le (pw_one_le (one_le_of_pos ha) m)

/-- Shift a proof that a natural term is positive to a context with one new variable. -/
theorem pos_shift {a : PTm n} (h : Γ ⊢[PRAAx] a ≐ succ (pred a)) :
    Γ.map Fm.shift ⊢[PRAAx] Syn.shift a ≐ succ (pred (Syn.shift a)) := by
  simpa [Fm.shift, Syn.shift] using h.shift

/-! ## Order -/

theorem le_of_eq_zero {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ zero) : Γ ⊢[PRAAx] le a b :=
  le_congr h.eqSymm (.eqRefl _) (zero_le _)

theorem succ_le_succ {a b : PTm n} (h : Γ ⊢[PRAAx] le a b) : Γ ⊢[PRAAx] le (succ a) (succ b) :=
  Order.succ_le_succ h

theorem le_of_lt_succ {a b : PTm n} (h : Γ ⊢[PRAAx] lt a (succ b)) : Γ ⊢[PRAAx] le a b :=
  Order.le_of_lt_succ h

theorem lt_succ_of_le {a b : PTm n} (h : Γ ⊢[PRAAx] le a b) : Γ ⊢[PRAAx] lt a (succ b) :=
  Order.lt_succ_of_le h

theorem ne_of_lt {a b : PTm n} (h : Γ ⊢[PRAAx] lt a b) : Γ ⊢[PRAAx] neg (a ≐ b) :=
  .impI (lt_irrefl _ _ (lt_congr Prf.hyp0 (.eqRefl _) h.wk))

theorem pred_lt {a : PTm n} (h : Γ ⊢[PRAAx] a ≐ succ (pred a)) : Γ ⊢[PRAAx] lt (pred a) a :=
  le_congr (.eqRefl _) h.eqSymm (le_refl _)

theorem add_le_add {a b c d : PTm n} (h₁ : Γ ⊢[PRAAx] le a b) (h₂ : Γ ⊢[PRAAx] le c d) :
    Γ ⊢[PRAAx] le (a + c) (b + d) :=
  le_trans (add_le_add_right c h₁) (le_congr (add_comm c b) (add_comm d b) (add_le_add_right b h₂))

theorem mul_le_mul {a b c d : PTm n} (h₁ : Γ ⊢[PRAAx] le a b) (h₂ : Γ ⊢[PRAAx] le c d) :
    Γ ⊢[PRAAx] le (a * c) (b * d) :=
  le_trans (mul_le_mul_right c h₁) (le_congr (mul_comm c b) (mul_comm d b) (mul_le_mul_right b h₂))

/-- Cancellation of a positive factor in `≤`. -/
theorem mul_cancel_le {c a b : PTm n} (hc : Γ ⊢[PRAAx] le one c) (h : Γ ⊢[PRAAx] le (c * a) (c * b)) :
    Γ ⊢[PRAAx] le a b :=
  mul_le_cancel_at (pos_of_one_le hc) h

/-- Cancellation of a positive factor in an equation. -/
theorem mul_cancel_eq {c a b : PTm n} (hc : Γ ⊢[PRAAx] c ≐ succ (pred c)) (h : Γ ⊢[PRAAx] c * a ≐ c * b) :
    Γ ⊢[PRAAx] a ≐ b :=
  mul_eq_cancel_at hc h

theorem two_mul_cancel {a b : PTm n} (h : Γ ⊢[PRAAx] two * a ≐ two * b) : Γ ⊢[PRAAx] a ≐ b :=
  mul_cancel_eq (succ_pos _) h

/-- Strict order on natural terms is preserved by squaring. -/
theorem sq_lt_sq {a b : PTm n} (h : Γ ⊢[PRAAx] lt a b) :
    Γ ⊢[PRAAx] lt (a * a) (b * b) :=
  lt_of_le_of_lt (mul_le_mul_left a (le_of_lt h))
    (Order.mul_lt_mul_right (lt_of_le_of_lt (zero_le a) h) h)

theorem le_of_sq_le {a b : PTm n} (h : Γ ⊢[PRAAx] le (a * a) (b * b)) : Γ ⊢[PRAAx] le a b :=
  .orE (lt_or_le b a) (le_lt_absurd _ h.wk (sq_lt_sq Prf.hyp0)) Prf.hyp0

/-- Natural terms with equal squares are equal. -/
theorem eq_of_sq_eq {a b : PTm n} (h : Γ ⊢[PRAAx] a * a ≐ b * b) : Γ ⊢[PRAAx] a ≐ b :=
  le_antisymm (le_of_sq_le (le_congr (.eqRefl _) h (le_refl _)))
    (le_of_sq_le (le_congr (.eqRefl _) h.eqSymm (le_refl _)))

theorem lt_of_sq_lt {a b : PTm n} (h : Γ ⊢[PRAAx] lt (a * a) (b * b)) : Γ ⊢[PRAAx] lt a b :=
  .orE (lt_or_le a b) Prf.hyp0 (le_lt_absurd _ (sq_le_sq Prf.hyp0) h.wk)

/-! ## Truncated subtraction -/

theorem monus_le_self (a b : PTm n) : Γ ⊢[PRAAx] le (monus a b) a := by
  refine .orE (lt_or_le a b) ?_ ?_
  · exact le_congr (le_of_lt Prf.hyp0 : (lt a b :: Γ) ⊢[PRAAx] monus a b ≐ zero).eqSymm (.eqRefl _) (zero_le _)
  · exact le_of_eq_add (d := b) ((eq_add_of_le Prf.hyp0).eqTrans (add_comm _ _))

theorem monus_of_eq {a b d : PTm n} (h : Γ ⊢[PRAAx] a ≐ b + d) : Γ ⊢[PRAAx] monus a b ≐ d :=
  (congrMonus h (.eqRefl _)).eqTrans ((congrMonus (add_comm _ _) (.eqRefl _)).eqTrans (add_monus _ _))

theorem monus_succ_of_le {a b : PTm n} (h : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] monus (succ b) a ≐ succ (monus b a) :=
  (congrMonus ((congrSucc (eq_add_of_le h)).eqTrans (add_succ a _).eqSymm) (.eqRefl a)).eqTrans (add_monus' _ a)

theorem monus_monus_of_le {a b : PTm n} (h : Γ ⊢[PRAAx] le a b) : Γ ⊢[PRAAx] monus b (monus b a) ≐ a :=
  (congrMonus ((eq_add_of_le h).eqTrans (add_comm _ _)) (.eqRefl _)).eqTrans (add_monus' a (monus b a))

theorem add_eq_zero_left {a b : PTm n} (h : Γ ⊢[PRAAx] a + b ≐ zero) : Γ ⊢[PRAAx] a ≐ zero :=
  LeanProofs.IPRA.add_eq_zero_left h

theorem add_eq_zero_right {a b : PTm n} (h : Γ ⊢[PRAAx] a + b ≐ zero) : Γ ⊢[PRAAx] b ≐ zero :=
  LeanProofs.IPRA.add_eq_zero_right h

theorem monus_one_of_zero {a : PTm n} (h : Γ ⊢[PRAAx] a ≐ zero) : Γ ⊢[PRAAx] monus one a ≐ one :=
  (congrMonus (.eqRefl _) h).eqTrans (monus_zero _)

/-! ## Congruences -/

theorem congrPairT {a a' b b' : PTm n} (ha : Γ ⊢[PRAAx] a ≐ a') (hb : Γ ⊢[PRAAx] b ≐ b') :
    Γ ⊢[PRAAx] pairT a b ≐ pairT a' b' :=
  LeanProofs.IPRA.congrPairT ha hb

theorem congrEqb {a a' b b' : PTm n} (ha : Γ ⊢[PRAAx] a ≐ a') (hb : Γ ⊢[PRAAx] b ≐ b') :
    Γ ⊢[PRAAx] eqb a b ≐ eqb a' b' :=
  congrMonus (.eqRefl _) (congrAdd (congrMonus ha hb) (congrMonus hb ha))

theorem congrSg {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) : Γ ⊢[PRAAx] sg a ≐ sg b :=
  congrMonus (.eqRefl _) (congrMonus (.eqRefl _) h)

/-! ## The equality test and the signum -/

theorem eqb_zero_or_one (a b : PTm n) : Γ ⊢[PRAAx] (eqb a b ≐ zero) ⋎ (eqb a b ≐ one) :=
  .orE (eq_or_ne a b) (.orI₂ (eqb_of_eq Prf.hyp0)) (.orI₁ (eqb_of_ne Prf.hyp0))

theorem eq_of_eqb_ne {a b : PTm n} (h : Γ ⊢[PRAAx] neg (eqb a b ≐ zero)) : Γ ⊢[PRAAx] a ≐ b := by
  refine .orE (eq_or_ne a b) Prf.hyp0 ?_
  exact .botE _ (.impE h.wk (eqb_of_ne Prf.hyp0))

theorem ne_of_eqb_zero {a b : PTm n} (h : Γ ⊢[PRAAx] eqb a b ≐ zero) : Γ ⊢[PRAAx] neg (a ≐ b) :=
  .impI (succ_ne_zero' _ (a := zero) ((eqb_of_eq Prf.hyp0).eqSymm.eqTrans h.wk))

theorem eqb_le_one (a b : PTm n) : Γ ⊢[PRAAx] le (eqb a b) one := monus_le_self _ _

theorem eq_of_eqb {a b : PTm n} (h : Γ ⊢[PRAAx] eqb a b ≐ one) : Γ ⊢[PRAAx] a ≐ b :=
  .orE (eq_or_ne a b) Prf.hyp0 (succ_ne_zero' _ (h.wk.eqSymm.eqTrans (eqb_of_ne Prf.hyp0)))

/-- The equality bit and its complement add up to one. -/
theorem eqb_compl_add (a b : PTm n) : Γ ⊢[PRAAx] monus one (eqb a b) + eqb a b ≐ one :=
  ((eq_add_of_le (eqb_le_one a b)).eqTrans (add_comm _ _)).eqSymm

theorem eq_of_eqb_compl_zero {a b : PTm n} (h : Γ ⊢[PRAAx] monus one (eqb a b) ≐ zero) :
    Γ ⊢[PRAAx] a ≐ b :=
  eq_of_eqb (((congrAdd h (.eqRefl _)).eqTrans (zero_add _)).eqSymm.eqTrans (eqb_compl_add a b))

theorem eqb_compl_zero_of_eq {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] monus one (eqb a b) ≐ zero :=
  (congrMonus (.eqRefl _) (eqb_of_eq h)).eqTrans (monus_self _)

theorem eqb_compl_one_of_ne {a b : PTm n} (h : Γ ⊢[PRAAx] neg (a ≐ b)) :
    Γ ⊢[PRAAx] monus one (eqb a b) ≐ one :=
  (congrMonus (.eqRefl _) (eqb_of_ne h)).eqTrans (monus_zero _)

theorem sg_le_one (a : PTm n) : Γ ⊢[PRAAx] le (sg a) one := monus_le_self _ _

theorem sg_zero_or_one (a : PTm n) : Γ ⊢[PRAAx] (sg a ≐ zero) ⋎ (sg a ≐ one) :=
  .orE (zero_or_succ a) (.orI₁ ((congrSg Prf.hyp0).eqTrans sg_zero))
    (.orI₂ ((congrSg Prf.hyp0).eqTrans (sg_succ _)))

/-- A zero-or-one value is unchanged by squaring. -/
theorem mul_self_eq_of_zero_or_one {a : PTm n} (h : Γ ⊢[PRAAx] (a ≐ zero) ⋎ (a ≐ one)) :
    Γ ⊢[PRAAx] a * a ≐ a :=
  .orE h
    ((congrMul Prf.hyp0 (.eqRefl _)).eqTrans ((zero_mul _).eqTrans Prf.hyp0.eqSymm))
    ((congrMul Prf.hyp0 (.eqRefl _)).eqTrans (one_mul _))

theorem sg_of_one_le {a : PTm n} (h : Γ ⊢[PRAAx] le one a) : Γ ⊢[PRAAx] sg a ≐ one :=
  (congrMonus (.eqRefl _) h).eqTrans (monus_zero _)

/-! ## Powers -/

theorem pw_one (a : PTm n) : Γ ⊢[PRAAx] pw a one ≐ a :=
  (pw_succ a zero).eqTrans ((congrMul (pw_zero a) (.eqRefl a)).eqTrans (one_mul a))

theorem pw_two (a : PTm n) : Γ ⊢[PRAAx] pw a two ≐ a * a :=
  (pw_succ a one).eqTrans (congrMul (pw_one a) (.eqRefl _))

theorem pw_double (a k : PTm n) : Γ ⊢[PRAAx] pw a (two * k) ≐ pw a k * pw a k :=
  (congrAp2 powF (by ipra_ring) (.eqRefl a)).eqTrans (pw_add a k k)

/-- A positive power is strictly increasing in its base. -/
theorem pw_lt_pw {a b : PTm n} (k : PTm n) (h : Γ ⊢[PRAAx] lt b a) :
    Γ ⊢[PRAAx] lt (pw b (succ k)) (pw a (succ k)) :=
  lt_congr (pw_succ b k).eqSymm (pw_succ a k).eqSymm
    (lt_of_le_of_lt (mul_le_mul_right b (pw_le_pw k (le_of_lt h)))
      (Order.mul_lt_mul_left (pw_one_le (lt_of_le_of_lt (zero_le b) h) k) h))

theorem pw_le_cancel {a b k : PTm n} (h : Γ ⊢[PRAAx] le (pw a (succ k)) (pw b (succ k))) :
    Γ ⊢[PRAAx] le a b :=
  .orE (lt_or_le b a) (le_lt_absurd _ h.wk (pw_lt_pw k Prf.hyp0)) Prf.hyp0

/-- Equal powers with a common positive exponent have equal bases. -/
theorem pw_inj {x y e : PTm n} (he : Γ ⊢[PRAAx] e ≐ succ (pred e)) (h : Γ ⊢[PRAAx] pw x e ≐ pw y e) :
    Γ ⊢[PRAAx] x ≐ y := by
  have h' := (congrAp2 powF he.eqSymm (.eqRefl x)).eqTrans (h.eqTrans (congrAp2 powF he (.eqRefl y)))
  exact le_antisymm (pw_le_cancel (le_congr (.eqRefl _) h' (le_refl _)))
    (pw_le_cancel (le_congr (.eqRefl _) h'.eqSymm (le_refl _)))

theorem pw_zero_base {e : PTm n} (he : Γ ⊢[PRAAx] e ≐ succ (pred e)) : Γ ⊢[PRAAx] pw zero e ≐ zero :=
  (congrAp2 powF he (.eqRefl zero)).eqTrans ((pw_succ _ _).eqTrans (mul_zero _))

/-- An exact factorization also gives an explicit factorization of every power. -/
theorem pw_factor_of_dvd (e : PTm n) {x y : PTm n} (h : Γ ⊢[PRAAx] dvd x y) :
    Γ ⊢[PRAAx] pw y e ≐ pw x e * pw (quo y x) e :=
  (congrAp2 powF (.eqRefl e) (factor_of_dvd h)).eqTrans (pw_mul_bases _ _ _)

/-- Divisibility is preserved by taking a common power, including exponent zero. -/
theorem pw_dvd_of_dvd (e : PTm n) {x y : PTm n} (h : Γ ⊢[PRAAx] dvd x y) :
    Γ ⊢[PRAAx] dvd (pw x e) (pw y e) :=
  dvd_of_multiple (pw_factor_of_dvd e h)

/-- A lower power divides any higher power of the same base, even when the base is zero. -/
theorem pw_dvd_of_le (x : PTm n) {a b : PTm n} (h : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] dvd (pw x a) (pw x b) :=
  dvd_of_multiple ((congrAp2 powF (eq_add_of_le h) (.eqRefl x)).eqTrans (pw_add _ _ _))

theorem dvd_pw (d : PTm n) {k : PTm n} (h : Γ ⊢[PRAAx] le one k) :
    Γ ⊢[PRAAx] dvd d (pw d k) :=
  dvd_congr_left (pw_one d) (pw_dvd_of_le d h)

/-! ## Numerals -/

theorem one_pos : Γ ⊢[PRAAx] (one : PTm n) ≐ succ (pred one) := succ_pos zero

theorem two_pos : Γ ⊢[PRAAx] (two : PTm n) ≐ succ (pred two) := succ_pos one

theorem one_le_two : Γ ⊢[PRAAx] le one (two : PTm n) := one_le_succ one

/-! ## Positivity, with the term explicit -/

theorem pos_of_one_le' (a : PTm n) (h : Γ ⊢[PRAAx] le one a) : Γ ⊢[PRAAx] a ≐ succ (pred a) := pos_of_one_le h

theorem one_le_mul (a b : PTm n) (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] le one (a * b) :=
  le_congr (one_mul one) (.eqRefl _) (mul_le_mul ha hb)

theorem one_le_two_mul (a : PTm n) (h : Γ ⊢[PRAAx] le one a) : Γ ⊢[PRAAx] le one (two * a) :=
  one_le_mul two a one_le_two h

/-! ## Divisibility bounds -/

/-- A positive natural number smaller than the divisor has nonzero remainder. -/
theorem not_dvd_of_lt {c p : PTm n} (hc : Γ ⊢[PRAAx] le one c) (hlt : Γ ⊢[PRAAx] lt c p) :
    Γ ⊢[PRAAx] neg (dvd p c) :=
  .impI (le_lt_absurd _ (dvd_le_of_pos Prf.hyp0 (pos_of_one_le hc.wk)) hlt.wk)

theorem not_dvd_one {p : PTm n} (hp : Γ ⊢[PRAAx] le two p) : Γ ⊢[PRAAx] neg (dvd p one) :=
  not_dvd_of_lt (le_refl one) hp

/-! ## Strict differences -/

theorem monus_succ_of_lt {a b : PTm n} (h : Γ ⊢[PRAAx] lt a b) :
    Γ ⊢[PRAAx] monus b a ≐ succ (monus b (succ a)) :=
  monus_of_eq ((eq_add_of_le h).eqTrans (by ipra_ring))

theorem one_le_monus_of_lt (a b : PTm n) (h : Γ ⊢[PRAAx] lt a b) : Γ ⊢[PRAAx] le one (monus b a) :=
  Order.zero_lt_of_eq_succ (monus_succ_of_lt h)

theorem monus_succ_lt (a b : PTm n) (h : Γ ⊢[PRAAx] lt b a) : Γ ⊢[PRAAx] lt (monus a (succ b)) a :=
  le_congr (monus_succ_of_lt h) (.eqRefl _) (monus_le_self a b)

theorem le_add_monus (a b : PTm n) : Γ ⊢[PRAAx] le a (b + monus a b) :=
  le_of_eq_add (d := monus b a) (by ipra_lc natEq (monus_max (Γ := Γ) a b))

/-- Multiplication commutes with truncated subtraction, including scale zero. -/
theorem monus_scale (a b c : PTm n) : Γ ⊢[PRAAx] monus (c * a) (c * b) ≐ c * monus a b := by
  refine .orE (le_total a b) ?_ ?_
  · exact (mul_le_mul_left c Prf.hyp0).eqTrans (mul_eq_zero_of_right Prf.hyp0).eqSymm
  · have h : le b a :: Γ ⊢[PRAAx] le b a := Prf.hyp0
    exact monus_of_eq ((congrMul (.eqRefl _) (eq_add_of_le h)).eqTrans (mul_add _ _ _))

/-! ## Natural distance -/

/-- The natural distance between two terms. -/
abbrev ad (a b : PTm n) : PTm n := monus a b + monus b a

open scoped LeanProofs.IPRA.Atoms in
/-- `|a − b|² + 2ab = a² + b²`. The two truncated differences have zero product. -/
theorem ad_sq (a b : PTm n) : Γ ⊢[PRAAx] ad a b * ad a b + (a * b + a * b) ≐ a * a + b * b := by
  ipra_lc [ad] (𝔞 (monus a b) - 𝔞 (monus b a) + 𝔞 a - 𝔞 b) * natEq (monus_max (Γ := Γ) a b)
    + 4 * natEq (monus_mul (Γ := Γ) a b)

end LeanProofs.IPRA.Common

-- The original names are also used by clients of the signed order laws.
namespace LeanProofs.IPRA.Probability.Variance
export LeanProofs.IPRA.Common (ad ad_sq)
end LeanProofs.IPRA.Probability.Variance

namespace LeanProofs.IPRA.Foundations.NaturalDistance

open_ipra

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `|a − b| = (a ∸ b) + (b ∸ a)`. -/
abbrev absd (a b : PTm n) : PTm n := Common.ad a b

theorem absd_le {a b c : PTm n} (h₁ : Γ ⊢[PRAAx] le a (b + c)) (h₂ : Γ ⊢[PRAAx] le b (a + c)) :
    Γ ⊢[PRAAx] le (absd a b) c := by
  refine .orE (le_total a b) ?_ ?_
  · exact le_congr ((congrAdd Prf.hyp0 (.eqRefl _)).eqTrans (zero_add _)).eqSymm (.eqRefl _)
      (Order.monus_le_of_le_add h₂.wk)
  · exact le_congr ((congrAdd (.eqRefl _) Prf.hyp0).eqTrans (add_zero _)).eqSymm (.eqRefl _)
      (Order.monus_le_of_le_add h₁.wk)

theorem le_absd_l (a b : PTm n) : Γ ⊢[PRAAx] le a (b + absd a b) :=
  le_trans (Common.le_add_monus a b)
    (le_congr (.eqRefl _) (add_assoc _ _ _) (le_add_right _ _))

theorem le_absd_r (a b : PTm n) : Γ ⊢[PRAAx] le b (a + absd a b) :=
  le_congr (.eqRefl _) (congrAdd (.eqRefl _) (add_comm _ _)) (le_absd_l b a)

theorem absd_symm (a b : PTm n) : Γ ⊢[PRAAx] absd a b ≐ absd b a := add_comm _ _

theorem absd_congr {a a' b b' : PTm n} (ha : Γ ⊢[PRAAx] a ≐ a') (hb : Γ ⊢[PRAAx] b ≐ b') :
    Γ ⊢[PRAAx] absd a b ≐ absd a' b' :=
  congrAdd (congrMonus ha hb) (congrMonus hb ha)

theorem absd_triangle (a b c : PTm n) : Γ ⊢[PRAAx] le (absd a c) (absd a b + absd b c) := by
  refine absd_le (le_trans (le_absd_l a b) ?_) (le_trans (le_absd_r b c) ?_)
  · exact le_congr (.eqRefl _) ((add_right_comm _ _ _).eqTrans (add_assoc _ _ _))
      (add_le_add_right _ (le_absd_l b c))
  · exact le_congr (.eqRefl _) (add_assoc _ _ _) (add_le_add_right _ (le_absd_r a b))

/-- Adding the same term to both arguments preserves the distance. -/
theorem absd_shift_eq (a b e : PTm n) : Γ ⊢[PRAAx] absd (a + e) (b + e) ≐ absd a b :=
  congrAdd (monus_add_add a b e) (monus_add_add b a e)

/-- Taking the positive part of a signed difference does not increase distance. -/
theorem absd_monus (a b c d : PTm n) :
    Γ ⊢[PRAAx] le (absd (monus a b) (monus c d)) (absd (a + d) (c + b)) := by
  have side {a b c d e : PTm n} (h : Γ ⊢[PRAAx] le (a + d) (c + b + e)) :
      Γ ⊢[PRAAx] le (monus a b) (monus c d + e) :=
    Order.monus_le_of_le_add (le_of_add_le_add_right (le_congr (.eqRefl _) (by ipra_ring)
      (le_trans h (add_le_add_right _ (add_le_add_right _ (Common.le_add_monus c d))))))
  exact absd_le (side (le_absd_l _ _)) (side (le_absd_r _ _))

/-- Truncated subtraction from a fixed number does not increase distance. -/
theorem absd_monus_left (D x y : PTm n) :
    Γ ⊢[PRAAx] le (absd (monus D x) (monus D y)) (absd x y) :=
  le_congr (.eqRefl _) ((absd_congr (add_comm D y) (add_comm D x)).eqTrans
    ((absd_shift_eq y x D).eqTrans (absd_symm y x))) (absd_monus D x D y)

theorem absd_add (a b c d : PTm n) : Γ ⊢[PRAAx] le (absd (a + b) (c + d)) (absd a c + absd b d) :=
  le_congr (.eqRefl _)
    (congrAdd (absd_shift_eq a c b) ((absd_congr (add_comm _ _) (add_comm _ _)).eqTrans (absd_shift_eq b d c)))
    (absd_triangle (a + b) (c + b) (c + d))

theorem absd_shift (a b e : PTm n) : Γ ⊢[PRAAx] le (absd (a + e) (b + e)) (absd a b) :=
  le_congr (absd_shift_eq a b e).eqSymm (.eqRefl _) (le_refl _)

/-- Scaling both arguments scales their distance. -/
theorem absd_scale_eq (k a b : PTm n) : Γ ⊢[PRAAx] absd (k * a) (k * b) ≐ k * absd a b :=
  (congrAdd (Common.monus_scale a b k) (Common.monus_scale b a k)).eqTrans (mul_add _ _ _).eqSymm

theorem absd_scale (k a b : PTm n) : Γ ⊢[PRAAx] le (absd (k * a) (k * b)) (k * absd a b) :=
  le_congr (.eqRefl _) (absd_scale_eq k a b) (le_refl _)

theorem scale_absd (k a b : PTm n) : Γ ⊢[PRAAx] le (k * absd a b) (absd (k * a) (k * b)) :=
  le_congr (absd_scale_eq k a b) (.eqRefl _) (le_refl _)

end LeanProofs.IPRA.Foundations.NaturalDistance

-- Preserve the original scalar API for clients of the weighted median estimates.
namespace LeanProofs.IPRA.Probability.MedianWeighted

open_ipra
open LeanProofs.IPRA.Common (ad)
open LeanProofs.IPRA.Foundations.NaturalDistance (le_absd_l absd_le absd_add absd_scale_eq)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem le_add_ad (a b : PTm n) : Γ ⊢[PRAAx] le a (b + ad a b) := le_absd_l a b

theorem ad_le_of {a b c : PTm n} (h1 : Γ ⊢[PRAAx] le a (b + c)) (h2 : Γ ⊢[PRAAx] le b (a + c)) :
    Γ ⊢[PRAAx] le (ad a b) c :=
  absd_le h1 h2

theorem ad_add_le (u u' v v' : PTm n) : Γ ⊢[PRAAx] le (ad (u + u') (v + v')) (ad u v + ad u' v') :=
  absd_add u u' v v'

theorem ad_mul (c a b : PTm n) : Γ ⊢[PRAAx] ad (c * a) (c * b) ≐ c * ad a b :=
  absd_scale_eq c a b

end LeanProofs.IPRA.Probability.MedianWeighted
