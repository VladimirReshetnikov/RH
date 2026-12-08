import IPRADerivations.Core.Header
import IPRADerivations.Core.Powers
import IPRADerivations.Core.CommonLemmas
import IPRADerivations.Core.OrderCertificates
import IPRADerivations.Core.InductionTactic

/-!
# Elementary power inequalities: the cubic binomial bound and roots

Three facts about powers of arbitrary terms in an arbitrary context, used by `SpreadDecayLogBase` and
`SpreadDecayLogCore` to compare a geometric decay `(1 - p/q) ^ K` with a power of the rational base
`8/3` without real numbers.

* `binomial_third`: the first four terms of the binomial series bound `(1 + 1/a) ^ m` from below,
  `(1 + 1/a) ^ m ≥ 1 + m/a + m (m - 1) / (2 a²) + m (m - 1) (m - 2) / (6 a³)`.
  Multiplied by `6 a³ · a ^ m` and with the negative terms moved to the other side this is
  `a ^ m · (6 a³ + 6 m a² + 3 m² a + m³ + 2 m) ≤ (a + 1) ^ m · 6 a³ + a ^ m · (3 m a + 3 m²)`.
  The proof is a quantifier-free induction on `m`; the step leaves the remainder
  `a ^ m · m (m - 1) (m - 2)`, which is nonnegative by `cubic_gap`.
* `le_of_pw_le_pw`: `a ^ d ≤ b ^ d` with `1 ≤ d` gives `a ≤ b`.
* `pw_zero_base`: `0 ^ d = 0` for `1 ≤ d`.

At `m = a` the first fact reads `(1 + 1/a) ^ a ≥ 8/3 - 1/a + 1/(3 a²)`.

Not proved here: nothing is assumed; all statements are derived for arbitrary terms.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadDecayLogBinomial

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### Two polynomial inequalities -/

/-- `m ≤ m²`. -/
theorem le_mul_self (m : PTm n) : Γ ⊢[PRAAx] le m (m * m) := by
  refine .orE (zero_or_succ m) ?_ ?_
  · exact Common.le_of_eq_zero Prf.hyp0
  · have h : ((m ≐ succ (pred m)) :: Γ) ⊢[PRAAx] le one m := Common.one_le_of_pos Prf.hyp0
    ipra_le 𝔞 m * sl h

/-- `3 m² ≤ m³ + 2 m`, that is `0 ≤ m (m - 1) (m - 2)`. -/
theorem cubic_gap (m : PTm n) : Γ ⊢[PRAAx] le (num 3 * m * m) (m * m * m + num 2 * m) := by
  refine .orE (zero_or_succ m) ?_ ?_
  · have h0 : ((m ≐ zero) :: Γ) ⊢[PRAAx] m ≐ zero := Prf.hyp0
    ipra_le 0 with (𝔞 m * 𝔞 m + 2 - 3 * 𝔞 m) * natEq h0
  · have h : ((m ≐ succ (pred m)) :: Γ) ⊢[PRAAx] le one m := Common.one_le_of_pos Prf.hyp0
    have e : ((m ≐ succ (pred m)) :: Γ) ⊢[PRAAx] m ≐ one + monus m one := eq_add_of_le h
    have hk : ((m ≐ succ (pred m)) :: Γ) ⊢[PRAAx] le (monus m one) (monus m one * monus m one) :=
      le_mul_self (monus m one)
    ipra_le (𝔞 (monus m one) + 1) * sl hk with
      (𝔞 m * 𝔞 m + 𝔞 m * (𝔞 (monus m one) + 1) + (𝔞 (monus m one) + 1) * (𝔞 (monus m one) + 1)
        - 3 * (𝔞 m + 𝔞 (monus m one) + 1) + 2) * natEq e

/-! ### The cubic binomial bound -/

theorem binomial_base (a : PTm n) :
    Γ ⊢[PRAAx] le
      (pw a zero * (num 6 * a * a * a + num 6 * zero * a * a + num 3 * zero * zero * a +
        zero * zero * zero + num 2 * zero))
      (pw (succ a) zero * (num 6 * a * a * a) + pw a zero * (num 3 * zero * a + num 3 * zero * zero)) := by
  have e0 : Γ ⊢[PRAAx] pw a zero ≐ one := pw_zero a
  have e1 : Γ ⊢[PRAAx] pw (succ a) zero ≐ one := pw_zero (succ a)
  ipra_le 0 with 6 * 𝔞 a * 𝔞 a * 𝔞 a * natEq e1 - 6 * 𝔞 a * 𝔞 a * 𝔞 a * natEq e0

theorem binomial_step {a m : PTm n}
    (ih : Γ ⊢[PRAAx] le
      (pw a m * (num 6 * a * a * a + num 6 * m * a * a + num 3 * m * m * a + m * m * m + num 2 * m))
      (pw (succ a) m * (num 6 * a * a * a) + pw a m * (num 3 * m * a + num 3 * m * m))) :
    Γ ⊢[PRAAx] le
      (pw a (succ m) * (num 6 * a * a * a + num 6 * succ m * a * a + num 3 * succ m * succ m * a +
        succ m * succ m * succ m + num 2 * succ m))
      (pw (succ a) (succ m) * (num 6 * a * a * a) +
        pw a (succ m) * (num 3 * succ m * a + num 3 * succ m * succ m)) := by
  have eP : Γ ⊢[PRAAx] pw a (succ m) ≐ pw a m * a := pw_succ a m
  have eQ : Γ ⊢[PRAAx] pw (succ a) (succ m) ≐ pw (succ a) m * succ a := pw_succ (succ a) m
  have gap : Γ ⊢[PRAAx] le (num 3 * m * m) (m * m * m + num 2 * m) := cubic_gap m
  ipra_le (𝔞 a + 1) * sl ih + 𝔞 (pw a m) * sl gap with
    6 * 𝔞 a * 𝔞 a * 𝔞 a * natEq eQ +
    (3 * (𝔞 m + 1) * 𝔞 a + 3 * (𝔞 m + 1) * (𝔞 m + 1)
      - (6 * 𝔞 a * 𝔞 a * 𝔞 a + 6 * (𝔞 m + 1) * 𝔞 a * 𝔞 a + 3 * (𝔞 m + 1) * (𝔞 m + 1) * 𝔞 a +
        (𝔞 m + 1) * (𝔞 m + 1) * (𝔞 m + 1) + 2 * (𝔞 m + 1))) * natEq eP

/-- Variables: `0 = m` (induction), `1 = a`. -/
private abbrev binomialF : Fm PTm 2 :=
  le
    (pw (var 1) (var 0) * (num 6 * var 1 * var 1 * var 1 + num 6 * var 0 * var 1 * var 1 +
      num 3 * var 0 * var 0 * var 1 + var 0 * var 0 * var 0 + num 2 * var 0))
    (pw (succ (var 1)) (var 0) * (num 6 * var 1 * var 1 * var 1) +
      pw (var 1) (var 0) * (num 3 * var 0 * var 1 + num 3 * var 0 * var 0))

private theorem binomial₀ : ([] : List (Fm PTm 2)) ⊢[PRAAx] binomialF := by
  ipra_ind (le_QF _ _) [subst_le, subst_ap2]
  · exact binomial_base _
  · exact binomial_step Prf.hyp0

/-- **The cubic binomial bound.**
`a ^ m · (6 a³ + 6 m a² + 3 m² a + m³ + 2 m) ≤ (a + 1) ^ m · 6 a³ + a ^ m · (3 m a + 3 m²)`. -/
theorem binomial_third (a m : PTm n) :
    Γ ⊢[PRAAx] le
      (pw a m * (num 6 * a * a * a + num 6 * m * a * a + num 3 * m * m * a + m * m * m + num 2 * m))
      (pw (succ a) m * (num 6 * a * a * a) + pw a m * (num 3 * m * a + num 3 * m * m)) := by
  simpa [PTm.subst_num] using inst (Γ := Γ) binomial₀ (![m, a] : Fin 2 → PTm n)

/-! ### Roots -/

/-- `0 ^ d = 0` for `1 ≤ d`. -/
theorem pw_zero_base {d : PTm n} (hd : Γ ⊢[PRAAx] le one d) : Γ ⊢[PRAAx] pw zero d ≐ zero :=
  (congrAp2 powF (Common.pos_of_one_le hd) (.eqRefl zero)).eqTrans
    ((pw_succ zero (pred d)).eqTrans (mul_zero _))

/-- Powers with a positive exponent are strictly increasing in the base: `b ^ d < (b + 1) ^ d`. -/
theorem pw_lt_pw_succ {d : PTm n} (b : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] lt (pw b d) (pw (succ b) d) := by
  have hd' : Γ ⊢[PRAAx] d ≐ succ (pred d) := Common.pos_of_one_le hd
  have e1 : Γ ⊢[PRAAx] pw (succ b) d ≐ pw (succ b) (pred d) * succ b :=
    (congrAp2 powF hd' (.eqRefl (succ b))).eqTrans (pw_succ (succ b) (pred d))
  have e2 : Γ ⊢[PRAAx] pw b d ≐ pw b (pred d) * b :=
    (congrAp2 powF hd' (.eqRefl b)).eqTrans (pw_succ b (pred d))
  have h1 : Γ ⊢[PRAAx] le (pw b (pred d)) (pw (succ b) (pred d)) :=
    pw_le_pw (pred d) (le_succ_self b)
  have h2 : Γ ⊢[PRAAx] le one (pw (succ b) (pred d)) := pw_one_le (Common.one_le_succ b) (pred d)
  have strict : Γ ⊢[PRAAx] le (succ (pw b d)) (pw (succ b) d) := by
    ipra_le sl h1 * 𝔞 b + sl h2 with natEq e1 - natEq e2
  exact strict

/-- **Roots.** `a ^ d ≤ b ^ d` with `1 ≤ d` gives `a ≤ b`. -/
theorem le_of_pw_le_pw {a b d : PTm n} (hd : Γ ⊢[PRAAx] le one d)
    (h : Γ ⊢[PRAAx] le (pw a d) (pw b d)) : Γ ⊢[PRAAx] le a b := by
  refine .orE (lt_or_le b a) ?_ Prf.hyp0
  have above : (lt b a :: Γ) ⊢[PRAAx] le (succ b) a := Prf.hyp0
  have strict : (lt b a :: Γ) ⊢[PRAAx] lt (pw b d) (pw (succ b) d) := pw_lt_pw_succ b hd.wk
  exact le_lt_absurd _ h.wk (lt_of_lt_of_le strict (pw_le_pw d above))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadDecayLogBinomial
