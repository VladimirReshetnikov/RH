import IPRADerivations.Core.Header
import IPRADerivations.Core.Powers
import IPRADerivations.Core.CommonLemmas
import IPRADerivations.Core.OrderCertificates
import IPRADerivations.Core.InductionTactic

/-!
# The upper bound `(1 + 1/a) ^ a ≤ 3`

`SpreadDecayLogBinomial.binomial_third` bounds `(1 + 1/a) ^ m` from below. The lower bound of the
harmonic logarithm in the base `3` (`SpreadWeightLogTelescope`) needs a bound from above. For
arbitrary terms in an arbitrary context:

* `quadratic_upper`: for `m ≤ a`, `(a + 1) ^ m · a² ≤ a ^ m · (a² + m a + m²)`, that is
  `(1 + 1/a) ^ m ≤ 1 + m/a + m²/a²`.
* `succ_pw_le_three`: for `1 ≤ a`, `(a + 1) ^ a ≤ 3 · a ^ a`.
* `succ_pw_multiple`: for `1 ≤ j` and `F = j · c`, `(j + 1) ^ F ≤ 3 ^ c · j ^ F`, that is
  `(1 + 1/j) ^ F ≤ 3 ^ (F / j)`.

The first is a quantifier-free induction on `m` with `a` fixed. The step from `m` to `m + 1 ≤ a`
multiplies the left side by `a + 1`, and
`a (a² + (m + 1) a + (m + 1)²) - (a + 1) (a² + m a + m²) = (m + 1) a - m² ≥ 0`.
The second is the first at `m = a` with `a²` cancelled. The third is the second raised to the
power `c`.

Not proved here: nothing is assumed; all statements are derived for arbitrary terms.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadWeightLogEuler

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The quadratic upper bound of `(1 + 1/a) ^ m` -/

theorem quadratic_base (a : PTm n) :
    Γ ⊢[PRAAx] le (pw (succ a) zero * (a * a))
      (pw a zero * (a * a + zero * a + zero * zero)) := by
  have e0 : Γ ⊢[PRAAx] pw a zero ≐ one := pw_zero a
  have e1 : Γ ⊢[PRAAx] pw (succ a) zero ≐ one := pw_zero (succ a)
  ipra_le 0 with 𝔞 a * 𝔞 a * natEq e0 - 𝔞 a * 𝔞 a * natEq e1

theorem quadratic_step {a m : PTm n} (hm : Γ ⊢[PRAAx] le (succ m) a)
    (ih : Γ ⊢[PRAAx] le (pw (succ a) m * (a * a)) (pw a m * (a * a + m * a + m * m))) :
    Γ ⊢[PRAAx] le (pw (succ a) (succ m) * (a * a))
      (pw a (succ m) * (a * a + succ m * a + succ m * succ m)) := by
  have eP : Γ ⊢[PRAAx] pw a (succ m) ≐ pw a m * a := pw_succ a m
  have eQ : Γ ⊢[PRAAx] pw (succ a) (succ m) ≐ pw (succ a) m * succ a := pw_succ (succ a) m
  ipra_le (𝔞 a + 1) * sl ih + 𝔞 (pw a m) * (2 * 𝔞 m + 1 + (𝔞 m + 1) * sl hm) with
    (𝔞 a * 𝔞 a + (𝔞 m + 1) * 𝔞 a + (𝔞 m + 1) * (𝔞 m + 1)) * natEq eP - 𝔞 a * 𝔞 a * natEq eQ

/-- Variables: `0 = m` (induction), `1 = a`. -/
private abbrev quadraticF : Fm PTm 2 :=
  le (var 0) (var 1) ⟶
    le (pw (succ (var 1)) (var 0) * (var 1 * var 1))
      (pw (var 1) (var 0) * (var 1 * var 1 + var 0 * var 1 + var 0 * var 0))

private theorem quadratic₀ : ([] : List (Fm PTm 2)) ⊢[PRAAx] quadraticF := by
  ipra_ind (⟨le_QF _ _, le_QF _ _⟩) [subst_le, subst_ap2]
  · exact .impI (quadratic_base _)
  · refine .impI ?_
    exact quadratic_step Prf.hyp0 (.impE Prf.hyp1 (le_trans (le_succ_self _) Prf.hyp0))

/-- **The quadratic upper bound.** For `m ≤ a`,
`(a + 1) ^ m · a² ≤ a ^ m · (a² + m a + m²)`. -/
theorem quadratic_upper (a m : PTm n) (hm : Γ ⊢[PRAAx] le m a) :
    Γ ⊢[PRAAx] le (pw (succ a) m * (a * a)) (pw a m * (a * a + m * a + m * m)) := by
  have i := inst (Γ := Γ) quadratic₀ (![m, a] : Fin 2 → PTm n)
  simp at i
  exact .impE i hm

/-! ### The base `3` -/

/-- **`(a + 1) ^ a ≤ 3 · a ^ a`** for `1 ≤ a`. -/
theorem succ_pw_le_three (a : PTm n) (ha : Γ ⊢[PRAAx] le one a) :
    Γ ⊢[PRAAx] le (pw (succ a) a) (num 3 * pw a a) := by
  have h : Γ ⊢[PRAAx] le (pw (succ a) a * (a * a)) (pw a a * (a * a + a * a + a * a)) :=
    quadratic_upper a a (le_refl a)
  have scaled : Γ ⊢[PRAAx] le ((a * a) * pw (succ a) a) ((a * a) * (num 3 * pw a a)) :=
    le_congr (by ipra_ring) (by ipra_ring) h
  exact Common.mul_cancel_le (Common.one_le_mul a a ha ha) scaled

/-- **`(j + 1) ^ F ≤ 3 ^ c · j ^ F`** for `1 ≤ j` and `F = j · c`. -/
theorem succ_pw_multiple (j c F : PTm n) (hj : Γ ⊢[PRAAx] le one j)
    (e : Γ ⊢[PRAAx] F ≐ j * c) :
    Γ ⊢[PRAAx] le (pw (succ j) F) (pw (num 3) c * pw j F) := by
  have r : Γ ⊢[PRAAx] le (pw (pw (succ j) j) c) (pw (num 3 * pw j j) c) :=
    pw_le_pw c (succ_pw_le_three j hj)
  have el : Γ ⊢[PRAAx] pw (pw (succ j) j) c ≐ pw (succ j) F :=
    (pw_pow (succ j) j c).eqTrans (congrAp2 powF e.eqSymm (.eqRefl (succ j)))
  have er : Γ ⊢[PRAAx] pw (num 3 * pw j j) c ≐ pw (num 3) c * pw j F :=
    (pw_mul_bases (num 3) (pw j j) c).eqTrans
      (congrMul (.eqRefl (pw (num 3) c))
        ((pw_pow j j c).eqTrans (congrAp2 powF e.eqSymm (.eqRefl j))))
  exact le_congr el er r

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadWeightLogEuler
