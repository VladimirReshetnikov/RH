import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadDecayLogBinomial

/-!
# The decay `1 - p/q` against the base `8/3`

For real `0 < x ≤ 1` one has `(1 - x) ^ (1/x) ≤ 1/e`. This module proves the same with the rational
base `8/3 < e`, for `x = p/q` with arbitrary terms `p`, `q` and with the denominators cleared, so that
no real number and no rounding occurs:

* `base_eight_thirds`: for `1 ≤ r`, `r ^ (r + p) · 8 ^ p ≤ (r + p) ^ (r + p) · 3 ^ p`, that is
  `(1 - p/(r + p)) ^ (r + p) ≤ (3/8) ^ p`.
* `monus_base`: for `1 ≤ q` and every `p`, `(q ∸ p) ^ q · 8 ^ p ≤ q ^ q · 3 ^ p`, that is
  `(1 - p/q) ^ q ≤ (3/8) ^ p`. For `q ≤ p` the left side vanishes.

The first is a quantifier-free induction on `p` with `r` fixed. Write `N = r + p`. The step from `p`
to `p + 1` multiplies the right side by `3 (N + 1) (1 + 1/N) ^ N` and the left side by `8 r`. By
`SpreadDecayLogBinomial.binomial_third` at `a = m = N`,
`6 N³ (N + 1) ^ N ≥ N ^ N (16 N³ - 6 N² + 2 N)`, and
`(N + 1) (16 N³ - 6 N² + 2 N) - 16 N³ r = 16 N³ p + 10 N³ - 4 N² + 2 N ≥ 0` for `N ≥ 1`.

The base `8/3` comes from the first four terms of the binomial series, `1 + 1 + 1/2 + 1/6`. The same
induction with the first three terms gives `5/2`; more terms give bases closer to `e`.

Not proved here: nothing is assumed; all statements are derived for arbitrary terms.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadDecayLogBase

open_ipra
open SpreadDecayLogBinomial (binomial_third pw_zero_base)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The induction on `p` -/

theorem base_zero (r : PTm n) :
    Γ ⊢[PRAAx] le (pw r (r + zero) * pw (num 8) zero)
      (pw (r + zero) (r + zero) * pw (num 3) zero) := by
  have e : Γ ⊢[PRAAx] r + zero ≐ r := add_zero r
  have e1 : Γ ⊢[PRAAx] pw r (r + zero) * pw (num 8) zero ≐ pw r r :=
    (congrMul (congrAp2 powF e (.eqRefl r)) (pw_zero (num 8))).eqTrans (Common.mul_one_right _)
  have e2 : Γ ⊢[PRAAx] pw (r + zero) (r + zero) * pw (num 3) zero ≐ pw r r :=
    (congrMul (congrAp2 powF e e) (pw_zero (num 3))).eqTrans (Common.mul_one_right _)
  exact le_congr e1.eqSymm e2.eqSymm (le_refl (pw r r))

theorem base_step {r p : PTm n} (hr : Γ ⊢[PRAAx] le one r)
    (ih : Γ ⊢[PRAAx] le (pw r (r + p) * pw (num 8) p) (pw (r + p) (r + p) * pw (num 3) p)) :
    Γ ⊢[PRAAx] le (pw r (r + succ p) * pw (num 8) (succ p))
      (pw (r + succ p) (r + succ p) * pw (num 3) (succ p)) := by
  have eN : Γ ⊢[PRAAx] r + succ p ≐ succ (r + p) := add_succ r p
  have eA : Γ ⊢[PRAAx] pw r (r + succ p) ≐ pw r (r + p) * r :=
    (congrAp2 powF eN (.eqRefl r)).eqTrans (pw_succ r (r + p))
  have eD : Γ ⊢[PRAAx] pw (r + succ p) (r + succ p) ≐ pw (succ (r + p)) (r + p) * succ (r + p) :=
    (congrAp2 powF eN eN).eqTrans (pw_succ (succ (r + p)) (r + p))
  have e8 : Γ ⊢[PRAAx] pw (num 8) (succ p) ≐ pw (num 8) p * num 8 := pw_succ (num 8) p
  have e3 : Γ ⊢[PRAAx] pw (num 3) (succ p) ≐ pw (num 3) p * num 3 := pw_succ (num 3) p
  have hN : Γ ⊢[PRAAx] le one (r + p) := le_trans hr (le_add_right r p)
  have bin : Γ ⊢[PRAAx] le
      (pw (r + p) (r + p) * (num 6 * (r + p) * (r + p) * (r + p) +
        num 6 * (r + p) * (r + p) * (r + p) + num 3 * (r + p) * (r + p) * (r + p) +
        (r + p) * (r + p) * (r + p) + num 2 * (r + p)))
      (pw (succ (r + p)) (r + p) * (num 6 * (r + p) * (r + p) * (r + p)) +
        pw (r + p) (r + p) * (num 3 * (r + p) * (r + p) + num 3 * (r + p) * (r + p))) :=
    binomial_third (r + p) (r + p)
  have scaled : Γ ⊢[PRAAx] le
      ((num 2 * (r + p) * (r + p) * (r + p)) * (pw r (r + p) * r * (pw (num 8) p * num 8)))
      ((num 2 * (r + p) * (r + p) * (r + p)) *
        (pw (succ (r + p)) (r + p) * succ (r + p) * (pw (num 3) p * num 3))) := by
    ipra_le (𝔞 (r + p) + 1) * 𝔞 (pw (num 3) p) * sl bin
      + (𝔞 (r + p) + 1) * 𝔞 (r + p) * (10 * 𝔞 (r + p) * 𝔞 (r + p) + 6 * 𝔞 (r + p) * sl hN + 2) * sl ih
      + 𝔞 (pw r (r + p)) * 𝔞 (pw (num 8) p) *
        (16 * 𝔞 (r + p) * 𝔞 (r + p) * 𝔞 (r + p) * 𝔞 p +
          𝔞 (r + p) * (6 * 𝔞 (r + p) * 𝔞 (r + p) + 4 * 𝔞 (r + p) * sl hN + 2))
  have pos : Γ ⊢[PRAAx] le one (num 2 * (r + p) * (r + p) * (r + p)) := by
    ipra_le 1 + 6 * sl hN + 6 * sl hN * sl hN + 2 * sl hN * sl hN * sl hN
  exact le_congr (congrMul eA e8).eqSymm (congrMul eD e3).eqSymm (Common.mul_cancel_le pos scaled)

/-- Variables: `0 = p` (induction), `1 = r`. -/
private abbrev baseF : Fm PTm 2 :=
  le one (var 1) ⟶
    le (pw (var 1) (var 1 + var 0) * pw (num 8) (var 0))
      (pw (var 1 + var 0) (var 1 + var 0) * pw (num 3) (var 0))

private theorem base₀ : ([] : List (Fm PTm 2)) ⊢[PRAAx] baseF := by
  ipra_ind (⟨le_QF _ _, le_QF _ _⟩) [subst_le, subst_ap2]
  · exact .impI (base_zero _)
  · refine .impI ?_
    exact base_step Prf.hyp0 (.impE Prf.hyp1 Prf.hyp0)

/-- **The decay against the base `8/3`, in the complementary variable.** For `1 ≤ r`,
`r ^ (r + p) · 8 ^ p ≤ (r + p) ^ (r + p) · 3 ^ p`. -/
theorem base_eight_thirds {r : PTm n} (p : PTm n) (hr : Γ ⊢[PRAAx] le one r) :
    Γ ⊢[PRAAx] le (pw r (r + p) * pw (num 8) p) (pw (r + p) (r + p) * pw (num 3) p) := by
  have i := inst (Γ := Γ) base₀ (![p, r] : Fin 2 → PTm n)
  simp [PTm.subst_num] at i
  exact .impE i hr

/-! ### The form with truncated subtraction -/

/-- **The decay against the base `8/3`.** For `1 ≤ q` and every `p`,
`(q ∸ p) ^ q · 8 ^ p ≤ q ^ q · 3 ^ p`. -/
theorem monus_base (q p : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] le (pw (monus q p) q * pw (num 8) p) (pw q q * pw (num 3) p) := by
  refine .orE (lt_or_le p q) ?_ ?_
  · have h : (lt p q :: Γ) ⊢[PRAAx] lt p q := Prf.hyp0
    have hr : (lt p q :: Γ) ⊢[PRAAx] le one (monus q p) := Common.one_le_monus_of_lt p q h
    have e : (lt p q :: Γ) ⊢[PRAAx] monus q p + p ≐ q :=
      ((eq_add_of_le (le_of_lt h)).eqTrans (add_comm p (monus q p))).eqSymm
    have main : (lt p q :: Γ) ⊢[PRAAx]
        le (pw (monus q p) (monus q p + p) * pw (num 8) p)
          (pw (monus q p + p) (monus q p + p) * pw (num 3) p) := base_eight_thirds p hr
    exact le_congr (congrMul (congrAp2 powF e (.eqRefl (monus q p))) (.eqRefl (pw (num 8) p)))
      (congrMul (congrAp2 powF e e) (.eqRefl (pw (num 3) p))) main
  · have h : (le q p :: Γ) ⊢[PRAAx] monus q p ≐ zero := Prf.hyp0
    have vanishes : (le q p :: Γ) ⊢[PRAAx] pw (monus q p) q ≐ zero :=
      (congrAp2 powF (.eqRefl q) h).eqTrans (pw_zero_base hq.wk)
    exact Common.le_of_eq_zero
      ((congrMul vanishes (.eqRefl (pw (num 8) p))).eqTrans (zero_mul (pw (num 8) p)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadDecayLogBase
