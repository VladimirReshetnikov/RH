import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadDecayLogBase

/-!
# A geometric decay from a logarithm inequality in the base `8/3`

The core arithmetic lemma, for arbitrary terms `q`, `p`, `K`, `P` in an arbitrary context:

* `decay_of_power`: if `1 ≤ q` and `P ^ q · 3 ^ (K · p) ≤ 8 ^ (K · p)`, then
  `P · (q ∸ p) ^ K ≤ q ^ K`.

In real terms: if `K · p / q ≥ log P / log (8/3)`, then `(1 - p/q) ^ K ≤ 1 / P`. The numeric relation
between the number of steps and the logarithm of `P` is therefore

  `K · (p/q) · log (8/3) ≥ log P`,   `log (8/3) ≈ 0.9808`,

where the exact relation, from `1 - x ≤ exp (-x)`, would be `K · (p/q) ≥ log P`. The loss is the
factor `log (8/3)`; there is no rounding loss, because the comparison is made after raising both
sides to the power `q`.

* `decay_of_scaled_power`: the same with the hypothesis raised to a positive power `s`,
  `P ^ (q · s) · 3 ^ (p · (K · s)) ≤ 8 ^ (p · (K · s))`. This is the form used when the exponent is
  a quotient `K = ⌊u / (v · s)⌋` and only `K · v · s` is controlled.

Proof. By `SpreadDecayLogBase.monus_base`, `(q ∸ p) ^ q · 8 ^ p ≤ q ^ q · 3 ^ p`. Raise this to the
power `K · s`, multiply by `P ^ (q · s)`, use the hypothesis and cancel `8 ^ (p · K · s)`:
`(P · (q ∸ p) ^ K) ^ (q · s) ≤ (q ^ K) ^ (q · s)`. Take the root of order `q · s`
(`SpreadDecayLogBinomial.le_of_pw_le_pw`).

Not proved here: the power inequality between `P` and `8/3` is the hypothesis.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadDecayLogCore

open_ipra
open SpreadDecayLogBinomial (le_of_pw_le_pw)
open SpreadDecayLogBase (monus_base)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem one_le_eight : Γ ⊢[PRAAx] le one (num 8 : PTm n) := by ipra_le 7

theorem one_le_three : Γ ⊢[PRAAx] le one (num 3 : PTm n) := by ipra_le 2

theorem three_le_eight : Γ ⊢[PRAAx] le (num 3 : PTm n) (num 8) := by ipra_le 5

/-- **The geometric decay from a power inequality, scaled form.** If `1 ≤ q`, `1 ≤ s` and
`P ^ (q · s) · 3 ^ (p · (K · s)) ≤ 8 ^ (p · (K · s))`, then `P · (q ∸ p) ^ K ≤ q ^ K`. -/
theorem decay_of_scaled_power (q p K P s : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hs : Γ ⊢[PRAAx] le one s)
    (h : Γ ⊢[PRAAx] le (pw P (q * s) * pw (num 3) (p * (K * s))) (pw (num 8) (p * (K * s)))) :
    Γ ⊢[PRAAx] le (P * pw (monus q p) K) (pw q K) := by
  -- The base inequality raised to the power `K · s`.
  have raised : Γ ⊢[PRAAx] le (pw (pw (monus q p) q * pw (num 8) p) (K * s))
      (pw (pw q q * pw (num 3) p) (K * s)) := pw_le_pw (K * s) (monus_base q p hq)
  have el : Γ ⊢[PRAAx] pw (pw (monus q p) q * pw (num 8) p) (K * s) ≐
      pw (monus q p) (q * (K * s)) * pw (num 8) (p * (K * s)) :=
    (pw_mul_bases (pw (monus q p) q) (pw (num 8) p) (K * s)).eqTrans
      (congrMul (pw_pow (monus q p) q (K * s)) (pw_pow (num 8) p (K * s)))
  have er : Γ ⊢[PRAAx] pw (pw q q * pw (num 3) p) (K * s) ≐
      pw q (q * (K * s)) * pw (num 3) (p * (K * s)) :=
    (pw_mul_bases (pw q q) (pw (num 3) p) (K * s)).eqTrans
      (congrMul (pw_pow q q (K * s)) (pw_pow (num 3) p (K * s)))
  have base : Γ ⊢[PRAAx] le (pw (monus q p) (q * (K * s)) * pw (num 8) (p * (K * s)))
      (pw q (q * (K * s)) * pw (num 3) (p * (K * s))) := le_congr el er raised
  -- Both sides of the goal raised to the power `q · s`.
  have ex : Γ ⊢[PRAAx] K * (q * s) ≐ q * (K * s) := by ipra_ring
  have tl : Γ ⊢[PRAAx] pw (P * pw (monus q p) K) (q * s) ≐
      pw P (q * s) * pw (monus q p) (q * (K * s)) :=
    (pw_mul_bases P (pw (monus q p) K) (q * s)).eqTrans
      (congrMul (.eqRefl (pw P (q * s)))
        ((pw_pow (monus q p) K (q * s)).eqTrans (congrAp2 powF ex (.eqRefl (monus q p)))))
  have tr : Γ ⊢[PRAAx] pw (pw q K) (q * s) ≐ pw q (q * (K * s)) :=
    (pw_pow q K (q * s)).eqTrans (congrAp2 powF ex (.eqRefl q))
  have scaled : Γ ⊢[PRAAx] le
      (pw (num 8) (p * (K * s)) * (pw P (q * s) * pw (monus q p) (q * (K * s))))
      (pw (num 8) (p * (K * s)) * pw q (q * (K * s))) := by
    ipra_le 𝔞 (pw q (q * (K * s))) * sl h + 𝔞 (pw P (q * s)) * sl base
  have powers : Γ ⊢[PRAAx] le (pw (P * pw (monus q p) K) (q * s)) (pw (pw q K) (q * s)) :=
    le_congr tl.eqSymm tr.eqSymm
      (Common.mul_cancel_le (pw_one_le one_le_eight (p * (K * s))) scaled)
  exact le_of_pw_le_pw (Common.one_le_mul q s hq hs) powers

/-- **The geometric decay from a power inequality.** If `1 ≤ q` and
`P ^ q · 3 ^ (K · p) ≤ 8 ^ (K · p)`, then `P · (q ∸ p) ^ K ≤ q ^ K`. -/
theorem decay_of_power (q p K P : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] le (pw P q * pw (num 3) (K * p)) (pw (num 8) (K * p))) :
    Γ ⊢[PRAAx] le (P * pw (monus q p) K) (pw q K) := by
  have eq : Γ ⊢[PRAAx] q ≐ q * one := Common.mul_one_right' q
  have ee : Γ ⊢[PRAAx] K * p ≐ p * (K * one) := by ipra_ring
  exact decay_of_scaled_power q p K P one hq (le_refl one)
    (le_congr (congrMul (congrAp2 powF eq (.eqRefl P)) (congrAp2 powF ee (.eqRefl (num 3))))
      (congrAp2 powF ee (.eqRefl (num 8))) h)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadDecayLogCore
