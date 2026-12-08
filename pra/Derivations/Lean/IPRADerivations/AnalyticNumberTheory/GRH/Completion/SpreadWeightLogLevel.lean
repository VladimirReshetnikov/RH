import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadDecayLogBridge
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderAdmissibleMultiple

/-!
# The level inequality at the weight base

`SpreadDecayLogBridge.levelEnough E u v` is `(8 (E + 1)) ^ 20 · v ^ 21 ≤ 3 ^ 20 · u ^ 21`. This
module proves it at `E = rankFactor N b = 2 N² b`, `u = M b + 1`, `v = M + 1`, the terms at which
`SpreadWeightLogTelescope.base_three_lower_weight` gives `baseThreeLower`. For arbitrary terms in an
arbitrary context:

* `level_enough_of_size`: from `1 ≤ N`, `1 ≤ M`, `1 ≤ b` and the size guard
  `2 ^ 81 · N ^ 40 ≤ b`.
* `weight_base_size`: the size guard at `b = weightBase q N`, from `1 ≤ q ≤ N` and `2 ≤ N`.
* `weight_base_horizon`: `M · weightBase q N ≤ weightBaseHorizon M N`, from `1 ≤ q ≤ N`, `1 ≤ N`.
* `level_enough_at_weight_base`: `levelEnough` at the weight base from `1 ≤ M`, `1 ≤ q ≤ N`,
  `2 ≤ N`.

Proof of `level_enough_of_size`. `8 (2 N² b + 1) ≤ 8 · 3 N² b` and `b (M + 1) ≤ 2 (M b + 1)`, so
`(8 (E + 1)) ^ 20 · b ^ 21 (M + 1) ^ 21 ≤ 8 ^ 20 · 3 ^ 20 · N ^ 40 · b ^ 20 · 2 ^ 21 (M b + 1) ^ 21`,
and `8 ^ 20 · 2 ^ 21 · N ^ 40 = 2 ^ 81 · N ^ 40 ≤ b`. Cancel `b ^ 21`.

Proof of `weight_base_size`. With `j = blog N + 1` one has `N < 2 ^ j` and
`2 ^ (4 j⁶) ≤ weightBase q N` (`weight_base_window`). `2 ≤ N` gives `2 ≤ j`, so `32 j ≤ j⁶` and
`81 + 40 j ≤ 4 j⁶`. The guard `2 ≤ N` cannot be dropped: `weightBase 1 1 < 2 ^ 5`.

Not proved here: nothing is assumed; all statements are derived for arbitrary terms.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadWeightLogLevel

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH (blog le_of_pw_two_lt_succ lt_blog_all)
open PrimeRemainderAdmissibleMultiple
  (baseExponent cutoffExponent weightBase weightBaseHorizon weight_base_window)
open SpreadDecayLogBridge (levelEnough)
open TerminalLongFormBudget (rankFactor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### Numerical identities -/

/-- `8 ^ 20 · 2 ^ 21 = 2 ^ 81`. -/
theorem eight_twenty :
    Γ ⊢[PRAAx] pw (num 8 : PTm n) (num 20) * pw two (num 21) ≐ pw two (num 81) := by
  have e8 : Γ ⊢[PRAAx] pw (num 8 : PTm n) (num 20) ≐ pw two (num 3 * num 20) :=
    (congrAp2 powF (.eqRefl (num 20)) (pw_numeral 2 3).eqSymm).eqTrans
      (pw_pow two (num 3) (num 20))
  have ex : Γ ⊢[PRAAx] (num 3 * num 20 + num 21 : PTm n) ≐ num 81 := by ipra_ring
  exact (congrMul e8 (.eqRefl (pw two (num 21)))).eqTrans
    ((pw_add two (num 3 * num 20) (num 21)).eqSymm.eqTrans (congrAp2 powF ex (.eqRefl two)))

/-- `(N · N) ^ 20 = N ^ 40`. -/
theorem square_twenty (N : PTm n) : Γ ⊢[PRAAx] pw (N * N) (num 20) ≐ pw N (num 40) :=
  (congrAp2 powF (.eqRefl (num 20)) (Common.pw_two N).eqSymm).eqTrans
    ((pw_pow N two (num 20)).eqTrans
      (congrAp2 powF (by ipra_ring : Γ ⊢[PRAAx] two * num 20 ≐ num 40) (.eqRefl N)))

/-! ### The level inequality from a size guard -/

/-- **The level inequality from `2 ^ 81 · N ^ 40 ≤ b`.** -/
theorem level_enough_of_size (N M b : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hM : Γ ⊢[PRAAx] le one M) (hb : Γ ⊢[PRAAx] le one b)
    (size : Γ ⊢[PRAAx] le (pw two (num 81) * pw N (num 40)) b) :
    Γ ⊢[PRAAx] levelEnough (rankFactor N b) (succ (M * b)) (succ M) := by
  have hNNb : Γ ⊢[PRAAx] le one (N * N * b) :=
    Common.one_le_mul (N * N) b (Common.one_le_mul N N hN hN) hb
  -- `8 (2 N² b + 1) ≤ 8 · 3 N² b`, raised to the power `20`.
  have h2 : Γ ⊢[PRAAx] le (num 8 * (two * (N * N) * b + one)) (num 8 * (num 3 * (N * N) * b)) := by
    ipra_le 8 * sl hNNb
  have r1 : Γ ⊢[PRAAx] le (pw (num 8 * (two * (N * N) * b + one)) (num 20))
      (pw (num 8 * (num 3 * (N * N) * b)) (num 20)) := pw_le_pw (num 20) h2
  have e1 : Γ ⊢[PRAAx] pw (num 8 * (num 3 * (N * N) * b)) (num 20) ≐
      pw (num 8) (num 20) * (pw (num 3) (num 20) * pw N (num 40) * pw b (num 20)) :=
    (pw_mul_bases (num 8) (num 3 * (N * N) * b) (num 20)).eqTrans
      (congrMul (.eqRefl (pw (num 8) (num 20)))
        ((pw_mul_bases (num 3 * (N * N)) b (num 20)).eqTrans
          (congrMul
            ((pw_mul_bases (num 3) (N * N) (num 20)).eqTrans
              (congrMul (.eqRefl (pw (num 3) (num 20))) (square_twenty N)))
            (.eqRefl (pw b (num 20))))))
  have hX : Γ ⊢[PRAAx] le (pw (num 8 * (two * (N * N) * b + one)) (num 20))
      (pw (num 8) (num 20) * (pw (num 3) (num 20) * pw N (num 40) * pw b (num 20))) :=
    le_congr (.eqRefl _) e1 r1
  -- `b (M + 1) ≤ 2 (M b + 1)`, raised to the power `21`.
  have h1 : Γ ⊢[PRAAx] le (b * succ M) (two * succ (M * b)) := by
    ipra_le sl hM * 𝔞 b + 2
  have hv : Γ ⊢[PRAAx] le (pw b (num 21) * pw (succ M) (num 21))
      (pw two (num 21) * pw (succ (M * b)) (num 21)) :=
    le_congr (pw_mul_bases b (succ M) (num 21)) (pw_mul_bases two (succ (M * b)) (num 21))
      (pw_le_pw (num 21) h1)
  have eb : Γ ⊢[PRAAx] pw b (num 21) ≐ pw b (num 20) * b := pw_succ b (num 20)
  have e81 : Γ ⊢[PRAAx] pw (num 8 : PTm n) (num 20) * pw two (num 21) ≐ pw two (num 81) :=
    eight_twenty
  have scaled : Γ ⊢[PRAAx] le
      (pw b (num 21) *
        (pw (num 8 * (two * (N * N) * b + one)) (num 20) * pw (succ M) (num 21)))
      (pw b (num 21) * (pw (num 3) (num 20) * pw (succ (M * b)) (num 21))) := by
    ipra_le 𝔞 (pw (succ M) (num 21)) * 𝔞 (pw b (num 21)) * sl hX
      + 𝔞 (pw (num 8) (num 20)) * 𝔞 (pw (num 3) (num 20)) * 𝔞 (pw N (num 40)) *
        𝔞 (pw b (num 20)) * sl hv
      + 𝔞 (pw b (num 20)) * 𝔞 (pw (num 3) (num 20)) * 𝔞 (pw (succ (M * b)) (num 21)) * sl size
      with 𝔞 (pw (num 3) (num 20)) * 𝔞 (pw (succ (M * b)) (num 21)) * natEq eb
        - 𝔞 (pw (num 3) (num 20)) * 𝔞 (pw N (num 40)) * 𝔞 (pw b (num 20)) *
          𝔞 (pw (succ (M * b)) (num 21)) * natEq e81
  have goal : Γ ⊢[PRAAx] le
      (pw (num 8 * (two * (N * N) * b + one)) (num 20) * pw (succ M) (num 21))
      (pw (num 3) (num 20) * pw (succ (M * b)) (num 21)) :=
    Common.mul_cancel_le (pw_one_le hb (num 21)) scaled
  unfold levelEnough rankFactor
  exact goal

/-! ### The size guard at the weight base -/

/-- **`2 ^ 81 · N ^ 40 ≤ weightBase q N`** for `1 ≤ q ≤ N` and `2 ≤ N`. -/
theorem weight_base_size (q N : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le two N) (conductor : Γ ⊢[PRAAx] le q N) :
    Γ ⊢[PRAAx] le (pw two (num 81) * pw N (num 40)) (weightBase q N) := by
  have hN1 : Γ ⊢[PRAAx] le one N := le_trans Common.one_le_two hN
  have low : Γ ⊢[PRAAx] le (pw two one) N := le_congr (pw_one two).eqSymm (.eqRefl N) hN
  have hlog : Γ ⊢[PRAAx] le one (blog N) :=
    le_of_pw_two_lt_succ (lt_of_le_of_lt low (lt_blog_all N))
  have hj : Γ ⊢[PRAAx] le two (cutoffExponent N) := Common.succ_le_succ hlog
  have h5 : Γ ⊢[PRAAx] le (num 32) (pw (cutoffExponent N) (num 5)) :=
    le_congr (pw_numeral 2 5) (.eqRefl _) (pw_le_pw (num 5) hj)
  have h6 : Γ ⊢[PRAAx] le (num 32 * cutoffExponent N) (pw (cutoffExponent N) (num 6)) :=
    le_congr (.eqRefl _) (pw_succ (cutoffExponent N) (num 5)).eqSymm
      (mul_le_mul_right (cutoffExponent N) h5)
  have he : Γ ⊢[PRAAx] le (num 81 + cutoffExponent N * num 40) (baseExponent N) := by
    unfold baseExponent
    ipra_le 4 * sl h6 + 88 * sl hj + 95
  have cut : Γ ⊢[PRAAx] le N (pw two (cutoffExponent N)) := le_of_lt (lt_blog_all N)
  have N40 : Γ ⊢[PRAAx] le (pw N (num 40)) (pw two (cutoffExponent N * num 40)) :=
    le_congr (.eqRefl _) (pw_pow two (cutoffExponent N) (num 40)) (pw_le_pw (num 40) cut)
  have fits : Γ ⊢[PRAAx] le (pw two (num 81) * pw N (num 40)) (pw two (baseExponent N)) :=
    le_trans (mul_le_mul_left (pw two (num 81)) N40)
      (le_congr (pw_add two (num 81) (cutoffExponent N * num 40)) (.eqRefl _)
        (pw_le_pw_exp Common.one_le_two he))
  exact le_trans fits (weight_base_window q N hq hN1 conductor).andE₂.andE₁

/-- `1 ≤ weightBase q N`. -/
theorem one_le_weight_base (q N : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le one N) (conductor : Γ ⊢[PRAAx] le q N) :
    Γ ⊢[PRAAx] le one (weightBase q N) :=
  le_trans (pw_one_le Common.one_le_two (baseExponent N))
    (weight_base_window q N hq hN conductor).andE₂.andE₁

/-- `M · weightBase q N ≤ weightBaseHorizon M N`: the factorial of the horizon is divisible by
every denominator of the harmonic logarithm of the weight base. -/
theorem weight_base_horizon (M q N : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le one N) (conductor : Γ ⊢[PRAAx] le q N) :
    Γ ⊢[PRAAx] le (M * weightBase q N) (weightBaseHorizon M N) :=
  le_trans
    (mul_le_mul_left M (le_of_lt (weight_base_window q N hq hN conductor).andE₂.andE₂))
    (le_succ_self (M * pw two (succ (baseExponent N))))

/-- **The level inequality at the weight base**, from `1 ≤ M`, `1 ≤ q ≤ N` and `2 ≤ N`. -/
theorem level_enough_at_weight_base (M q N : PTm n)
    (hM : Γ ⊢[PRAAx] le one M)
    (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le two N) (conductor : Γ ⊢[PRAAx] le q N) :
    Γ ⊢[PRAAx] levelEnough (rankFactor N (weightBase q N)) (succ (M * weightBase q N))
      (succ M) :=
  level_enough_of_size N M (weightBase q N) (le_trans Common.one_le_two hN) hM
    (one_le_weight_base q N hq (le_trans Common.one_le_two hN) conductor)
    (weight_base_size q N hq hN conductor)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadWeightLogLevel
