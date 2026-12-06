import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderPrincipalPrimeWindows

/-! Integer powers bounding the principal windows, in the scale
used by the quantitative prime supplier. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalLevelWindowRange

open_ipra
open PrimeRemainderAdmissibleMultiple (baseExponent base_exponent_upper weightBase weight_base_window)
open PrimeRemainderPrincipalPrimeWindows (lower upper window_bounds)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- For every live window, both integer endpoints lie between
`2^W` and `2^(W^13)` at the actual dyadic width `W = a²`. -/
theorem integer_window_range (a q N H i : PTm n)
    (ha : Γ ⊢[PRAAx] le (num 62501) a)
    (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le one N)
    (qLe : Γ ⊢[PRAAx] le q N)
    (farUpper : Γ ⊢[PRAAx] le N (pw (num 9) (pw a (num 4))))
    (room : Γ ⊢[PRAAx] le (pw two ((two*H+two)*pw a two)) (weightBase q N))
    (hi : Γ ⊢[PRAAx] le i H) :
    let b := weightBase q N
    let W := pw a two
    Γ ⊢[PRAAx] le (pw two W) (lower b W i) ⋏ le (upper b W i) (pw two (pw W (num 13))) := by
  intro b W
  have bBound := weight_base_window q N hq hN qLe
  have roomExp : Γ ⊢[PRAAx] le W ((two*H+two)*W) :=
    le_congr (one_mul W) (.eqRefl _) (mul_le_mul_right W
      (le_trans Common.one_le_two (le_add_left two (two*H))))
  have bLo := le_trans (pw_le_pw_exp Common.one_le_two roomExp) room
  have endpoints := window_bounds b W H i hi room
  have lowerBound := le_trans bLo (le_trans (le_base_pw (Common.one_le_succ (num 9))) endpoints.andE₁)
  have bHi : Γ ⊢[PRAAx] le b (pw two (pw a (num 25))) :=
    le_trans (le_of_lt bBound.andE₂.andE₂) (pw_le_pw_exp Common.one_le_two (base_exponent_upper a N ha farUpper))
  have e : Γ ⊢[PRAAx] le (pw a (num 25)*num 11) (pw W (num 13)) := by
    have h11 : Γ ⊢[PRAAx] le (num 11) a := le_trans (le_of_eq_add (d := num 62490) (by ipra_ring)) ha
    have equate : Γ ⊢[PRAAx] pw a (num 25)*a ≐ pw W (num 13) := by
      unfold W
      exact (pw_succ a (num 25)).eqSymm.eqTrans ((congrAp2 powF
        (show Γ ⊢[PRAAx] succ (num 25) ≐ two*num 13 by ipra_ring) (.eqRefl _)).eqTrans
          (pw_pow a two (num 13)).eqSymm)
    exact le_congr (.eqRefl _) equate (mul_le_mul_left (pw a (num 25)) h11)
  have upperBound := le_trans endpoints.andE₂
    (le_trans (le_congr (.eqRefl _) (pw_pow two (pw a (num 25)) (num 11)) (pw_le_pw (num 11) bHi))
      (pw_le_pw_exp Common.one_le_two e))
  exact .andI lowerBound upperBound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalLevelWindowRange
