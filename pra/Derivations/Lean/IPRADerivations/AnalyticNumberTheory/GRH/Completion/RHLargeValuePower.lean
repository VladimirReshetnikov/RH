import IPRADerivations.Core.Powers
import IPRADerivations.Core.CommonLemmas
import IPRADerivations.Foundations.PowerTactics

/-!
# The power gap of the large-value search, and its three payments

`LargeValueSearch.large_log_deriv` walks `N` steps and loses the factor `(c/(c+2))^N` of the margin.
This module bounds that loss by a power of two and instantiates the three numeric hypotheses of the
search (the gap and the two payments) for one explicit choice of the parameters.

Proved (arbitrary terms):

* `reverse_bernoulli`: `(c+2)^(j+1) ≤ c^j (c+2) + 2j (c+2)^j`, the Bernoulli inequality for
  `(1 - 2/(c+2))^j`, by quantifier-free induction on `j`;
* `double_of_quadruple`: if `4K ≤ c + 2` then `(c+2)^K ≤ 2 c^K`;
* `power_gain`: hence `(c+2)^(K g) ≤ 2^g c^(K g)`: a walk of `K g` steps with `c + 2 ≥ 4K` loses at
  most the factor `2^(-g)`.

The parameters of the search are then, for a threshold `τ` of the normalised coordinate, a cap `M`
and a margin denominator `E`:

  `g = 5τ`,  `K = blockLength M E τ = 12 M E 2^(5τ) + 1`,  `c = 4K`,  `N = K·5τ`,

with the step bound `a/b = 40/(48 N)`, the contraction `p = 5`, the margin `3/E` and a small value
`3/F`. For them:

* `gap_arith`: `E·2^(5τ) < F` gives the gap `3·(E·(c+2)^N) < 3·c^N·F`;
* `slope_arith`: the slope payment `a·τ·(c+2) ≤ b`;
* `remainder_arith`: the remainder payment `a·(M·6·6·a·6)·(E (c+2))·(c+2)^N ≤ 3·b²·c^N`.

So the only relation between the threshold and the data is `E·2^(5τ) < F`.

Not proved here: nothing is assumed beyond the displayed order hypotheses.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHLargeValuePower

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The reverse Bernoulli inequality -/

theorem reverse_base (c : PTm n) :
    Γ ⊢[PRAAx] le (pw (succ (succ c)) (succ zero))
      (pw c zero*succ (succ c)+(zero+zero)*pw (succ (succ c)) zero) := by
  ipra_le! with [pw_one (Γ := Γ) (succ (succ c)),
    congrMul (pw_zero (Γ := Γ) c) (.eqRefl (succ (succ c)))]

theorem reverse_step {c j : PTm n}
    (ih : Γ ⊢[PRAAx] le (pw (succ (succ c)) (succ j))
      (pw c j*succ (succ c)+(j+j)*pw (succ (succ c)) j)) :
    Γ ⊢[PRAAx] le (pw (succ (succ c)) (succ (succ j)))
      (pw c (succ j)*succ (succ c)+(succ j+succ j)*pw (succ (succ c)) (succ j)) := by
  ipra_le! with [mul_le_mul_right (succ (succ c)) ih,
    mul_le_mul_left (two*succ (succ c)) (pw_le_pw j (le_trans (le_succ_self c) (le_succ_self _))),
    pw_succ (Γ := Γ) (succ (succ c)) (succ j),
    congrMul (pw_succ (Γ := Γ) c j) (.eqRefl (succ (succ c))),
    congrMul (.eqRefl (succ j+succ j)) (pw_succ (Γ := Γ) (succ (succ c)) j)]

/-- Variables: `0 = j` (induction), `1 = c`. -/
private abbrev reverseF : Fm PTm 2 :=
  le (pw (succ (succ (var 1))) (succ (var 0)))
    (pw (var 1) (var 0)*succ (succ (var 1))+(var 0+var 0)*pw (succ (succ (var 1))) (var 0))

private theorem reverse₀ : ([] : List (Fm PTm 2)) ⊢[PRAAx] reverseF := by
  refine ind _ (le_QF _ _) ?_ ?_
  · pw_subst; exact reverse_base _
  · pw_subst; exact reverse_step Prf.hyp0

/-- **Reverse Bernoulli.** `(c+2)^(j+1) ≤ c^j (c+2) + 2j (c+2)^j`. -/
theorem reverse_bernoulli (c j : PTm n) :
    Γ ⊢[PRAAx] le (pw (succ (succ c)) (succ j))
      (pw c j*succ (succ c)+(j+j)*pw (succ (succ c)) j) := by
  simpa using inst (Γ := Γ) reverse₀ (![j, c] : Fin 2 → PTm n)

/-- If `4K ≤ c + 2` then `(c+2)^K ≤ 2 c^K`. -/
theorem double_of_quadruple (c K : PTm n) (hK : Γ ⊢[PRAAx] le (num 4*K) (succ (succ c))) :
    Γ ⊢[PRAAx] le (pw (succ (succ c)) K) (two*pw c K) := by
  refine Common.mul_cancel_le (Common.one_le_succ (succ c)) ?_
  ipra_le! with [reverse_bernoulli (Γ := Γ) c K, pw_succ (Γ := Γ) (succ (succ c)) K,
    mul_le_mul_right (pw (succ (succ c)) K) hK]

/-- **The power gain.** If `4K ≤ c + 2` then `(c+2)^(K g) ≤ 2^g c^(K g)`. -/
theorem power_gain (c K g : PTm n) (hK : Γ ⊢[PRAAx] le (num 4*K) (succ (succ c))) :
    Γ ⊢[PRAAx] le (pw (succ (succ c)) (K*g)) (pw two g*pw c (K*g)) :=
  le_congr (pw_pow _ K g)
    ((pw_mul_bases two (pw c K) g).eqTrans (congrMul (.eqRefl _) (pw_pow c K g)))
    (pw_le_pw g (double_of_quadruple c K hK))

/-! ### The parameters of the search -/

/-- The block length `K = 12 M E 2^(5τ) + 1`. -/
def blockLength (M E τ : PTm n) : PTm n := succ (num 12*(M*E*pw two (num 5*τ)))

theorem block_positive (M E τ : PTm n) : Γ ⊢[PRAAx] le one (blockLength M E τ) :=
  Common.one_le_succ _

theorem block_pays (M E τ : PTm n) :
    Γ ⊢[PRAAx] le (num 12*(M*E*pw two (num 5*τ))) (blockLength M E τ) :=
  le_succ_self _

/-- `4K ≤ (4K) + 2`. -/
theorem quadruple_fits (K : PTm n) : Γ ⊢[PRAAx] le (num 4*K) (succ (succ (num 4*K))) :=
  le_trans (le_succ_self _) (le_succ_self _)

/-- The gain of the chosen walk: `(4K+2)^(K·5τ) ≤ 2^(5τ) (4K)^(K·5τ)`. -/
theorem walk_gain (K τ : PTm n) :
    Γ ⊢[PRAAx] le (pw (succ (succ (num 4*K))) (K*(num 5*τ)))
      (pw two (num 5*τ)*pw (num 4*K) (K*(num 5*τ))) :=
  power_gain (num 4*K) K (num 5*τ) (quadruple_fits K)

/-! ### The gap and the two payments -/

/-- **The gap.** `E·G < F`, `Y ≤ G·X` and `1 ≤ X` give `3·(E·Y) < 3·X·F`. -/
theorem gap_arith (E F G X Y : PTm n) (hY : Γ ⊢[PRAAx] le Y (G*X)) (hX : Γ ⊢[PRAAx] le one X)
    (hgap : Γ ⊢[PRAAx] lt (E*G) F) :
    Γ ⊢[PRAAx] lt (num 3*(E*Y)) (num 3*X*F) := by
  ipra_le! with [mul_le_mul_left E hY,
    (mul_le_mul_right X hgap : Γ ⊢[PRAAx] le (succ (E*G)*X) (F*X)), hX]

/-- **The slope payment.** `40·τ·(4K+2) ≤ 48·K·5τ` for `K ≥ 1`. -/
theorem slope_arith (K τ : PTm n) (hK : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] le ((one*(num 40*one))*τ*succ (succ (num 4*K))) ((K*(num 5*τ))*(num 24*two)) := by
  ipra_le! with [mul_le_mul_right τ hK]

/-- **The remainder payment.** -/
theorem remainder_arith (M E G K τ X Y : PTm n) (hY : Γ ⊢[PRAAx] le Y (G*X))
    (hQ : Γ ⊢[PRAAx] le (num 12*(M*E*G)) K) (hK : Γ ⊢[PRAAx] le one K)
    (hτ : Γ ⊢[PRAAx] le one τ) :
    Γ ⊢[PRAAx] le
      ((one*(num 40*one))*(M*succ (num 5)*succ (num 5)*(one*(num 40*one))*succ (num 5))*
        (E*succ (succ (num 4*K)))*Y)
      (num 3*(((K*(num 5*τ))*(num 24*two))*((K*(num 5*τ))*(num 24*two)))*X) := by
  ipra_le! with [
    mul_le_mul_left (M*E) (Common.mul_le_mul
      (by ipra_le! with [hK] : Γ ⊢[PRAAx] le (succ (succ (num 4*K))) (num 6*K)) hY),
    mul_le_mul_right (K*X) hQ,
    mul_le_mul_left (K*K*X) (Common.one_le_mul _ _ hτ hτ)]

#print axioms power_gain
#print axioms gap_arith
#print axioms remainder_arith

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHLargeValuePower
