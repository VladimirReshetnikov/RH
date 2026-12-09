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
  have e₁ : Γ ⊢[PRAAx] pw c zero*succ (succ c)+(zero+zero)*pw (succ (succ c)) zero ≐
      one*succ (succ c)+zero*pw (succ (succ c)) zero :=
    congrAdd (congrMul (pw_zero c) (.eqRefl _)) (congrMul (add_zero zero) (.eqRefl _))
  have e₂ : Γ ⊢[PRAAx] one*succ (succ c)+zero*pw (succ (succ c)) zero ≐ succ (succ c) := by
    ipra_ring
  exact le_congr (pw_one (succ (succ c))).eqSymm (e₁.eqTrans e₂).eqSymm (le_refl _)

theorem reverse_step {c j : PTm n}
    (ih : Γ ⊢[PRAAx] le (pw (succ (succ c)) (succ j))
      (pw c j*succ (succ c)+(j+j)*pw (succ (succ c)) j)) :
    Γ ⊢[PRAAx] le (pw (succ (succ c)) (succ (succ j)))
      (pw c (succ j)*succ (succ c)+(succ j+succ j)*pw (succ (succ c)) (succ j)) := by
  have base : Γ ⊢[PRAAx] le c (succ (succ c)) := le_trans (le_succ_self c) (le_succ_self (succ c))
  have mono : Γ ⊢[PRAAx] le (pw c j) (pw (succ (succ c)) j) := pw_le_pw j base
  have step1 := mul_le_mul_right (succ (succ c)) ih
  have mono2 := mul_le_mul_left (two*succ (succ c)) mono
  have e₂ : Γ ⊢[PRAAx] (succ j+succ j)*pw (succ (succ c)) (succ j) ≐
      (succ j+succ j)*(pw (succ (succ c)) j*succ (succ c)) :=
    congrMul (.eqRefl _) (pw_succ (succ (succ c)) j)
  have clean : Γ ⊢[PRAAx] le (pw (succ (succ c)) (succ j)*succ (succ c))
      (pw c j*c*succ (succ c)+(succ j+succ j)*pw (succ (succ c)) (succ j)) := by
    ipra_le! with [step1, mono2, e₂]
  exact le_congr (pw_succ _ _).eqSymm
    (congrAdd (congrMul (pw_succ c j).eqSymm (.eqRefl _)) (.eqRefl _)) clean

/-- Variables: `0 = j` (induction), `1 = c`. -/
private abbrev reverseF : Fm PTm 2 :=
  le (pw (succ (succ (var 1))) (succ (var 0)))
    (pw (var 1) (var 0)*succ (succ (var 1))+(var 0+var 0)*pw (succ (succ (var 1))) (var 0))

private theorem reverse₀ : ([] : List (Fm PTm 2)) ⊢[PRAAx] reverseF := by
  refine ind _ (le_QF _ _) ?_ ?_
  · pw_subst
    exact reverse_base _
  · pw_subst
    exact reverse_step Prf.hyp0

/-- **Reverse Bernoulli.** `(c+2)^(j+1) ≤ c^j (c+2) + 2j (c+2)^j`. -/
theorem reverse_bernoulli (c j : PTm n) :
    Γ ⊢[PRAAx] le (pw (succ (succ c)) (succ j))
      (pw c j*succ (succ c)+(j+j)*pw (succ (succ c)) j) := by
  simpa using inst (Γ := Γ) reverse₀ (![j, c] : Fin 2 → PTm n)

/-- If `4K ≤ c + 2` then `(c+2)^K ≤ 2 c^K`. -/
theorem double_of_quadruple (c K : PTm n) (hK : Γ ⊢[PRAAx] le (num 4*K) (succ (succ c))) :
    Γ ⊢[PRAAx] le (pw (succ (succ c)) K) (two*pw c K) := by
  have claim := reverse_bernoulli (Γ := Γ) c K
  have e := pw_succ (Γ := Γ) (succ (succ c)) K
  have m := mul_le_mul_right (pw (succ (succ c)) K) hK
  have hs : Γ ⊢[PRAAx] le one (succ (succ c)) := Common.one_le_succ _
  refine Common.mul_cancel_le hs ?_
  ipra_le! with [claim, e, m]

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
  have h₁ := mul_le_mul_left E hY
  have h₂ : Γ ⊢[PRAAx] le (succ (E*G)*X) (F*X) := mul_le_mul_right X hgap
  ipra_le! with [h₁, h₂, hX]

/-- **The slope payment.** `40·τ·(4K+2) ≤ 48·K·5τ` for `K ≥ 1`. -/
theorem slope_arith (K τ : PTm n) (hK : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] le ((one*(num 40*one))*τ*succ (succ (num 4*K))) ((K*(num 5*τ))*(num 24*two)) := by
  have h := mul_le_mul_right τ hK
  ipra_le! with [h]

/-- **The remainder payment.** -/
theorem remainder_arith (M E G K τ X Y : PTm n) (hY : Γ ⊢[PRAAx] le Y (G*X))
    (hQ : Γ ⊢[PRAAx] le (num 12*(M*E*G)) K) (hK : Γ ⊢[PRAAx] le one K)
    (hτ : Γ ⊢[PRAAx] le one τ) :
    Γ ⊢[PRAAx] le
      ((one*(num 40*one))*(M*succ (num 5)*succ (num 5)*(one*(num 40*one))*succ (num 5))*
        (E*succ (succ (num 4*K)))*Y)
      (num 3*(((K*(num 5*τ))*(num 24*two))*((K*(num 5*τ))*(num 24*two)))*X) := by
  have h46 : Γ ⊢[PRAAx] le (succ (succ (num 4*K))) (num 6*K) := by ipra_le! with [hK]
  have h₁ := mul_le_mul_left (M*E) (Common.mul_le_mul h46 hY)
  have h₂ := mul_le_mul_right (K*X) hQ
  have hττ : Γ ⊢[PRAAx] le one (τ*τ) := Common.one_le_mul _ _ hτ hτ
  have h₃ := mul_le_mul_left (K*K*X) hττ
  ipra_le! with [h₁, h₂, h₃]

#print axioms power_gain
#print axioms gap_arith
#print axioms remainder_arith

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHLargeValuePower
