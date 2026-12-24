import IPRADerivations.Combinatorics.NewtonBernoulli
import IPRADerivations.Combinatorics.BellBounds
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.ScaledSumOrder
import IPRADerivations.Foundations.DyadicGain
import IPRADerivations.Foundations.PowerTactics

/-! # A dyadic size bound for the two Newton sums

For a < N and N, k+1 ≤ w every sampled base is at most w².
Summing each binomial row exactly leaves just k+1 rows to price.
The estimate also accommodates an additive correction of size two. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.Combinatorics.NewtonBernoulli

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Combinatorics.BellBounds (cB inst2_c sum_binom)
open LeanProofs.IPRA.Combinatorics.Binomial (binom)
open LeanProofs.IPRA.Foundations.DyadicGain (amplitude_absorb)
open LeanProofs.IPRA.Foundations.NaturalDistance (absd_le)
open LeanProofs.IPRA.IntOrder (zabs)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N k a w i j : PTm n}

private theorem cell_bound (p : PTm n)
    (ha : Γ ⊢[PRAAx] lt a N) (hN : Γ ⊢[PRAAx] le N w)
    (hk : Γ ⊢[PRAAx] le (succ k) w) (hj : Γ ⊢[PRAAx] le j k)
    (hi : Γ ⊢[PRAAx] lt i (succ j)) :
    Γ ⊢[PRAAx] le (cell p N k a j i) (pw (w*w) k * binom j i) := by
  have step := le_trans hi (le_trans (Order.succ_le_succ hj) hk)
  have base : Γ ⊢[PRAAx] le (a + i*N) (w*w) :=
    le_trans (by ipra_le sl (le_of_lt ha)) (Common.mul_le_mul step hN)
  exact mul_le_mul_right _ (le_congr (.eqRefl _) (one_mul _)
    (Common.mul_le_mul (Common.eqb_le_one (par i) p) (pw_le_pw k base)))

theorem row_bound (p : PTm n)
    (ha : Γ ⊢[PRAAx] lt a N) (hN : Γ ⊢[PRAAx] le N w)
    (hk : Γ ⊢[PRAAx] le (succ k) w) (hj : Γ ⊢[PRAAx] le j k) :
    Γ ⊢[PRAAx] le (row p N k a j) (pw (w*w) k * pw two k) := by
  refine le_trans (sum_le_scaled_sum cellBody cB (pw (w*w) k)
    (succ j) (pairT (parameters p N k a) j) j ?_) ?_
  · ipra_enter [hi] with [ha,hN,hk,hj] using [subst_parameters]
    rw [inst2_c]
    exact le_congr (cell_at _ _ _ _ _ _).eqSymm (.eqRefl _) (cell_bound _ ha hN hk hj hi)
  · exact mul_le_mul_left _
      (le_congr (sum_binom j).eqSymm (.eqRefl _) (pw_le_pw_exp Common.one_le_two hj))

theorem part_bound (p : PTm n)
    (ha : Γ ⊢[PRAAx] lt a N) (hN : Γ ⊢[PRAAx] le N w)
    (hk : Γ ⊢[PRAAx] le (succ k) w) :
    Γ ⊢[PRAAx] le (part p N k a)
      (succ k * (fact (succ k) * (pw (w*w) k * pw two k))) := by
  refine sum_le_uniform_bound rowBody ?_
  ipra_enter [hj] with [ha,hN,hk] using [subst_parameters,fact]
  refine le_congr (row_at _ _ _ _ _).eqSymm (.eqRefl _) (Common.mul_le_mul ?_ ?_)
  · exact Division.quo_le_self (.eqRefl _)
  · exact row_bound _ ha hN hk (Common.le_of_lt_succ hj)

/-- The unrounded dyadic estimate has exponent 3w²+2w. -/
theorem beta_bound (ha : Γ ⊢[PRAAx] lt a N) (hN : Γ ⊢[PRAAx] le N w)
    (hk : Γ ⊢[PRAAx] le (succ k) w) :
    Γ ⊢[PRAAx] le (zabs (beta N k a)) (pw two (num 3*(w*w) + two*w)) := by
  have kw := le_trans (le_succ_self k) hk
  have size := amplitude_absorb (Γ := Γ) w
  have count := le_trans hk size
  have pos := pw_one_le (Γ := Γ) Common.one_le_two w
  have fac : Γ ⊢[PRAAx] le (fact (succ k)) (pw (pw two w) w) := by
    refine le_trans (prod_le_pow_of_bounded (succ (var 0)) zero (succ k) (pw two w) ?_)
      (pw_le_pw_exp pos hk)
    ipra_enter [hi] with [count]
    simpa [inst2] using le_trans hi count
  have sample := le_trans (pw_le_pw k (Common.mul_le_mul size size))
    (pw_le_pw_exp (Common.one_le_mul _ _ pos pos) kw)
  have rows := Common.mul_le_mul sample (pw_le_pw_exp Common.one_le_two kw)
  have total := Common.mul_le_mul count (Common.mul_le_mul fac rows)
  have side (p : PTm n) := le_trans (part_bound p ha hN hk) total
  refine le_congr (.eqRefl _) ?_ (absd_le
    (le_trans (side zero) (le_add_left _ (part one N k a)))
    (le_trans (side one) (le_add_left _ (part zero N k a))))
  ipra_pow_eq

theorem beta_room (ha : Γ ⊢[PRAAx] lt a N) (hN : Γ ⊢[PRAAx] le N w)
    (hk : Γ ⊢[PRAAx] le (succ k) w) (hw : Γ ⊢[PRAAx] le (num 4) w) :
    Γ ⊢[PRAAx] le (zabs (beta N k a) + two) (pw two (num 4 * pw w two)) := by
  let b := num 3*(w*w) + two*w
  have hb := pw_one_le (Γ := Γ) Common.one_le_two b
  have price : Γ ⊢[PRAAx] le (zabs (beta N k a) + two) (pw two b * two * two) := by
    ipra_le sl (beta_bound ha hN hk) + 3 * sl hb + 1
  have ex : Γ ⊢[PRAAx] le (b + two) (num 4 * (w*w)) := by
    unfold b
    ipra_le (𝔞 w + 2) * sl hw + 6
  refine le_trans price (le_congr ?_ ?_ (pw_le_pw_exp Common.one_le_two ex))
  · ipra_pow_eq
  · exact congrAp2 powF (congrMul (.eqRefl _) (by ipra_pow_eq)) (.eqRefl _)

#print axioms row_bound
#print axioms part_bound
#print axioms beta_bound
#print axioms beta_room

end LeanProofs.IPRA.Combinatorics.NewtonBernoulli
