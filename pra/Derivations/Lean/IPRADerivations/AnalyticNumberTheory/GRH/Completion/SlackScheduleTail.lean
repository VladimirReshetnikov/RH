import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SlackScheduleProgram
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SlackScheduleFactorial
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.KernelNodesIdentity

/-!
# The Taylor tail of the truncated exponential at the node orders of the slack schedule

Notation as in `KernelNodesIdentity`: `E_K(q) = ∑_{l<K} q^l/l!` (`truncatedExp q K`) for a Gaussian
rational `q`. Proved here, as object derivations for free terms:

* `tail_dyadic`: for `|q| ≤ U` (`bounded q U one`, `U` a natural number term) and `16 U ≤ K`,
  the finite tail `∑_{K ≤ l < K+k} q^l/l!` (`GaussianRationalExponentialTail.tail q K k`) has
  modulus at most `2 · 2^-K`, for every `k`. It is the Euclidean bound of the tail by its natural
  majorant `∑ U^l/l!` (`GaussianRationalExponentialTail.tail_bound`) and
  `SlackScheduleFactorial.tail_numerator_dyadic`;
* `taylor_tail`: the same as `|E_(K+k)(q) - E_K(q)| ≤ 2 · 2^-K` (finite sums only: no
  exponential function is used);
* `taylor_tail_precision`: `|E_(K+k)(q) - E_K(q)| ≤ 2^-s` when `16 U + s + 1 ≤ K`;
* `schedule_node_tail`: on the schedule with the slack `taylorSlack cap g ℓ`, at every stage `t`,
  every demand `k` of the stage `t+1`, every `j ≤ d'` and every `q` with `|q| ≤ R`
  (`R = 32 τ + k + 2 ⌈u₀/v₀⌉`, `SlackScheduleProgram.taylorRadius`), the truncated exponential of
  the node row of degree `j`, of order `K_j = (d+1) ∸ j`, is within `2^-s` of every longer truncation
  `E_(K_j + k')(q)`, at the precision `s = (k+3) + (d'+1) + ℓ(x)` of the node rows
  (`SlackScheduleProgram.nodePrecision`). This combines `taylor_tail_precision` with the degree gap
  `SlackScheduleProgram.order_gap`.

The hypothesis is `|q| ≤ U` for complex `q`, so nonnegativity of the argument is not needed. The
threshold is `16 U`, not the `6 U` of the analytic estimate `U^K/K! ≤ (eU/K)^K`: see
`SlackScheduleFactorial`.

Not proved here: the displayed hypotheses (`|q| ≤ U` and the order condition; on the schedule,
`|q| ≤ R` and `j ≤ d'`). In particular it is not proved here that the half Taylor arguments
`a_i/2` of the nodes of the window of the stage `t+1` satisfy `|a_i/2| ≤ R`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SlackScheduleTail

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalPolynomialExponential (factorial_positive)
open GaussianRationalExponentialTail (tail_bound prefix_difference)
open ActualScheduleClock (demand degreeProgram)
open KernelNodesIdentity (truncatedExp)
open SlackScheduleProgram (taylorSlack taylorRadius nodePrecision order_gap)
open SlackScheduleFactorial (tail_numerator_dyadic)
open PrimeRemainderDyadicLaplaceQuadrature (Grid)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

/-- `|∑_{K ≤ l < K+k} q^l/l!| ≤ 2 · 2^-K` for `|q| ≤ U` and `16 U ≤ K`. -/
theorem tail_dyadic (q U K k : PTm n) (hq : Γ ⊢[PRAAx] bounded q U one)
    (hK : Γ ⊢[PRAAx] le (num 16*U) K) :
    Γ ⊢[PRAAx] bounded (GaussianRationalExponentialTail.tail q K k) two (pw two K) :=
  bounded_radius_mono _ _ _ _ _ (factorial_positive _) (pw_one_le Common.one_le_two K)
    (tail_numerator_dyadic U K k hK) (tail_bound q K U k hq)

/-- `|E_(K+k)(q) - E_K(q)| ≤ 2 · 2^-K` for `|q| ≤ U` and `16 U ≤ K`. -/
theorem taylor_tail (q U K k : PTm n) (hq : Γ ⊢[PRAAx] bounded q U one)
    (hK : Γ ⊢[PRAAx] le (num 16*U) K) :
    Γ ⊢[PRAAx] distanceBounded (truncatedExp q (K+k)) (truncatedExp q K) two (pw two K) :=
  bound_congr (prefix_difference q K k).eqSymm (.eqRefl _) (.eqRefl _) (tail_dyadic q U K k hq hK)

/-- `|E_(K+k)(q) - E_K(q)| ≤ 2^-s` for `|q| ≤ U` and `16 U + s + 1 ≤ K`. -/
theorem taylor_tail_precision (q U K s k : PTm n) (hq : Γ ⊢[PRAAx] bounded q U one)
    (hK : Γ ⊢[PRAAx] le (num 16*U+s+one) K) :
    Γ ⊢[PRAAx] distanceBounded (truncatedExp q (K+k)) (truncatedExp q K) one (unit s) := by
  have h16 : Γ ⊢[PRAAx] le (num 16*U) K := le_trans (by ipra_le 𝔞 s+1) hK
  have t := taylor_tail q U K k hq h16
  have r : Γ ⊢[PRAAx] le (pw two (succ s)) (pw two K) :=
    pw_le_pw_exp Common.one_le_two (by ipra_le sl hK+16*𝔞 U)
  have radius : Γ ⊢[PRAAx] le (two*unit s) (one*pw two K) :=
    le_congr ((pw_succ two s).eqTrans (mul_comm _ _)) (one_mul _).eqSymm r
  exact bounded_radius_mono _ _ _ _ _ (pw_one_le Common.one_le_two K) (unit_positive s) radius t

/-- On the slack schedule: for `j ≤ d'` and `|q| ≤ R`, the truncation of order `K_j = (d+1) ∸ j`
of the exponential series at `q` is within `2^-s` of every longer truncation. -/
theorem schedule_node_tail (cap : PTm 2) (g : Grid) (ℓ : PTm 1) (t k x j q k' : PTm n)
    (hj : Γ ⊢[PRAAx] lt j (succ (inst3 degreeProgram (succ t) k x)))
    (hq : Γ ⊢[PRAAx] bounded q (taylorRadius cap g t k x) one) :
    Γ ⊢[PRAAx] distanceBounded
      (truncatedExp q (monus (succ (inst3 degreeProgram t (ap3 (demand cap (taylorSlack cap g ℓ)) t k x) x)) j+k'))
      (truncatedExp q (monus (succ (inst3 degreeProgram t (ap3 (demand cap (taylorSlack cap g ℓ)) t k x) x)) j))
      one (unit (nodePrecision ℓ k (inst3 degreeProgram (succ t) k x) x)) :=
  taylor_tail_precision q _ _ _ k' hq (order_gap cap g ℓ t k x j hj)

#print axioms tail_dyadic
#print axioms taylor_tail
#print axioms taylor_tail_precision
#print axioms schedule_node_tail

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SlackScheduleTail
