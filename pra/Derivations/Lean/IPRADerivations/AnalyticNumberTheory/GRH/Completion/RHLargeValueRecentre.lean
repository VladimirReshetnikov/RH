import IPRADerivations.Analysis.Polynomials.Evaluation.GaussianPolynomialDisk
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrincipalPoleChart
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.LargeValueChain
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderChartDerivativeTransport
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics
import IPRADerivations.Foundations.PowerTactics

/-!
# The principal table recentred at a point of its inner disk

`PrincipalTaylorSplit.source q J k` is the stored Taylor table `P` of `(s - 1)·L(s, χ₀)` in the
evaluator chart of `J`: `P(z)` is the value at `s = A_J + z`, `A_J = anchor J = 1024 (J+12)²`, and
the stage-independent cap `|P(z)| ≤ normCap q J` holds on the inner disk `|z| ≤ (8A_J - 3)/8`
(`PrincipalRightUniformDerivative.scheduled_bound`). A node of the report scan has a coordinate
`z` of norm about `A_J`, so a search that evaluates a table on a disk about the origin of its
coordinate cannot use `P` itself. This module recentres the table by the exact Taylor shift
`GaussianRationalTranslation.translated`:

  `recentredTable q J k c (w) = P(c + w)`              (`recentred_evaluation`).

Proved, for every modulus `q`, chart `J`, stage `k` and centre `c` (arbitrary terms):

* `recentred_length`, `recentred_degree`, `recentred_canonical`: the length is `horizon q J k + 1`,
  the degree is at least `1`, the coefficients are canonical;
* `recentred_evaluation`, `recentred_derivative`, `recentred_log_deriv`: the value, the derivative
  and the logarithmic derivative of the recentred table at `w` are those of `P` at `c + w`
  (exact identities; the second is `PrimeRemainderChartDerivativeTransport.translated_derivative`);
* `point_inner`: if `|c| ≤ Rc/S`, `|w| ≤ Rw/S` and `(Rc + Rw)/S ≤ (8A_J - 3)/8`, then `c + w` lies
  in the inner disk;
* `recentred_cap`: under the same two hypotheses on `c`, the disk cap
  `|recentredTable q J k c (w)| ≤ normCap q J` for `|w| ≤ Rw/S`
  (`FinitePolePilotChain.diskCap`, the cap format of the large-value search).

The inner disk reaches the real abscissa `3/8` only: about a point `1 + it` the cap is available on
a disk of radius less than `5/8`, not `2`.

Not proved here: nothing is assumed beyond the displayed hypotheses (`1 ≤ q`, `1 ≤ S`, the bound
on the centre and the fit of the radii).
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHLargeValueRecentre

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianRationalHorner (evaluate qadd qadd_canonical)
open GaussianRationalMetric (bounded)
open GaussianRationalQuotientPerturbation (quotient)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalTranslation (translated translated_length translated_canonical
  translation_evaluation subst_translated)
open GaussianPolynomialDisk (diskCap)
open LargeValueChain (logDeriv)
open PrimeRemainderChartCenter (scheduled_degree_positive)
open PrimeRemainderChartDerivativeTransport (translated_derivative)
open PrincipalPoleChart (eight_positive subst_normCap subst_innerNumerator)
open PrincipalRightUniformDerivative (innerNumerator normCap scheduled_bound)
open PrincipalTaylorSplit (source source_length)
open QuadraticTaylorSplit (horizon)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The principal table recentred at `c`: `w ↦ P(c + w)`, `P = source q J k`. -/
def recentredTable (q J k c : PTm n) : PTm n := translated (source q J k) (horizon q J k) c
ipra_subst recentredTable [subst_translated, PrincipalTaylorSplit.subst_source,
  QuadraticTaylorSplit.subst_horizon]

theorem recentred_length (q J k c : PTm n) :
    Γ ⊢[PRAAx] length (recentredTable q J k c) ≐ succ (horizon q J k) := translated_length _ _ _

theorem recentred_degree (q J k : PTm n) : Γ ⊢[PRAAx] le one (horizon q J k) := scheduled_degree_positive q J k

theorem recentred_canonical (q J k c : PTm n) :
    Γ ⊢[PRAAx] GaussianRationalSyntheticDivision.canonicalCoefficients (recentredTable q J k c) := translated_canonical _ _ _

/-- `recentredTable q J k c (w) = P(c + w)`. -/
theorem recentred_evaluation (q J k c w : PTm n) :
    Γ ⊢[PRAAx] evaluate (recentredTable q J k c) w ≐ evaluate (source q J k) (qadd c w) := translation_evaluation _ _ _ _ (source_length q J k)

/-- The derivative of the recentred table at `w` is `P'(c + w)`. -/
theorem recentred_derivative (q J k c w : PTm n) :
    Γ ⊢[PRAAx] GaussianRationalHornerDerivative.evaluate (recentredTable q J k c) w ≐
      GaussianRationalHornerDerivative.evaluate (source q J k) (qadd c w) := translated_derivative _ _ _ _ (source_length q J k) (recentred_degree q J k)

/-- The logarithmic derivative of the recentred table at `w` is `P'/P` at `c + w`. -/
theorem recentred_log_deriv (q J k c w : PTm n) :
    Γ ⊢[PRAAx] logDeriv (recentredTable q J k c) w ≐ logDeriv (source q J k) (qadd c w) := by
  change Γ ⊢[PRAAx] quotient _ _ ≐ quotient _ _
  ipra_congr (quotient (var 0) (var 1) : PTm 2) with [recentred_derivative q J k c w, recentred_evaluation q J k c w]

/-- If `|c| ≤ Rc/S`, `|w| ≤ Rw/S` and `(Rc + Rw)/S ≤ (8A_J - 3)/8`, the point `c + w` lies in the
inner disk of the evaluator chart. -/
theorem point_inner (J c w Rc Rw S : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (hc : Γ ⊢[PRAAx] bounded c Rc S) (hw : Γ ⊢[PRAAx] bounded w Rw S)
    (fit : Γ ⊢[PRAAx] le ((Rc+Rw)*num 8) (innerNumerator J*S)) :
    Γ ⊢[PRAAx] bounded (qadd c w) (innerNumerator J) (num 8) :=
  bounded_radius_mono _ _ _ _ _ hS eight_positive fit (GaussianRationalPowerDifference.bounded_sum_same _ _ _ _ _ hS hc hw)

/-- The cap at one point of the recentred disk. -/
theorem recentred_cap_point (q J k c w Rc Rw S : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hS : Γ ⊢[PRAAx] le one S) (hc : Γ ⊢[PRAAx] bounded c Rc S)
    (fit : Γ ⊢[PRAAx] le ((Rc+Rw)*num 8) (innerNumerator J*S))
    (hw : Γ ⊢[PRAAx] bounded w Rw S) :
    Γ ⊢[PRAAx] bounded (evaluate (recentredTable q J k c) w) (normCap q J) one :=
  bound_congr (recentred_evaluation q J k c w).eqSymm (.eqRefl _) (.eqRefl _) (scheduled_bound q J k _ hq (point_inner J c w Rc Rw S hS hc hw fit) (qadd_canonical _ _))

/-- **The cap of the recentred table.** If `|c| ≤ Rc/S` and `(Rc + Rw)/S ≤ (8A_J - 3)/8`, then
`|P(c + w)| ≤ normCap q J` for every `w` with `|w| ≤ Rw/S`. -/
theorem recentred_cap (q J k c Rc Rw S : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hS : Γ ⊢[PRAAx] le one S) (hc : Γ ⊢[PRAAx] bounded c Rc S)
    (fit : Γ ⊢[PRAAx] le ((Rc+Rw)*num 8) (innerNumerator J*S)) :
    Γ ⊢[PRAAx] diskCap (recentredTable q J k c) Rw S (normCap q J) one := by
  unfold diskCap; ipra_enter [hw] with [hq, hS, hc, fit] using [subst_recentredTable, subst_normCap, subst_innerNumerator, PTm.subst_num]
  exact recentred_cap_point _ _ _ _ (var 0) _ _ _ hq hS hc fit hw

#print axioms recentred_log_deriv
#print axioms recentred_cap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHLargeValueRecentre
