import IPRADerivations.AnalyticNumberTheory.GRH.Completion.LargeValueSearch
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.LogDerivGermPoint

/-!
# The large value read on a germ of the logarithmic derivative

Notation of `LargeValueSearch` and `LogDerivGermPoint`. At a point `z` where the search of
`LargeValueSearch.large_log_deriv` stops we know a margin `|P(z)| ≥ U/V` and a large value
`|P'(z)/P(z)| ≥ x + 1`. The germ table

    germTable C d K (1/P(z))

(the table of `P'·r₀·Σ_{m ≤ K}(1 - P·r₀)^m` with the reference value `r₀ = 1/P(z)`, a polynomial
table in the canonical germ format of `LogDerivGermPoint.germ_coefficients`) takes at `z` a value
within `S·V/2^(K+1)` of `P'(z)/P(z)` if `|P'(z)| ≤ S` (`LogDerivGermPoint.point_error`, with
`|1 - P(z)·r₀| = 0`). Hence:

* `germ_large_at`: if `|P(z)| ≥ U/V` (`U ≥ 1`), `|P'(z)| ≤ S`, `|P'(z)/P(z)| ≥ x+1` and
  `S·V ≤ 2^(K+1)`, then `|germTable C d K (1/P(z)) (z)| ≥ x`.
* `germ_large_of_search`: the same at the search index of `large_log_deriv`, with the margin
  `(u c^N)/(v (c+2)^N)` and the threshold `A = x + 1`.

Not proved here: the slope cap `|P'(z)| ≤ S` and the precision `S·V ≤ 2^(K+1)` are hypotheses
(the slope cap follows from a disk cap by `LogDerivGermCauchy.disk_slope`). Above all, the germ
here is a germ of `P'/P` for the evaluator table `P`, not the germ `Q` of the continued transform
that `OffAxisTest.germTest` reads: identifying `Q` with a combination of such germs, and bounding
the other terms of that combination, is open.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.LargeValueGerm

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEuclideanResidualRadius (coefficientBounds)
open GaussianRationalDistanceOrder (distance_radius_mono)
open GaussianRationalHorner (evaluate positive_product qmul qzero)
open GaussianRationalLowerBounds (lower reciprocal_identity_of_lower)
open GaussianRationalLowerWithError (lower_after_error)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalReciprocal (bound_congr qone reciprocal)
open LargeValueChain (logDeriv chainData)
open LargeValueSearch (largeIndex large_log_deriv)
open LargeValueStep (lower_weaken)
open LogDerivGermPoint (germTable point_error)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `1 - v·(1/v) = 0` when `v·(1/v) = 1`. -/
theorem defect_zero (v : PTm n) (unitEq : Γ ⊢[PRAAx] qmul v (reciprocal v) ≐ qone) :
    Γ ⊢[PRAAx] qzero ≐ qsub qone (qmul v (reciprocal v)) := by
  ipra_gauss_eq with [unitEq]

theorem le_mul_mono_left {U V : PTm n} (hU : Γ ⊢[PRAAx] le one U) : Γ ⊢[PRAAx] le V (U*V) :=
  le_congr (one_mul V) (.eqRefl _) (mul_le_mul_right V hU)

/-- **The germ at a point with a large logarithmic derivative.** -/
theorem germ_large_at (C d K z U V S x : PTm n) (hP : Γ ⊢[PRAAx] length C ≐ succ d)
    (hd : Γ ⊢[PRAAx] le one d) (hU : Γ ⊢[PRAAx] le one U) (hV : Γ ⊢[PRAAx] le one V)
    (margin : Γ ⊢[PRAAx] lower (evaluate C z) U V)
    (slope : Γ ⊢[PRAAx] bounded (GaussianRationalHornerDerivative.evaluate C z) S one)
    (big : Γ ⊢[PRAAx] lower (logDeriv C z) (x+one) one)
    (prec : Γ ⊢[PRAAx] le (S*V) (unit (succ K))) :
    Γ ⊢[PRAAx] lower (evaluate (germTable C d K (reciprocal (evaluate C z))) z) x one := by
  have guard : Γ ⊢[PRAAx] lower (evaluate C z) one V :=
    lower_weaken _ one V U V hV hV (le_congr (one_mul V).eqSymm (.eqRefl _) (le_mul_mono_left hU))
      margin
  have unitEq := reciprocal_identity_of_lower (evaluate C z) U V hU hV margin
  have small : Γ ⊢[PRAAx] bounded (qsub qone (qmul (evaluate C z) (reciprocal (evaluate C z))))
      one two :=
    bound_congr (defect_zero _ unitEq) (.eqRefl _) (.eqRefl _)
      (GaussianMonicResidualRadius.zero_bounded one two Common.one_le_two)
  have err := point_error C d K (reciprocal (evaluate C z)) z V S hP hd hV guard small slope
  have near : Γ ⊢[PRAAx] distanceBounded (logDeriv C z)
      (evaluate (germTable C d K (reciprocal (evaluate C z))) z) one one :=
    distance_radius_mono _ _ _ _ _ _ (unit_positive (succ K)) (le_refl one)
      (le_congr (Common.mul_one_right _).eqSymm (one_mul _).eqSymm prec) err
  exact lower_after_error _ _ x one one (le_refl one) (le_refl one) big near

/-- **The germ at the search index.** Under the hypotheses of
`LargeValueSearch.large_log_deriv` with the threshold `thr(x) = A + 1`, a slope cap `S` at the
found node and `S·v(c+2)^N ≤ 2^(K+1)`, the germ table about the found node `z_k`, with reference
value `1/P(z_k)`, has norm at least `A` at `z_k`. -/
theorem germ_large_of_search (table thr : PTm 1) (point : PTm 2)
    (M p a b c u v N e f x d K S A : PTm n)
    (hC : Γ ⊢[PRAAx] coefficientBounds (inst1 table x) M)
    (hP : Γ ⊢[PRAAx] length (inst1 table x) ≐ succ d) (hd : Γ ⊢[PRAAx] le one d)
    (hu : Γ ⊢[PRAAx] le one u) (hv : Γ ⊢[PRAAx] le one v) (hc : Γ ⊢[PRAAx] le one c)
    (hb : Γ ⊢[PRAAx] le one b) (hf : Γ ⊢[PRAAx] le one f)
    (hA : Γ ⊢[PRAAx] inst1 thr x ≐ A+one)
    (chain : Γ ⊢[PRAAx] chainData point p a b N x)
    (start : Γ ⊢[PRAAx] lower (evaluate (inst1 table x) (inst2 point zero x)) u v)
    (small : Γ ⊢[PRAAx] bounded (evaluate (inst1 table x) (inst2 point N x)) e f)
    (gap : Γ ⊢[PRAAx] lt (e*(v*pw (succ (succ c)) N)) (u*pw c N*f))
    (slopePay : Γ ⊢[PRAAx] le (a*inst1 thr x*succ (succ c)) b)
    (remainderPay : Γ ⊢[PRAAx]
      le (a*(M*succ p*succ p*a*succ p)*(v*succ (succ c))*pw (succ (succ c)) N)
        (u*(b*b)*pw c N))
    (slope : Γ ⊢[PRAAx] bounded (GaussianRationalHornerDerivative.evaluate (inst1 table x)
      (inst2 point (largeIndex table thr point N x) x)) S one)
    (prec : Γ ⊢[PRAAx] le (S*(v*pw (succ (succ c)) N)) (unit (succ K))) :
    Γ ⊢[PRAAx] lt (largeIndex table thr point N x) N ⋏
      lower (evaluate (germTable (inst1 table x) d K
          (reciprocal (evaluate (inst1 table x) (inst2 point (largeIndex table thr point N x) x))))
        (inst2 point (largeIndex table thr point N x) x)) A one := by
  have r := large_log_deriv table thr point M p a b c u v N e f x hC hu hv hc hb hf chain start
    small gap slopePay remainderPay
  have hc₂ : Γ ⊢[PRAAx] le one (succ (succ c)) := Common.one_le_succ (succ c)
  exact .andI r.andE₁
    (germ_large_at _ d K _ (u*pw c N) (v*pw (succ (succ c)) N) S A hP hd
      (positive_product _ _ hu (pw_one_le hc N)) (positive_product _ _ hv (pw_one_le hc₂ N))
      r.andE₂.andE₁ slope
      (GaussianRationalLowerBounds.lower_congr (.eqRefl _) hA (.eqRefl _) r.andE₂.andE₂) prec)

#print axioms germ_large_at
#print axioms germ_large_of_search

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.LargeValueGerm
