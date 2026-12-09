import IPRADerivations.Analysis.Polynomials.Horner.GaussianRationalContractiveDifference
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalLowerWithError
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalReciprocalLower
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianRationalQuotientPerturbation
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics

/-!
# One step of the large-value search: a tame logarithmic derivative keeps the value away from zero

Let `C` be a coefficient table whose coefficients have norm at most `M`
(`GaussianEuclideanResidualRadius.coefficientBounds C M`), `P(z) = evaluate C z` its Horner value
and `P'(z)` its Horner derivative. Fix a parameter `p` and two points `z`, `w` of the contractive
disk `|z|, |w| ≤ p/(p+1)` with `|w - z| ≤ a/b`.

**The direct route.** `large_quotient`: if `|P(c)| ≤ ε₁/ε₂`, `P(c) ≠ 0` and `|P'(c)| ≥ η₁/η₂`,
then `|P'(c)/P(c)| ≥ (η₁ ε₂)/(η₂ ε₁)` (no root of `P` is used). A small value alone does not give
a large logarithmic derivative at the same point: `P(z) = z² - ε` has `P(0) = -ε` and `P'(0) = 0`.
This is why the search below moves along a chain of points.

**The step.** `step_lower`: write `q = P'(z)/P(z)` (`quotient`). If

    |P(z)| ≥ X/Y,    |q| ≤ A,    a·A·(c+2) ≤ b,    a·K·a·(Y·(c+2)) ≤ X·b²,

where `K = M(p+1)²·a·(p+1)` is the Cauchy constant of the divided difference
(`GaussianRationalContractiveDifference.divided_derivative_bound`), then

    |P(w)| ≥ (X·c)/(Y·(c+2)).

Proof: `P(w) = P(z)·(1 + (w-z)q) + (w-z)(V - P'(z))` with the divided difference `V`
(`value_increment`); `|1 + (w-z)q| ≥ (c+1)/(c+2)` (`unit_factor_lower`), and the second-order
remainder `|(w-z)(V - P'(z))| ≤ a·K·a/b²` is at most `X/(Y(c+2))`. Everything is a finite
statement about Gaussian rationals; the identity is checked by `ipra_gauss_eq`.

Not proved here: nothing beyond the displayed hypotheses.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.LargeValueStep

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (normSq_one oneCode)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianEuclideanResidualRadius (coefficientBounds)
open GaussianRationalContractiveDifference (dividedValue divided_derivative_bound value_increment)
open GaussianRationalDistanceOrder (distance_symmetric)
open GaussianRationalHorner (evaluate positive_product qadd qmul)
open GaussianRationalLowerBounds (lower lower_congr lower_from_representation product_lower
  reciprocal_identity_of_lower)
open GaussianRationalLowerWithError (lower_after_error)
open GaussianRationalMetric (bounded distanceBounded qnegative qsub)
open GaussianRationalQuotientPerturbation (quotient)
open GaussianRationalReciprocal (bound_congr bounded_negative bounded_product qone reciprocal
  normNumerator)
open GaussianRationalReciprocalLower (quotient_lower)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Scalars -/

/-- `|1| ≥ 2/2`. -/
theorem one_lower : Γ ⊢[PRAAx] lower (qone : PTm n) (one+one) two :=
  lower_from_representation qone oneCode one (one+one) two (le_refl one) Common.one_le_two
    (GaussianRationalHorner.ofGaussian_represents _ _ (le_refl _))
    (le_congr (by ipra_ring)
      ((congrMul (.eqRefl (two*two)) normSq_one).eqTrans (by ipra_ring)).eqSymm
      (le_refl (num 4)))

/-- Weaken a lower bound: `|z| ≥ c/d` and `a·d ≤ c·b` give `|z| ≥ a/b`. -/
theorem lower_weaken (z a b c d : PTm n) (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le one d)
    (fit : Γ ⊢[PRAAx] le (a*d) (c*b)) (h : Γ ⊢[PRAAx] lower z c d) :
    Γ ⊢[PRAAx] lower z a b := by
  apply RationalArgmin.transitive (b := GaussianRationalMetric.squaredTolerance c d) _ h
  exact GaussianRationalMetric.comparison_of_cleared _ _ _ _ (b*b) (d*d) (positive_product _ _ hb hb)
    (positive_product _ _ hd hd) (GaussianRationalMetric.squared_tolerance_represents a b hb)
    (GaussianRationalMetric.squared_tolerance_represents c d hd)
    (le_congr (by ipra_ring) (by ipra_ring) (PhiLower.le_mul_mono fit fit))

/-- **A norm bound against a lower bound.** `|q| ≤ a/b`, `|q| ≥ c/d` and `a·d < c·b` derive every
formula. -/
theorem bound_against_lower (q a b c d : PTm n) (φ : Fm PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hd : Γ ⊢[PRAAx] le one d) (hq : Γ ⊢[PRAAx] bounded q a b) (hl : Γ ⊢[PRAAx] lower q c d)
    (gap : Γ ⊢[PRAAx] lt (a*d) (c*b)) : Γ ⊢[PRAAx] φ := by
  have cmp : Γ ⊢[PRAAx] le ((b*b)*(c*c)) ((a*a)*(d*d)) :=
    GaussianRationalMetric.comparison_to_cleared _ _ (c*c) (a*a) (d*d) (b*b)
      (GaussianRationalMetric.squared_tolerance_represents c d hd)
      (GaussianRationalMetric.squared_tolerance_represents a b hb)
      (RationalArgmin.transitive hl hq)
  have sq : Γ ⊢[PRAAx] le (succ (a*d)*succ (a*d)) ((c*b)*(c*b)) := PhiLower.le_mul_mono gap gap
  have strict : Γ ⊢[PRAAx] lt ((a*d)*(a*d)) (succ (a*d)*succ (a*d)) :=
    le_of_eq_add (d := (a*d)+(a*d)) (by ipra_ring)
  exact le_lt_absurd φ (le_congr (by ipra_ring) (by ipra_ring) cmp) (lt_of_lt_of_le strict sq)

/-! ## The direct route -/

/-- **A small value with a non-small derivative.** If `P(c) ≠ 0`, `|P(c)| ≤ ε₁/ε₂` and
`|P'(c)| ≥ η₁/η₂`, then `|P'(c)/P(c)| ≥ (η₁ ε₂)/(η₂ ε₁)`. Stated for arbitrary Gaussian
rationals `D = P'(c)`, `V = P(c)`. -/
theorem large_quotient (D V η₁ η₂ ε₁ ε₂ : PTm n) (hη₂ : Γ ⊢[PRAAx] le one η₂)
    (hε₁ : Γ ⊢[PRAAx] le one ε₁) (hε₂ : Γ ⊢[PRAAx] le one ε₂)
    (nonzero : Γ ⊢[PRAAx] le one (normNumerator V)) (small : Γ ⊢[PRAAx] bounded V ε₁ ε₂)
    (slope : Γ ⊢[PRAAx] lower D η₁ η₂) :
    Γ ⊢[PRAAx] lower (quotient D V) (η₁*ε₂) (η₂*ε₁) :=
  quotient_lower D V η₁ η₂ ε₁ ε₂ hη₂ hε₁ hε₂ nonzero slope small

/-! ## The unit factor -/

/-- `qone - (qone + e) = -e`. -/
theorem unit_difference (e : PTm n) :
    Γ ⊢[PRAAx] qnegative e ≐ qsub qone (qadd qone e) := by
  ipra_gauss_eq

/-- **The unit factor.** If `|e| ≤ 1/(c+2)`, then `|1 + e| ≥ (c+1)/(c+2)`. -/
theorem unit_factor_lower (e c : PTm n) (he : Γ ⊢[PRAAx] bounded e one (succ (succ c))) :
    Γ ⊢[PRAAx] lower (qadd qone e) (succ c) (succ (succ c)) := by
  have hc₂ : Γ ⊢[PRAAx] le one (succ (succ c)) := Common.one_le_succ (succ c)
  have href : Γ ⊢[PRAAx] lower (qone : PTm n) (succ c+one) (succ (succ c)) :=
    lower_weaken qone (succ c+one) (succ (succ c)) (one+one) two hc₂ Common.one_le_two
      (le_of_eq_add (d := zero) (by ipra_ring)) one_lower
  have herr : Γ ⊢[PRAAx] distanceBounded qone (qadd qone e) one (succ (succ c)) :=
    bound_congr (unit_difference e) (.eqRefl _) (.eqRefl _) (bounded_negative e one _ hc₂ he)
  exact lower_after_error qone (qadd qone e) (succ c) one (succ (succ c)) (le_refl one) hc₂ href herr

/-! ## The step -/

/-- The decomposition `P(z)(1 + (w-z)·P'(z)/P(z)) - P(w) = (w-z)(P'(z) - V)`, valid when
`P(z)·(1/P(z)) = 1`. -/
theorem step_identity (Pz Pw Dz V h : PTm n)
    (unit : Γ ⊢[PRAAx] qmul Pz (reciprocal Pz) ≐ qone)
    (inc : Γ ⊢[PRAAx] qsub Pw Pz ≐ qmul h V) :
    Γ ⊢[PRAAx] qmul h (qsub Dz V) ≐
      qsub (qmul Pz (qadd qone (qmul h (quotient Dz Pz)))) Pw := by
  unfold quotient
  ipra_gauss_eq with [unit, inc]

/-- **One step of the chain.** With `|P(z)| ≥ X/Y`, a tame logarithmic derivative
`|P'(z)/P(z)| ≤ A`, a step `|w - z| ≤ a/b` with `a·A·(c+2) ≤ b`, and the remainder payment
`a·K·a·(Y(c+2)) ≤ X·b²` (`K = M(p+1)²·a·(p+1)`), the value at `w` satisfies
`|P(w)| ≥ (X·c)/(Y·(c+2))`. -/
theorem step_lower (C z w M p a b A c X Y : PTm n)
    (hC : Γ ⊢[PRAAx] coefficientBounds C M)
    (hz : Γ ⊢[PRAAx] bounded z p (succ p)) (hw : Γ ⊢[PRAAx] bounded w p (succ p))
    (hb : Γ ⊢[PRAAx] le one b) (hX : Γ ⊢[PRAAx] le one X) (hY : Γ ⊢[PRAAx] le one Y)
    (step : Γ ⊢[PRAAx] distanceBounded w z a b)
    (floor : Γ ⊢[PRAAx] lower (evaluate C z) X Y)
    (tame : Γ ⊢[PRAAx] bounded
      (quotient (GaussianRationalHornerDerivative.evaluate C z) (evaluate C z)) A one)
    (slopePay : Γ ⊢[PRAAx] le (a*A*succ (succ c)) b)
    (remainderPay : Γ ⊢[PRAAx]
      le (a*(M*succ p*succ p*a*succ p)*(Y*succ (succ c))) (X*(b*b))) :
    Γ ⊢[PRAAx] lower (evaluate C w) (X*c) (Y*succ (succ c)) := by
  let Pz := evaluate C z
  let Pw := evaluate C w
  let Dz := GaussianRationalHornerDerivative.evaluate C z
  let V := dividedValue C z w
  let h := qsub w z
  let q := quotient Dz Pz
  let K := M*succ p*succ p*a*succ p
  have hc₂ : Γ ⊢[PRAAx] le one (succ (succ c)) := Common.one_le_succ (succ c)
  have hY₂ : Γ ⊢[PRAAx] le one (Y*succ (succ c)) := positive_product _ _ hY hc₂
  -- the unit factor `1 + (w - z) q`
  have eBound : Γ ⊢[PRAAx] bounded (qmul h q) (a*A) (b*one) :=
    bounded_product h q a b A one hb (le_refl one) step tame
  have eSmall : Γ ⊢[PRAAx] bounded (qmul h q) one (succ (succ c)) :=
    bounded_radius_mono _ _ _ _ _ (positive_product _ _ hb (le_refl one)) hc₂
      (le_congr (.eqRefl _) (by ipra_ring) slopePay) eBound
  have factor := unit_factor_lower (qmul h q) c eSmall
  -- the linear part `P(z)·(1 + (w - z) q)`
  have base : Γ ⊢[PRAAx] lower (qmul Pz (qadd qone (qmul h q))) (X*c+X) (Y*succ (succ c)) :=
    lower_congr (.eqRefl _) (by ipra_ring) (.eqRefl _)
      (product_lower Pz _ X Y (succ c) (succ (succ c)) hY hc₂ floor factor)
  -- the second-order remainder `(w - z)(P'(z) - V)`
  have dd : Γ ⊢[PRAAx] distanceBounded Dz V K b :=
    distance_symmetric V Dz K b hb (divided_derivative_bound C z w p M a b hC hz hw hb step)
  have rem : Γ ⊢[PRAAx] bounded (qmul h (qsub Dz V)) (a*K) (b*b) :=
    bounded_product h (qsub Dz V) a b K b hb hb step dd
  have remSmall : Γ ⊢[PRAAx] bounded (qmul h (qsub Dz V)) X (Y*succ (succ c)) :=
    bounded_radius_mono _ _ _ _ _ (positive_product _ _ hb hb) hY₂ remainderPay rem
  have unit : Γ ⊢[PRAAx] qmul Pz (reciprocal Pz) ≐ qone :=
    reciprocal_identity_of_lower Pz X Y hX hY floor
  have err : Γ ⊢[PRAAx] distanceBounded (qmul Pz (qadd qone (qmul h q))) Pw X (Y*succ (succ c)) :=
    bound_congr (step_identity Pz Pw Dz V h unit (value_increment C z w)) (.eqRefl _) (.eqRefl _)
      remSmall
  exact lower_after_error _ Pw (X*c) X (Y*succ (succ c)) hX hY₂ base err

#print axioms large_quotient
#print axioms unit_factor_lower
#print axioms step_lower

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.LargeValueStep
