import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderChosenCenterFloor
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedReportRadiusBudget
import IPRADerivations.Analysis.Polynomials.RootFinding.Adequacy.GaussianRootScheduleOrder
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Foundations.PowerTactics

/-!
# Monotonicity of the centre clocks, and the payment of a requested centre precision

Notation of `PrimeRemainderCenterClock`, `PrimeRemainderCenterCofinality`,
`PrimeRemainderChosenMeshChart`: for a modulus `q`, a length `J` and a precision `p`,
`comparisonClock p q J = p + quotientClock p q J` is the stage beyond which two original centre
observations agree to `2^{-p}` (up to the factor of the character sum); the centre floor at
precision `r` is

    centerClock r q J = comparisonClock (r + bl(2·C)) q J,     C = count q + 1,

(`bl` the binary length), and by `centers_at_precision` any two centre observations at stages
`s, t ≥ centerClock r q J` are within `2^{-r}`. A configuration with scale `a`, fine denominator `Q`
and order `K` stores its centre at the stage

    centerClock q J a Q K = comparisonClock (nameClock q a Q K) q J,
    nameClock q a Q K = bl(nameCost(q, a) · Q^{K+1}),   nameCost(q, a) = 4·a³·C.

## Results (arbitrary terms, arbitrary context)

* `comparison_clock_mono`: `comparisonClock` is monotone in the precision `p` (a public restatement
  of the private `PrimeRemainderChosenCenterFloor.comparison_mono`, with the same proof);
* `centre_clock_mono`: the centre floor `centerClock r q J` is monotone in `r`;
* `name_clock_mono`, `chosen_centre_clock_mono`: `nameClock q a Q K` and the stored centre stage
  `centerClock q J a Q K` are monotone in the scale `a` and in the fine denominator `Q`;
* `centre_stage_paid`: **the payment**: if `2^r ≤ a³ · Q^{K+1}` then
  `centerClock r q J ≤ centerClock q J a Q K`, i.e. the stored centre stage is beyond the
  precision-`r` floor. (`2^{r + bl(2C)} ≤ 2^r · 4C ≤ 4C·a³·Q^{K+1} = nameCost·Q^{K+1}`, so
  `r + bl(2C) ≤ nameClock`, and `comparisonClock` is monotone.) For `r = 0` and `a, Q ≥ 1` this is
  `PrimeRemainderChosenCenterFloor.center_floor_le_chosen`.

Not proved here: nothing beyond the displayed hypotheses. Which configurations satisfy
`2^r ≤ a³ · Q^{K+1}` is `NodeCentresStage`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NodeCentresClock

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (le_mul_mono)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianRootSchedule (binaryLength binary_length_correct binary_length_minimal)
open GaussianRootScheduleOrder (binary_length_mono)
open GeneratedExponentTables (count)
open PrimeRemainderCenterClock (comparisonClock)
open PrimeRemainderCorrectedNamedChart (nameClock nameCost)
open PrimeRemainderPrincipalCenterCofinality (meshError)
open PrimeRemainderPrincipalLogDerivative (meshExponent valuePrecision derivativeStage quotientCost)
open PrincipalRawWeightDefect (defectCost)
open PrincipalTaylorStageAgreement (queryStage pairCost)
open PrincipalWeightRatioError (ratioCost)
open RetainedReportRadiusBudget (binary_length_ge_of_unit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### Monotonicity of the comparison clock (restated from `PrimeRemainderChosenCenterFloor`) -/

private theorem pair_cost_mono (q J R B C : PTm n) (h : Γ ⊢[PRAAx] le B C) :
    Γ ⊢[PRAAx] le (pairCost q J R B) (pairCost q J R C) := by
  have ratio : Γ ⊢[PRAAx] le (ratioCost B) (ratioCost C) :=
    add_le_add_right (num 10)
      (add_le_add₂ (mul_le_mul_left (num 100) (le_mul_mono h h)) (mul_le_mul_left (num 9) h))
  have defect : Γ ⊢[PRAAx] le (defectCost B) (defectCost C) :=
    add_le_add_right one (mul_le_mul_left (num 3) ratio)
  let W := PrincipalRegularizedCofinalTail.widthFactor q (num 32)
  let H := QuarticTaylorCoefficientProgram.anchor J
  let U := monus H one+H
  have regular := add_le_add_left (U*(two*(q*two)*(num 3+W*(num 9*R+two)))) (mul_le_mul_left W defect)
  have residual := add_le_add_left (U*(q*num 6)) (mul_le_mul_left q defect)
  exact mul_le_mul_left two (add_le_add_right _ (add_le_add₂ (mul_le_mul_left (num 3) regular) residual))

private theorem query_mono (q J s t a b : PTm n)
    (hs : Γ ⊢[PRAAx] le s t) (ha : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] le (queryStage q J s a zero zero) (queryStage q J t b zero zero) := by
  let R : PTm n := zero+zero
  let A := a+R
  let B := b+R
  have hB : Γ ⊢[PRAAx] le A B := add_le_add_right R ha
  have stage := add_le_add₂ hs (binary_length_mono (pair_cost_mono q J R A B hB))
  have coordinate := add_le_add_left R (mul_le_mul_left (num 10) hB)
  exact Order.succ_le_succ
    (unit_monotone (add_le_add_left _ (add_le_add_right (num 1024) (add_le_add₂ stage coordinate))))

/-- **`comparisonClock` is monotone in its precision.** -/
theorem comparison_clock_mono (q J s t : PTm n) (hst : Γ ⊢[PRAAx] le s t) :
    Γ ⊢[PRAAx] le (comparisonClock s q J) (comparisonClock t q J) := by
  let u := s+binaryLength (quotientCost q J)
  let v := t+binaryLength (quotientCost q J)
  have huv : Γ ⊢[PRAAx] le u v := add_le_add_right _ hst
  have hMesh : Γ ⊢[PRAAx] le (meshExponent u q J) (meshExponent v q J) :=
    add_le_add_right (binaryLength (meshError q J+meshError q J)) (Order.succ_le_succ huv)
  have hVal : Γ ⊢[PRAAx] le (valuePrecision u q J) (valuePrecision v q J) :=
    add_le_add_right (num 3) (add_le_add₂ hMesh huv)
  have hUnit := unit_monotone hMesh
  have deriv : Γ ⊢[PRAAx] le (derivativeStage u q J) (derivativeStage v q J) :=
    add_le_add₂ (query_mono q J _ _ _ _ hVal hUnit)
      (query_mono q J _ _ _ _ hVal (Order.succ_le_succ hUnit))
  exact add_le_add₂ hst
    (add_le_add₂ deriv (query_mono q J u v one one huv (le_refl one)))

/-- **The centre floor is monotone in the requested precision.** -/
theorem centre_clock_mono (r r' q J : PTm n) (h : Γ ⊢[PRAAx] le r r') :
    Γ ⊢[PRAAx] le (PrimeRemainderCenterCofinality.centerClock r q J)
      (PrimeRemainderCenterCofinality.centerClock r' q J) :=
  comparison_clock_mono q J _ _ (add_le_add_right _ h)

/-- **The name clock is monotone in the scale and in the fine denominator.** -/
theorem name_clock_mono (q a a' S S' K : PTm n) (ha : Γ ⊢[PRAAx] le a a') (hS : Γ ⊢[PRAAx] le S S') :
    Γ ⊢[PRAAx] le (nameClock q a S K) (nameClock q a' S' K) := by
  have hE : Γ ⊢[PRAAx] le (pw a (num 3)*(one+one)) (pw a' (num 3)*(one+one)) :=
    mul_le_mul_right (one+one) (pw_le_pw (num 3) ha)
  have cost : Γ ⊢[PRAAx] le (nameCost q a) (nameCost q a') :=
    mul_le_mul_left (succ (count q)) (add_le_add₂ hE hE)
  exact binary_length_mono (Common.mul_le_mul cost (pw_le_pw (succ K) hS))

/-- **The stored centre stage is monotone in the scale and in the fine denominator.** -/
theorem chosen_centre_clock_mono (q J a a' Q Q' K : PTm n) (ha : Γ ⊢[PRAAx] le a a')
    (hQ : Γ ⊢[PRAAx] le Q Q') :
    Γ ⊢[PRAAx] le (PrimeRemainderChosenMeshChart.centerClock q J a Q K)
      (PrimeRemainderChosenMeshChart.centerClock q J a' Q' K) :=
  comparison_clock_mono q J _ _ (name_clock_mono q a a' Q Q' K ha hQ)

/-! ### The payment of a requested precision -/

/-- `2^{bl(A)} ≤ 2A` for `A ≥ 1`. -/
private theorem length_double (a : PTm n) (ha : Γ ⊢[PRAAx] le one a) :
    Γ ⊢[PRAAx] le (pw two (binaryLength a)) (two*a) := by
  ipra_cases (zero_or_succ (binaryLength a)) as [h0, hs] with [ha]
  · refine le_congr (Prf.eqTrans ?e (pw_zero two)).eqSymm (.eqRefl _) ?h
    case e => ipra_congr (pw two (var 0) : PTm 1) with [h0]
    case h => ipra_le! with [ha]
  · let k := pred (binaryLength a)
    ipra_cases (lt_or_le (pw two k) a) as [hlt, hle] with [hs]
    · refine le_congr (Prf.eqTrans ?e (pw_succ two k)).eqSymm (.eqRefl _) ?h
      case e => ipra_congr (pw two (var 0) : PTm 1) with [hs]
      case h => ipra_le! with [hlt]
    · exact .botE _ ((binary_length_minimal a k (le_congr (.eqRefl _) hs.eqSymm (le_refl (succ k)))).impE hle)

/-- **The payment.** If `2^r ≤ a³·Q^{K+1}`, the stored centre stage `centerClock q J a Q K` is at
least the precision-`r` centre floor `centerClock r q J`. -/
theorem centre_stage_paid (r q J a Q K : PTm n)
    (h : Γ ⊢[PRAAx] le (unit r) (pw a (num 3)*pw Q (succ K))) :
    Γ ⊢[PRAAx] le (PrimeRemainderCenterCofinality.centerClock r q J)
      (PrimeRemainderChosenMeshChart.centerClock q J a Q K) := by
  let C := succ (count q)
  let L := binaryLength (two*C)
  let A := pw a (num 3)
  let P := pw Q (succ K)
  have hC : Γ ⊢[PRAAx] le one (two*C) := Common.one_le_two_mul C (Common.one_le_succ _)
  have len : Γ ⊢[PRAAx] le (unit L) (two*(two*C)) := length_double (two*C) hC
  have split : Γ ⊢[PRAAx] unit (r+L) ≐ unit r*unit L := pw_add two r L
  have step1 : Γ ⊢[PRAAx] le (unit r*unit L) (unit r*(two*(two*C))) := mul_le_mul_left (unit r) len
  have step2 : Γ ⊢[PRAAx] le ((two*(two*C))*unit r) ((two*(two*C))*(A*P)) :=
    mul_le_mul_left (two*(two*C)) h
  have cost : Γ ⊢[PRAAx] le (unit (r+L)) (nameCost q a*P) := by
    have e1 : Γ ⊢[PRAAx] (two*(two*C))*unit r ≐ unit r*(two*(two*C)) := by ipra_ring
    have e2 : Γ ⊢[PRAAx] (two*(two*C))*(A*P) ≐ C*(A*(one+one)+A*(one+one))*P := by ipra_ring
    exact le_congr split.eqSymm (.eqRefl _) (le_trans step1 (le_congr e1 e2 step2))
  have pay : Γ ⊢[PRAAx] le (r+L) (nameClock q a Q K) := binary_length_ge_of_unit _ _ cost
  exact comparison_clock_mono q J _ _ pay

#print axioms comparison_clock_mono
#print axioms centre_clock_mono
#print axioms name_clock_mono
#print axioms chosen_centre_clock_mono
#print axioms centre_stage_paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NodeCentresClock
