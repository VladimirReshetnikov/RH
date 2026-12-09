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
open GaussianCoefficientNameBounds (unit)
open GaussianExponentialReference (unit_monotone)
open GaussianRootSchedule (binaryLength binary_length_minimal)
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
    Γ ⊢[PRAAx] le (pairCost q J R B) (pairCost q J R C) :=
  let defect : Γ ⊢[PRAAx] le (defectCost B) (defectCost C) :=
    add_le_add_right one (mul_le_mul_left (num 3) (add_le_add_right (num 10)
      (add_le_add₂ (mul_le_mul_left (num 100) (le_mul_mono h h)) (mul_le_mul_left (num 9) h))))
  mul_le_mul_left two (add_le_add_right _ (add_le_add₂
    (mul_le_mul_left (num 3) (add_le_add_left _ (mul_le_mul_left _ defect)))
    (add_le_add_left _ (mul_le_mul_left q defect))))

private theorem query_mono (q J s t a b : PTm n)
    (hs : Γ ⊢[PRAAx] le s t) (ha : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] le (queryStage q J s a zero zero) (queryStage q J t b zero zero) :=
  let R : PTm n := zero+zero
  let hB : Γ ⊢[PRAAx] le (a+R) (b+R) := add_le_add_right R ha
  Order.succ_le_succ (unit_monotone (add_le_add_left _ (add_le_add_right (num 1024)
    (add_le_add₂ (add_le_add₂ hs (binary_length_mono (pair_cost_mono q J R _ _ hB)))
      (add_le_add_left R (mul_le_mul_left (num 10) hB))))))

/-- **`comparisonClock` is monotone in its precision.** -/
theorem comparison_clock_mono (q J s t : PTm n) (hst : Γ ⊢[PRAAx] le s t) :
    Γ ⊢[PRAAx] le (comparisonClock s q J) (comparisonClock t q J) :=
  let u := s+binaryLength (quotientCost q J); let v := t+binaryLength (quotientCost q J)
  let huv : Γ ⊢[PRAAx] le u v := add_le_add_right _ hst
  let hMesh : Γ ⊢[PRAAx] le (meshExponent u q J) (meshExponent v q J) :=
    add_le_add_right (binaryLength (meshError q J+meshError q J)) (Order.succ_le_succ huv)
  let hVal : Γ ⊢[PRAAx] le (valuePrecision u q J) (valuePrecision v q J) :=
    add_le_add_right (num 3) (add_le_add₂ hMesh huv)
  let hUnit := unit_monotone hMesh
  add_le_add₂ hst (add_le_add₂
    (add_le_add₂ (query_mono q J _ _ _ _ hVal hUnit) (query_mono q J _ _ _ _ hVal (Order.succ_le_succ hUnit)))
    (query_mono q J u v one one huv (le_refl one)))

/-- **The centre floor is monotone in the requested precision.** -/
theorem centre_clock_mono (r r' q J : PTm n) (h : Γ ⊢[PRAAx] le r r') :
    Γ ⊢[PRAAx] le (PrimeRemainderCenterCofinality.centerClock r q J)
      (PrimeRemainderCenterCofinality.centerClock r' q J) :=
  comparison_clock_mono q J _ _ (add_le_add_right _ h)

/-- **The name clock is monotone in the scale and in the fine denominator.** -/
theorem name_clock_mono (q a a' S S' K : PTm n) (ha : Γ ⊢[PRAAx] le a a') (hS : Γ ⊢[PRAAx] le S S') :
    Γ ⊢[PRAAx] le (nameClock q a S K) (nameClock q a' S' K) :=
  let hE := mul_le_mul_right (one+one) (pw_le_pw (num 3) ha)
  binary_length_mono (Common.mul_le_mul (mul_le_mul_left (succ (count q)) (add_le_add₂ hE hE))
    (pw_le_pw (succ K) hS))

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
  · refine le_congr ((congrAp2 powF h0 (.eqRefl two)).eqTrans (pw_zero two)).eqSymm (.eqRefl _) ?_
    ipra_le! with [ha]
  · let k := pred (binaryLength a)
    ipra_cases (lt_or_le (pw two k) a) as [hlt, hle] with [hs]
    · refine le_congr ((congrAp2 powF hs (.eqRefl two)).eqTrans (pw_succ two k)).eqSymm (.eqRefl _) ?_
      ipra_le! with [hlt]
    · exact .botE _ ((binary_length_minimal a k (le_congr (.eqRefl _) hs.eqSymm (le_refl (succ k)))).impE hle)

/-- **The payment.** If `2^r ≤ a³·Q^{K+1}`, the stored centre stage `centerClock q J a Q K` is at
least the precision-`r` centre floor `centerClock r q J`. -/
theorem centre_stage_paid (r q J a Q K : PTm n)
    (h : Γ ⊢[PRAAx] le (unit r) (pw a (num 3)*pw Q (succ K))) :
    Γ ⊢[PRAAx] le (PrimeRemainderCenterCofinality.centerClock r q J)
      (PrimeRemainderChosenMeshChart.centerClock q J a Q K) := by
  let C := succ (count q); let L := binaryLength (two*C)
  refine comparison_clock_mono q J _ _ (binary_length_ge_of_unit _ _ (le_trans
    (le_congr (pw_add two r L).eqSymm (.eqRefl _)
      (mul_le_mul_left (unit r) (length_double (two*C) (Common.one_le_two_mul C (Common.one_le_succ _))))) ?_))
  refine le_congr (mul_comm _ _) ?_ (mul_le_mul_left (two*(two*C)) h)
  dsimp only [C, nameCost]; ipra_ring

#print axioms comparison_clock_mono
#print axioms centre_clock_mono
#print axioms name_clock_mono
#print axioms chosen_centre_clock_mono
#print axioms centre_stage_paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NodeCentresClock
