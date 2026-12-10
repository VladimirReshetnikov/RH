import IPRADerivations.AnalyticNumberTheory.GRH.Completion.KappaLinkRootSums
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderCenterClock
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderCenterObservation

/-!
# The observations of the stored centre against the root sums of the splits

The stored centre of the window (`PrimeRemainderCenterObservation.center s q d J T`) is built from
the observations

* `retainedObservation s Q o J = logDerivativeAtOne (quotientClock s Q o J) Q o J`: the quotient
  `C'(z₁)/C(z₁)` of the Taylor table `C` of the nonprincipal ordinal `o` of the level `Q` at the
  stage `clock (quotientClock s Q o J)` — a stage that DEPENDS ON THE ORDINAL (through
  `RetainedLocalAxisMargin.targetClock Q o J`);
* `principalObservation s q J = logDerivativeAtOne q J (reportStage q J (quotientClock s q J))`:
  the same quotient for the table of `(s − 1)·L(s, χ₀)` at a report stage.

The splits that enter the model have one common stage for all ordinals. This module bridges the
two.

* `retained_log_at_stage`: `logDerivativeAtOne t Q o J ≐ logValue (ownTable Q o J k) z₁` whenever
  `clock t ≐ k + 1`: the observation at the name index `t` is literally the logarithmic derivative
  of the table that the split of stage `k` factors. `splitStageOf t = t + 542` is the stage with
  `clock t = splitStageOf t + 1` (`clock_split`).
* `retained_cofinal`: for `16·quotientCost Q J·2^p ≤ 2^v` and name indices
  `t₁, t₂ ≥ workingPrecision v Q J`, `t₁, t₂ ≥ marginIndex Q J`:
  `|logDerivativeAtOne t₁ Q o J − logDerivativeAtOne t₂ Q o J| ≤ 1/2^p`. This is
  `PrimeRemainderRetainedLogDerivative.logarithmic_derivatives_at_precision` with the margin of
  `KappaLinkCollar.pole_scheduled` in place of `RetainedLocalAxisMargin.center_lower`: the clock no
  longer depends on the ordinal.
* `linkClock p Q J = workingPrecision (p + 4 + binaryLength (quotientCost Q J)) Q J`: an
  ordinal-free clock with `linkClock p Q J ≤ quotientClock s Q o J` whenever `p + 4 ≤ s`
  (`link_le_quotient`), `marginIndex Q J ≤ linkClock p Q J`, `p ≤ linkClock p Q J`.
* `observation_against_roots`: for `p + 4 ≤ s`, `linkClock p Q J ≤ t`, `clock t ≐ k + 1`, `m ≤ p`:

      `|retainedObservation s Q o J − Σ_i 1/(z₁ − R_i)| ≤ (1 + tableCost Q J)/2^m`,

  `R = ownRoots Q o J k`.
* `principal_observation_against_roots`: for `quotientClock s q J ≤ u`, `2·8q ≤ 2^u`, `m ≤ s`:

      `|principalObservation s q J − Σ_i 1/(z₁ − Rp_i)| ≤ (1 + principalCost q J)/2^m`,

  `Rp = principalRoots q J u`.

Not proved here (explicit hypotheses): `1 ≤ Q`, `o < count Q`, and the displayed stage conditions.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.KappaLinkCofinal

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CountedDiskPrincipalPoleCollar (polePoint)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (dyadic_weaken)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric
  distance_triangle_same)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalQuotientPerturbation (quotient quotient_distance)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalRootLogDerivative (rootSum)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GeneratedExponentTables (count)
open PrimeRemainderCenterObservation (retainedObservation principalObservation)
open PrimeRemainderCenterClock (principal_clock_pays)
open PrimeRemainderPrincipalLogDerivative (reportStage report_stage_late)
open PrimeRemainderRetainedCenterCofinality (center_admitted derivativeAtOne derivative_readback
  derivatives_at_precision workingPrecision meshExponent)
open PrimeRemainderRetainedLogDerivative (logDerivativeAtOne centerValue quotientCost quotientClock)
open QuarticTaylorBudgets (coefficientPrecisionFor)
open RetainedLocalAxisMargin (denominator denominator_positive)
open RetainedTaylorEvaluationName (clock later_sample scheduled source)
open RetainedTaylorHornerRefinement (tableAt)
open RetainedTaylorUniformDerivativeBound (derivativeCap scheduled_derivative_bounded)
open SplitLogDerivModel (logValue)
open FarRightSums (ownTable ownRoots)
open FarRightPrincipalClosed (principalRoots)
open KappaLinkCollar (marginIndex pole_scheduled)
open KappaLinkRootSums (tableCost principalCost own_log_derivative_at_one
  principal_log_derivative_at_one)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The observation at a name index is the logarithmic derivative of a split table -/

/-- `C'(z)/C(z)` for the Taylor table `C` of the ordinal `o` of the level `Q` at the stage `K`. -/
def stageLog (Q o J K z : PTm n) : PTm n :=
  quotient (GaussianRationalHornerDerivative.evaluate
      (tableAt Q o J K (coefficientPrecisionFor Q J K)) z)
    (scheduled Q o J K z)

ipra_subst stageLog [GaussianRationalQuotientPerturbation.subst_quotient,
  GaussianRationalHornerDerivative.subst_evaluate,
  RetainedTaylorHornerRefinement.subst_tableAt,QuarticTaylorBudgets.subst_coefficientPrecisionFor,
  RetainedTaylorEvaluationName.subst_scheduled]

theorem stage_log_congr {Q o J K K' z : PTm n} (h : Γ ⊢[PRAAx] K ≐ K') :
    Γ ⊢[PRAAx] stageLog Q o J K z ≐ stageLog Q o J K' z := by
  ipra_congr (stageLog (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [.eqRefl Q, .eqRefl o, .eqRefl J, h, .eqRefl z] using [subst_stageLog]

theorem quotient_congr {a a' b b' : PTm n} (ha : Γ ⊢[PRAAx] a ≐ a') (hb : Γ ⊢[PRAAx] b ≐ b') :
    Γ ⊢[PRAAx] quotient a b ≐ quotient a' b' := by
  ipra_congr (quotient (var 0) (var 1) : PTm 2) with [ha, hb]

/-- The stage of the split whose table is the table of the name index `t`:
`clock t = splitStageOf t + 1`. -/
def splitStageOf (t : PTm n) : PTm n := t+num 542

theorem clock_split (t : PTm n) : Γ ⊢[PRAAx] clock t ≐ succ (splitStageOf t) := by
  unfold clock splitStageOf; ipra_ring

/-- **The observation at the name index `t` is the logarithmic derivative of the table of the split
of the stage `k` with `clock t = k + 1`.** -/
theorem retained_log_at_stage (t Q o J k : PTm n) (hst : Γ ⊢[PRAAx] clock t ≐ succ k) :
    Γ ⊢[PRAAx] logDerivativeAtOne t Q o J ≐ logValue (ownTable Q o J k) (polePoint J) :=
  (quotient_congr (derivative_readback t Q o J) (.eqRefl _)).eqTrans (stage_log_congr hst)

/-! ### Cofinality with an ordinal-free clock -/

private theorem cost_le (Q J : PTm n) :
    Γ ⊢[PRAAx] le (one*(num 8*denominator Q)+
      derivativeCap Q J*((num 8*denominator Q)*(num 8*denominator Q)*two))
      (num 16*quotientCost Q J) := by
  ipra_le! using [quotientCost, PrimeRemainderRetainedLogDerivative.floorDenominator]

/-- **Two late observations of one nonprincipal table agree**, with a clock independent of the
ordinal. -/
theorem retained_cofinal (p Q o J v t₁ t₂ : PTm n) (hQ : Γ ⊢[PRAAx] le one Q)
    (ho : Γ ⊢[PRAAx] lt o (count Q))
    (pay : Γ ⊢[PRAAx] le (num 16*quotientCost Q J*unit p) (unit v))
    (h₁ : Γ ⊢[PRAAx] le (workingPrecision v Q J) t₁)
    (h₂ : Γ ⊢[PRAAx] le (workingPrecision v Q J) t₂)
    (m₁ : Γ ⊢[PRAAx] le (marginIndex Q J) t₁) (m₂ : Γ ⊢[PRAAx] le (marginIndex Q J) t₂) :
    Γ ⊢[PRAAx] distanceBounded (logDerivativeAtOne t₁ Q o J) (logDerivativeAtOne t₂ Q o J)
      one (unit p) := by
  have hQ' : Γ ⊢[PRAAx] Q ≐ succ (pred Q) := Common.pos_of_one_le hQ
  have vv : Γ ⊢[PRAAx] le v (workingPrecision v Q J) := by ipra_le! using [workingPrecision]
  have floor (r : PTm n) (hr : Γ ⊢[PRAAx] le (marginIndex Q J) r) :
      Γ ⊢[PRAAx] lower (centerValue r Q o J) one (num 8*denominator Q) :=
    pole_scheduled Q o J (clock r) hQ ho (add_le_add_right (num 543) hr)
  have hz := center_admitted (Γ := Γ) J
  have hU := unit_positive (Γ := Γ) v
  have hB : Γ ⊢[PRAAx] le one (num 8*denominator Q) := by
    ipra_le! with [denominator_positive (Γ := Γ) Q]
  refine distance_radius_mono _ _ _ (unit v) one (unit p) hU (unit_positive p) ?_
    (quotient_distance (derivativeAtOne t₁ Q o J) (derivativeAtOne t₂ Q o J)
      (centerValue t₁ Q o J) (centerValue t₂ Q o J) one two (num 8*denominator Q)
      (num 8*denominator Q) (derivativeCap Q J) (unit v) hB hB hU (floor t₁ m₁) (floor t₂ m₂)
      (bound_congr (derivative_readback t₂ Q o J).eqSymm (.eqRefl _) (.eqRefl _)
        (scheduled_derivative_bounded Q o J (clock t₂) (polePoint J) hQ' ho hz.andE₂))
      (derivatives_at_precision v Q o J t₁ t₂ hQ' ho h₁ h₂)
      (distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
        (distance_triangle_same _ _ _ _ _ _ hU
          (later_sample v t₁ Q o J (polePoint J) (.andI hQ' (.andI ho hz)) (le_trans vv h₁))
          (distance_symmetric _ _ _ _ hU
            (later_sample v t₂ Q o J (polePoint J) (.andI hQ' (.andI ho hz)) (le_trans vv h₂))))))
  ipra_le! with [mul_le_mul_right (unit p) (cost_le (Γ := Γ) Q J), pay]

/-- The working precision of the link at the level `p`. -/
def linkPrecision (p Q J : PTm n) : PTm n := p+num 4+binaryLength (quotientCost Q J)

/-- The ordinal-free clock of the link at the level `p`. -/
def linkClock (p Q J : PTm n) : PTm n := workingPrecision (linkPrecision p Q J) Q J

theorem link_pay (p Q J : PTm n) :
    Γ ⊢[PRAAx] le (num 16*quotientCost Q J*unit p) (unit (linkPrecision p Q J)) :=
  le_congr (by unfold unit; ipra_ring)
    ((pw_add two (p+num 4) (binaryLength (quotientCost Q J))).eqTrans
      (congrMul ((pw_add two p (num 4)).eqTrans (congrMul (.eqRefl _) (pw_numeral 2 4)))
        (.eqRefl _))).eqSymm
    (mul_le_mul_left (pw two p*num 16) (binary_length_correct (quotientCost Q J)).andE₁)

theorem link_precision_le (p Q J : PTm n) :
    Γ ⊢[PRAAx] le (linkPrecision p Q J) (linkClock p Q J) := by
  ipra_le! using [linkClock, workingPrecision]

theorem link_level_le (p Q J : PTm n) : Γ ⊢[PRAAx] le p (linkClock p Q J) := by
  ipra_le! using [linkClock, workingPrecision, linkPrecision]

theorem link_margin (p Q J : PTm n) : Γ ⊢[PRAAx] le (marginIndex Q J) (linkClock p Q J) := by
  ipra_le! using [marginIndex, linkClock, workingPrecision, linkPrecision, meshExponent]

/-- The clock of every observation of the stored centre of level `s ≥ p + 4` is past the link
clock, whatever the ordinal. -/
theorem link_le_quotient (p s Q o J : PTm n) (hs : Γ ⊢[PRAAx] le (p+num 4) s) :
    Γ ⊢[PRAAx] le (linkClock p Q J) (quotientClock s Q o J) := by
  ipra_le! with [hs] using [linkClock, linkPrecision, quotientClock, workingPrecision, meshExponent]

/-! ### One observation against the root sum of a split -/

/-- **A retained observation of the centre against the root sum of the split of the common
stage.** -/
theorem observation_against_roots (p s t k m Q o J : PTm n) (hQ : Γ ⊢[PRAAx] le one Q)
    (ho : Γ ⊢[PRAAx] lt o (count Q)) (hs : Γ ⊢[PRAAx] le (p+num 4) s)
    (ht : Γ ⊢[PRAAx] le (linkClock p Q J) t) (hst : Γ ⊢[PRAAx] clock t ≐ succ k)
    (hm : Γ ⊢[PRAAx] le m p) :
    Γ ⊢[PRAAx] distanceBounded (retainedObservation s Q o J)
      (rootSum (ownRoots Q o J k) (length (ownRoots Q o J k)) (polePoint J))
      (one+tableCost Q J) (unit m) :=
  let hmar : Γ ⊢[PRAAx] le (marginIndex Q J) t := le_trans (link_margin p Q J) ht
  let hq1 := link_le_quotient (Γ := Γ) p s Q o J hs
  distance_triangle_same _ _ _ _ _ _ (unit_positive m)
    (dyadic_weaken _ _ _ m p hm
      (distance_congr (.eqRefl _) (retained_log_at_stage t Q o J k hst) (.eqRefl _) (.eqRefl _)
        (retained_cofinal p Q o J (linkPrecision p Q J) (quotientClock s Q o J) t hQ ho
          (link_pay p Q J) hq1 ht (le_trans (link_margin p Q J) hq1) hmar)))
    (dyadic_weaken _ _ _ m (succ k)
      (by ipra_le! with [hm, link_level_le (Γ := Γ) p Q J, ht, hst] using [clock])
      (own_log_derivative_at_one Q o J k hQ ho
        (by ipra_le! with [hmar, hst] using [clock])))

/-- **The principal observation of the centre against the root sum of the principal split.** -/
theorem principal_observation_against_roots (s u m q J : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hu : Γ ⊢[PRAAx] le (PrimeRemainderPrincipalLogDerivative.quotientClock s q J) u)
    (small : Γ ⊢[PRAAx] le (two*(num 8*q)) (unit u)) (hm : Γ ⊢[PRAAx] le m s) :
    Γ ⊢[PRAAx] distanceBounded (principalObservation s q J)
      (rootSum (principalRoots q J u) (length (principalRoots q J u)) (polePoint J))
      (one+principalCost q J) (unit m) :=
  distance_triangle_same _ _ _ _ _ _ (unit_positive m)
    (dyadic_weaken _ _ _ m s hm
      (distance_congr (.eqRefl _)
        (quotient_congr (PrimeRemainderPrincipalCenterCofinality.derivative_readback q J _) (.eqRefl _))
        (.eqRefl _) (.eqRefl _)
        (PrimeRemainderPrincipalLogDerivative.logarithmic_derivatives_at_precision s q J
          (PrimeRemainderPrincipalLogDerivative.quotientClock s q J) u hq (le_refl _) hu)))
    (dyadic_weaken _ _ _ m _
      (le_trans hm (le_trans (principal_clock_pays s q J) (le_trans hu (report_stage_late q J u hq))))
      (principal_log_derivative_at_one q J u hq small))

#print axioms retained_cofinal
#print axioms observation_against_roots
#print axioms principal_observation_against_roots

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.KappaLinkCofinal
