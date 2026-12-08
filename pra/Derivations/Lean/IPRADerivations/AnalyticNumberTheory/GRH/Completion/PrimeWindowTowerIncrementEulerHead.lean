import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerIncrementDerivative
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedTaylorUniformDerivativeBound

/-!
# The finite Euler head against the logarithmic derivative of the scheduled table

Let `o < count q` be a nonprincipal character ordinal, let `g` be a gap for the real part `a/b`
(`1 + 1/g ≤ a/b ≤ 4`), and let `z = centeredVertex J b H a j` be a vertex of the mesh `1/b`. Write
`V = scheduled q o J k z` for the scheduled Taylor value and `V'` for the Horner derivative of the
scheduled table at `z`.

* `logarithmic_head_at_two_cutoffs`: two order-one heads at cutoffs above the gap floor
  `stage (tailIndex σ one g) one g`, with possibly different weight clocks, are within `2 / 2^σ` of
  each other.
* `logarithmic_head_against_derivative_at_cutoff`: the order-one head at a cutoff `X` above that
  floor is within `7 / 2^σ` of `-V'`. The comparison of increments is made at an auxiliary cutoff
  `Y ≤ 2^B`, `B ≤ b`, above the gap floors; `X` is not bounded in terms of the mesh.
* `euler_head_against_derivative_quotient`: if `|V| ≥ 1/G`, the finite Euler head
  `Σ_{n ≤ X} Λ(n)·χ(n)·n^(-s)` is within

      2·G·errorNumerator X l p E / errorDenominator l p E + (14·G + 8·derivativeCap q J·G²) / 2^σ

  of the quotient `-V' / V`.

The last statement is conditional on the lower bound `guard` for the scheduled value and on the
numerical inequalities between the mesh `b`, the exponent `B` of the auxiliary cutoff, the
precisions and the clocks that are listed in its statement. It has no hypothesis on the order-one
head and none on the size of the Horner derivative.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerIncrementEulerHead

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GeneratedExponentTables (count)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalMetric (bounded distanceBounded qnegative)
open GaussianRationalLowerBounds (lower)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same)
open GaussianRationalQuotientPerturbation (quotient)
open GaussianRationalReciprocal (bounded_negative)
open QuadraticRightBoxGrid (centeredVertex)
open QuarticTaylorBudgets (coefficientPrecisionFor)
open RawCharacterDyadicRate (gap)
open RawCharacterFractionalLogName (tailIndex observationClock characterClock)
open RawCharacterFractionalLogTail (stage)
open RetainedTaylorDegreeBudget (outerNumerator magnitude)
open RetainedTaylorEvaluationName (scheduled)
open RetainedTaylorHornerRefinement (tableAt)
open RetainedTaylorUniformDerivativeBound (derivativeCap scheduled_derivative_bounded)
open RetainedVaryingEulerCutoffClock (cutoffClock clock_accepts_floor)
open RetainedVaryingEulerProduct (errorDenominator errorNumerator eulerHead logarithmicHead
  threshold)
open PrimeWindowTowerDirichletHead (euler_head_against_scheduled_quotient taylor_source)
open PrimeWindowTowerGapHeads (logarithmic_head_against_name_at_gap)
open PrimeWindowTowerIncrementDerivative (logarithmic_head_against_derivative_at_gap)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A common lower bound for the clocks: the observation clocks of the order-zero and order-one
names at the precision `σ` and of the order-zero name at the precision `s`. -/
def clockFloor (σ s b : PTm n) : PTm n :=
  observationClock σ zero b+observationClock σ one b+observationClock s zero b

/-- Two order-one heads at cutoffs above the gap floor are within `2 / 2^σ` of each other. -/
theorem logarithmic_head_at_two_cutoffs (σ X Y q o c l K K' p a b g u v den : PTm n)
    (hs : Γ ⊢[PRAAx] RawCharacterFractionalLogName.source q o a b den)
    (hs' : Γ ⊢[PRAAx] RetainedPrimePowerEulerLine.source q o c p den)
    (hg : Γ ⊢[PRAAx] le one g) (hgb : Γ ⊢[PRAAx] le g b) (hgap : Γ ⊢[PRAAx] gap g a b)
    (hX : Γ ⊢[PRAAx] le (stage (tailIndex σ one g) one g) X)
    (hY : Γ ⊢[PRAAx] le (stage (tailIndex σ one g) one g) Y)
    (hC : Γ ⊢[PRAAx] le (characterClock (observationClock σ one b)) c)
    (hK : Γ ⊢[PRAAx] le (observationClock σ one b) K)
    (hK' : Γ ⊢[PRAAx] le (observationClock σ one b) K')
    (hP : Γ ⊢[PRAAx] le (observationClock σ one b) p)
    (hL : Γ ⊢[PRAAx] le (observationClock σ one b) l) :
    Γ ⊢[PRAAx] distanceBounded (logarithmicHead q o c l K p a b u v den X)
      (logarithmicHead q o c l K' p a b u v den Y) two (unit σ) := by
  have hU := unit_positive (Γ := Γ) σ
  have atX := logarithmic_head_against_name_at_gap σ X q o c l K p a b g u v den hs hs' hg hgb
    hgap hX hC hK hP hL
  have atY := logarithmic_head_against_name_at_gap σ Y q o c l K' p a b g u v den hs hs' hg hgb
    hgap hY hC hK' hP hL
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ one one (unit σ) hU atX
      (distance_symmetric _ _ _ _ hU atY))

/-- **The order-one head at a free cutoff against the Horner derivative.** The order-one head at
any cutoff `X` above the gap floor is within `7 / 2^σ` of the negative Horner derivative of the
scheduled table. The auxiliary cutoff `Y`, its exponent `B ≤ b`, the mesh and the clocks satisfy
the hypotheses of
`PrimeWindowTowerIncrementDerivative.logarithmic_head_against_derivative_at_gap`. -/
theorem logarithmic_head_against_derivative_at_cutoff
    (σ s X Y q o J k a b g H j c l K p v B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] lt b a)
    (hr : Γ ⊢[PRAAx] le a (num 4*b)) (hj : Γ ⊢[PRAAx] lt j (two*(b*H)))
    (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hRaw : Γ ⊢[PRAAx] RetainedPrimePowerEulerLine.source q o c p b)
    (hg : Γ ⊢[PRAAx] le one g) (hgb : Γ ⊢[PRAAx] le g b) (hgap : Γ ⊢[PRAAx] gap g a b)
    (hX : Γ ⊢[PRAAx] le (stage (tailIndex σ one g) one g) X)
    (hY0 : Γ ⊢[PRAAx] le (stage (tailIndex s zero g) zero g) Y)
    (hY1 : Γ ⊢[PRAAx] le (stage (tailIndex σ one g) one g) Y)
    (hYB : Γ ⊢[PRAAx] le Y (unit B)) (hBb : Γ ⊢[PRAAx] le B b)
    (hC0 : Γ ⊢[PRAAx] le (characterClock (observationClock s zero b)) c)
    (hC1 : Γ ⊢[PRAAx] le (characterClock (observationClock σ one b)) c)
    (hK0 : Γ ⊢[PRAAx] le (observationClock s zero b) K)
    (hK1 : Γ ⊢[PRAAx] le (observationClock σ one b) K)
    (hP0 : Γ ⊢[PRAAx] le (observationClock s zero b) p)
    (hP1 : Γ ⊢[PRAAx] le (observationClock σ one b) p)
    (hL1 : Γ ⊢[PRAAx] le (observationClock σ one b) l)
    (hk : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock s) k)
    (hvp : Γ ⊢[PRAAx] le v p) (hvl : Γ ⊢[PRAAx] le v l)
    (mesh : Γ ⊢[PRAAx] le (num 16*(B*B)*(one+B)*unit σ) b)
    (phase : Γ ⊢[PRAAx] le (num 16*(one+B)*b*unit σ) (unit p))
    (retime : Γ ⊢[PRAAx] le ((two*(B+num 6))*(one+B)*unit σ) (unit v))
    (value : Γ ⊢[PRAAx] le (num 8*b*unit σ) (unit s))
    (taylor : Γ ⊢[PRAAx] le
      (magnitude q J*outerNumerator J*outerNumerator J*outerNumerator J*unit σ) b) :
    Γ ⊢[PRAAx] distanceBounded (logarithmicHead q o c l K p a b j (b*H) b X)
      (qnegative (GaussianRationalHornerDerivative.evaluate
        (tableAt q o J k (coefficientPrecisionFor q J k)) (centeredVertex J b H a j)))
      (num 7) (unit σ) := by
  have hU := unit_positive (Γ := Γ) σ
  have hF : Γ ⊢[PRAAx] RawCharacterFractionalLogName.source q o a b b :=
    .andI hq (.andI ho (.andI hb (.andI ha hb)))
  have transfer := logarithmic_head_at_two_cutoffs σ X Y q o c l K K p a b g j (b*H) b hF hRaw
    hg hgb hgap hX hY1 hC1 hK1 hK1 hP1 hL1
  have atY := logarithmic_head_against_derivative_at_gap σ s Y q o J k a b g H j c l K p v B hq
    ho hb ha hr hj hH hRaw hg hgb hgap hY0 hC0 hK0 hP0 hk hYB hBb hvp hvl mesh phase retime value
    taylor
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ two (num 5) (unit σ) hU transfer atY)

private theorem character_clock_monotone (x p : PTm n) (h : Γ ⊢[PRAAx] le x p) :
    Γ ⊢[PRAAx] le (characterClock x) (characterClock p) :=
  add_le_add_left (num 552) (add_le_add_right (num 526) h)

private theorem seven_le_observation (s k b : PTm n) :
    Γ ⊢[PRAAx] le (num 7) (observationClock s k b) :=
  le_trans (le_add_right (num 7) _) (le_add_left _ (succ s))

/-- **The finite Euler head against the logarithmic derivative of the scheduled table.** At a
vertex with gap `g` where the scheduled Taylor value `V` is at least `1/G`, the finite Euler head
at a cutoff `X` above the floors is close to `-V' / V`, where `V'` is the Horner derivative of the
scheduled table. The only hypotheses besides the lower bound `guard` are inequalities between the
parameters. -/
theorem euler_head_against_derivative_quotient
    (σ s X Y E q o J k a b g H j c l floor p v B G : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] lt b a)
    (hr : Γ ⊢[PRAAx] le a (num 4*b)) (hj : Γ ⊢[PRAAx] lt j (two*(b*H)))
    (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hE : Γ ⊢[PRAAx] le one E)
    (hg : Γ ⊢[PRAAx] le one g) (hgb : Γ ⊢[PRAAx] le g b) (hgap : Γ ⊢[PRAAx] gap g a b)
    (hσs : Γ ⊢[PRAAx] le σ s)
    (hXE : Γ ⊢[PRAAx] le (threshold b E) X)
    (hX0 : Γ ⊢[PRAAx] le (stage (tailIndex σ zero b) zero b) X)
    (hX1 : Γ ⊢[PRAAx] le (stage (tailIndex σ one g) one g) X)
    (hY0 : Γ ⊢[PRAAx] le (stage (tailIndex s zero g) zero g) Y)
    (hY1 : Γ ⊢[PRAAx] le (stage (tailIndex σ one g) one g) Y)
    (hYB : Γ ⊢[PRAAx] le Y (unit B)) (hBb : Γ ⊢[PRAAx] le B b)
    (hc : Γ ⊢[PRAAx] le (characterClock p) c)
    (hfloor : Γ ⊢[PRAAx] le (clockFloor σ s b) floor)
    (hp : Γ ⊢[PRAAx] le (clockFloor σ s b) p)
    (hl : Γ ⊢[PRAAx] le (observationClock σ one b) l)
    (hk : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock s) k)
    (hvp : Γ ⊢[PRAAx] le v p) (hvl : Γ ⊢[PRAAx] le v l)
    (mesh : Γ ⊢[PRAAx] le (num 16*(B*B)*(one+B)*unit σ) b)
    (phase : Γ ⊢[PRAAx] le (num 16*(one+B)*b*unit σ) (unit p))
    (retime : Γ ⊢[PRAAx] le ((two*(B+num 6))*(one+B)*unit σ) (unit v))
    (value : Γ ⊢[PRAAx] le (num 8*b*unit σ) (unit s))
    (taylor : Γ ⊢[PRAAx] le
      (magnitude q J*outerNumerator J*outerNumerator J*outerNumerator J*unit σ) b)
    (hG : Γ ⊢[PRAAx] le one G) (hs : Γ ⊢[PRAAx] le (num 8*G) (unit σ))
    (guard : Γ ⊢[PRAAx] lower (scheduled q o J k (centeredVertex J b H a j)) one G) :
    let K := cutoffClock X floor p a b j (b*H) b
    let z := centeredVertex J b H a j
    Γ ⊢[PRAAx] distanceBounded (eulerHead q o c l K p a b j (b*H) b X)
      (quotient
        (qnegative (GaussianRationalHornerDerivative.evaluate
          (tableAt q o J k (coefficientPrecisionFor q J k)) z))
        (scheduled q o J k z))
      (((two*G)*errorNumerator X l p E)*unit σ+
        (num 7*(two*G)+derivativeCap q J*((two*G)*G*num 4))*errorDenominator l p E)
      (errorDenominator l p E*unit σ) := by
  intro K z
  let O0 := observationClock σ zero b
  let O1 := observationClock σ one b
  let O2 := observationClock s zero b
  let F := clockFloor σ s b
  have f0 : Γ ⊢[PRAAx] le O0 F := le_trans (le_add_right O0 O1) (le_add_right (O0+O1) O2)
  have f1 : Γ ⊢[PRAAx] le O1 F := le_trans (le_add_left O1 O0) (le_add_right (O0+O1) O2)
  have f2 : Γ ⊢[PRAAx] le O2 F := le_add_left O2 (O0+O1)
  have hKfloor : Γ ⊢[PRAAx] le floor K := clock_accepts_floor X floor p a b j (b*H) b
  have hFK : Γ ⊢[PRAAx] le F K := le_trans hfloor hKfloor
  have hc' : Γ ⊢[PRAAx] le (phasePrecisionFloor p) c :=
    le_trans (le_add_left (phasePrecisionFloor p) (num 552)) hc
  have h552 : Γ ⊢[PRAAx] le (num 552) c := le_trans (le_add_right (num 552) _) hc
  have h7 : Γ ⊢[PRAAx] le (num 7) p :=
    le_trans (seven_le_observation σ zero b) (le_trans f0 hp)
  have hRaw : Γ ⊢[PRAAx] RetainedPrimePowerEulerLine.source q o c p b :=
    .andI hq (.andI ho (.andI h552 (.andI h7 hb)))
  have clockC (x : PTm n) (hx : Γ ⊢[PRAAx] le x F) : Γ ⊢[PRAAx] le (characterClock x) c :=
    le_trans (character_clock_monotone x p (le_trans hx hp)) hc
  have derivative := logarithmic_head_against_derivative_at_cutoff σ s X Y q o J k a b g H j c l K
    p v B hq ho hb ha hr hj hH hRaw hg hgb hgap hX1 hY0 hY1 hYB hBb (clockC O2 f2) (clockC O1 f1)
    (le_trans f2 hFK) (le_trans f1 hFK) (le_trans f2 hp) (le_trans f1 hp) hl hk hvp hvl mesh phase
    retime value taylor
  have cap : Γ ⊢[PRAAx] bounded
      (qnegative (GaussianRationalHornerDerivative.evaluate
        (tableAt q o J k (coefficientPrecisionFor q J k)) z)) (derivativeCap q J) one :=
    bounded_negative _ _ _ (le_refl one)
      (scheduled_derivative_bounded q o J k z (Common.pos_of_one_le hq) ho
        (taylor_source q o J a b H j hq ho hb ha hr (le_of_lt hj) hH).andE₂.andE₂.andE₂)
  have hkσ : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock σ) k :=
    le_trans (add_le_add_right (num 543) hσs) hk
  exact euler_head_against_scheduled_quotient σ X E q o J k a b H j c l floor p G
    (derivativeCap q J) (num 7) _ hq ho hb ha hr (le_of_lt hj) hH hRaw hc' hE hXE hX0
    (clockC O0 f0) (le_trans f0 hfloor) (le_trans f0 hp) hkσ hG hs guard cap derivative

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerIncrementEulerHead
