import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerIncrementLogHead
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerPrefixIncrement
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerGapHeads

/-!
# The order-one head against the Horner derivative of the scheduled table

Let `o < count q` be a nonprincipal character ordinal, let `g` be a gap for the real part `a/b`
(`a/b ≥ 1 + 1/g`, `a/b ≤ 4`), and let `z = centeredVertex J b H a j` be a vertex of the mesh `1/b`.
The cutoff `Y` of the heads satisfies `Y ≤ 2^B` with `B ≤ b`; its lower bound depends on the gap
only.

* `head_against_prefix_increment_paid`: under three inequalities between the mesh, the cutoff
  exponent `B` and the clocks, the order-one head `Σ_{n ≤ Y} χ(n)·log n·n^(-s)` is within
  `3 / 2^σ` of the negative scaled increment of the literal prefix. No hypothesis on a gap is
  used; the real part is at least one.
* `prefix_increment_against_derivative_at_gap`: the scaled increment of the literal prefix against
  the Horner derivative of the scheduled table, as
  `PrimeWindowTowerPrefixIncrement.prefix_increment_against_derivative`, for every cutoff above
  the gap floor `stage (tailIndex s zero g) zero g`.
* `logarithmic_head_against_derivative_at_gap`: the order-one head at the cutoff `Y` is within
  `5 / 2^σ` of the negative Horner derivative of the scheduled table at `z`.

The five numerical hypotheses of the last statement are

    16·B²·(1+B)·2^σ ≤ b            (second-order phase error, summed harmonically),
    16·(1+B)·b·2^σ ≤ 2^p           (rounding of the phases),
    2·(B+6)·(1+B)·2^σ ≤ 2^v        (retiming of the linear term, `v ≤ p`, `v ≤ l`),
    8·b·2^σ ≤ 2^s                  (value comparison at the two vertices),
    magnitude q J·(outerNumerator J)³·2^σ ≤ b   (second-order term of the Taylor polynomial).

They are satisfied by a sufficiently fine dyadic mesh and sufficiently late clocks, because `B`
may be taken to grow linearly with `s`.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerIncrementDerivative

open_ipra
open LeanProofs.IPRA.Analysis
open GeneratedExponentTables (count)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianNamedDifference (difference_distance negative_distance)
open GaussianRationalHorner (ofGaussian_represents positive_product qmul)
open GaussianRationalMetric (bounded bounded_of_same_denominator distanceBounded qnegative qsub)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_triangle_same
  distance_triangle_common_factor)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qadd_sub_cancel qsub_congr)
open QuadraticRightBoxGrid (centeredVertex)
open QuarticTaylorBudgets (coefficientPrecisionFor)
open RawCharacterDyadicRate (gap)
open RetainedPhaseIncrementSamples (errorDenominator errorNumerator)
open RetainedRightOrdinateDifference (centered_vertex_succ inverseOrdinateStep
  inverse_ordinate_step_bound ordinate_step_inverse ordinateStep)
open RetainedTaylorDegreeBudget (outerNumerator magnitude)
open RetainedTaylorHornerRefinement (tableAt)
open RetainedTaylorRightDividedDifference (scheduled_derivative_error_at_step)
open RawCharacterFractionalLogName (tailIndex observationClock characterClock)
open RawCharacterFractionalLogTail (stage)
open RawCharacterPrunedSampling (shortPrefix)
open RetainedVaryingEulerProduct (logarithmicHead)
open PrimeWindowTowerDirichletHead (taylor_source)
open PrimeWindowTowerGapHeads (prefix_against_scheduled_at_gap)
open PrimeWindowTowerIncrementLogHead (head_against_prefix_increment)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- **The order-one head against the scaled increment, with a paid radius.** At a real part
`a/b ≥ 1`, for a cutoff `X ≤ 2^B` with `B ≤ D`, a mesh `D ≥ 16·B²·(1+B)·2^σ`, a phase clock with
`2^p ≥ 16·(1+B)·D·2^σ` and a retiming clock `v ≤ p, l` with `2^v ≥ 2·(B+6)·(1+B)·2^σ`, the
order-one head is within `3 / 2^σ` of the negative scaled increment of the literal prefix. -/
theorem head_against_prefix_increment_paid (σ q o c K p l v a b tpos tneg D X B : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hc : Γ ⊢[PRAAx] le (num 552) c) (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le b a)
    (hD : Γ ⊢[PRAAx] le one D) (hB : Γ ⊢[PRAAx] le X (unit B)) (hBD : Γ ⊢[PRAAx] le B D)
    (hvp : Γ ⊢[PRAAx] le v p) (hvl : Γ ⊢[PRAAx] le v l)
    (mesh : Γ ⊢[PRAAx] le (num 16*(B*B)*(one+B)*unit σ) D)
    (phase : Γ ⊢[PRAAx] le (num 16*(one+B)*D*unit σ) (unit p))
    (retime : Γ ⊢[PRAAx] le ((two*(B+num 6))*(one+B)*unit σ) (unit v)) :
    Γ ⊢[PRAAx] distanceBounded (logarithmicHead q o c l K p a b tpos tneg D X)
      (qnegative (qmul (inverseOrdinateStep D)
        (qsub (shortPrefix X q o c K p a b (succ tpos) tneg D)
          (shortPrefix X q o c K p a b tpos tneg D))))
      (num 3) (unit σ) :=
  have hps : Γ ⊢[PRAAx] le p (p+l) := le_add_right p l
  have hPQ : Γ ⊢[PRAAx] le (unit p) (unit (p+l)) := unit_monotone hps
  distance_radius_mono _ _ _ _ (num 3) (unit σ)
    (positive_product _ _ (positive_product _ _ (positive_product _ _ hD (unit_positive p))
      (unit_positive (p+l))) (unit_positive v))
    (unit_positive σ)
    (by unfold errorNumerator
        ipra_le 𝔞 (unit p) * 𝔞 (unit (p+l)) * 𝔞 (unit v) * sl mesh +
          𝔞 D * 𝔞 (unit (p+l)) * 𝔞 (unit v) * sl phase +
          2 * 𝔞 D ^ 2 * (1 + 𝔞 B) * 𝔞 (unit v) * 𝔞 (unit σ) * sl hPQ +
          𝔞 D * 𝔞 (unit p) * 𝔞 (unit (p+l)) * sl retime)
    (head_against_prefix_increment q o c K p (p+l) l v a b tpos tneg D X B hq ho hc hb ha hD hB
      hBD hvp hvl hps (le_add_left l p))

private theorem step_bound (S : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] bounded (ordinateStep S) one S :=
  bounded_of_same_denominator hS (ofGaussian_represents _ _ hS)
    (le_congr (Prf.eqSymm (by
        apply deriveNat
        rw [ComplexPhase.numerator, ComplexLogarithmRemainder.normSq_code (Γ := Γ)]
        simp [ZT.toZ, ZT.ofNat]))
      (one_mul one).eqSymm (le_refl one))

/-- **The Horner derivative from prefix increments, at the gap floor.** The scaled vertical
increment of a literal Dirichlet prefix, at any cutoff above the floor determined by the precision
and the gap, approximates the Horner derivative of the scheduled Taylor table at the vertex. -/
theorem prefix_increment_against_derivative_at_gap (s X q o J k a b g H j c K p : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] lt b a)
    (hr : Γ ⊢[PRAAx] le a (num 4*b)) (hj : Γ ⊢[PRAAx] lt j (two*(b*H)))
    (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hRaw : Γ ⊢[PRAAx] RetainedPrimePowerEulerLine.source q o c p b)
    (hg : Γ ⊢[PRAAx] le one g) (hgb : Γ ⊢[PRAAx] le g b) (hgap : Γ ⊢[PRAAx] gap g a b)
    (hX : Γ ⊢[PRAAx] le (stage (tailIndex s zero g) zero g) X)
    (hC : Γ ⊢[PRAAx] le (characterClock (observationClock s zero b)) c)
    (hK : Γ ⊢[PRAAx] le (observationClock s zero b) K)
    (hP : Γ ⊢[PRAAx] le (observationClock s zero b) p)
    (hk : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock s) k) :
    Γ ⊢[PRAAx] distanceBounded
      (qmul (inverseOrdinateStep b)
        (qsub (shortPrefix X q o c K p a b (succ j) (b*H) b)
          (shortPrefix X q o c K p a b j (b*H) b)))
      (GaussianRationalHornerDerivative.evaluate
        (tableAt q o J k (coefficientPrecisionFor q J k)) (centeredVertex J b H a j))
      ((b*(num 4+num 4))*b+
        (magnitude q J*outerNumerator J*outerNumerator J*outerNumerator J)*unit s)
      (unit s*b) :=
  let z := centeredVertex J b H a j
  let w := centeredVertex J b H a (succ j)
  let t := ordinateStep b
  have hU := unit_positive (Γ := Γ) s
  distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (Common.mul_one_right _)
    (distance_triangle_common_factor _ _ _ _ (unit s) _ b one hU hb (le_refl one)
      (distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (Common.mul_one_right (unit s)).eqSymm
        (distance_mul_left_one hU (inverse_ordinate_step_bound b)
          (difference_distance _ _ _ _ (num 4) (num 4) (unit s) hU
            (prefix_against_scheduled_at_gap s X q o J k a b g H (succ j) c K p hq ho hb ha hr hj
              hH hRaw hg hgb hgap hX hC hK hP hk)
            (prefix_against_scheduled_at_gap s X q o J k a b g H j c K p hq ho hb ha hr
              (le_of_lt hj) hH hRaw hg hgb hgap hX hC hK hP hk))))
      (distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (Common.mul_one_right b).eqSymm
        (scheduled_derivative_error_at_step q o J k z w t (inverseOrdinateStep b) b
          (Common.pos_of_one_le hq) ho hb
          (taylor_source q o J a b H j hq ho hb ha hr (le_of_lt hj) hH).andE₂.andE₂
          (taylor_source q o J a b H (succ j) hq ho hb ha hr hj hH).andE₂.andE₂
          ((qsub_congr (centered_vertex_succ J b H a j hb).eqSymm (.eqRefl _)).eqTrans
            (qadd_sub_cancel z t (GaussianRationalHorner.ofGaussian_canonical _ b hb)))
          (step_bound b hb) (ordinate_step_inverse b hb))))

/-- **The order-one head against the Horner derivative, at the gap floor.** For a cutoff `Y`
between the gap floor and `2^B`, `B ≤ b`, and a mesh and clocks that satisfy the five numerical
hypotheses, the order-one head `Σ_{n ≤ Y} χ(n)·log n·n^(-s)` at the vertex `centeredVertex J b H a j`
is within `5 / 2^σ` of the negative Horner derivative of the scheduled Taylor table. -/
theorem logarithmic_head_against_derivative_at_gap (σ s Y q o J k a b g H j c l K p v B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] lt b a)
    (hr : Γ ⊢[PRAAx] le a (num 4*b)) (hj : Γ ⊢[PRAAx] lt j (two*(b*H)))
    (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hRaw : Γ ⊢[PRAAx] RetainedPrimePowerEulerLine.source q o c p b)
    (hg : Γ ⊢[PRAAx] le one g) (hgb : Γ ⊢[PRAAx] le g b) (hgap : Γ ⊢[PRAAx] gap g a b)
    (hY : Γ ⊢[PRAAx] le (stage (tailIndex s zero g) zero g) Y)
    (hC : Γ ⊢[PRAAx] le (characterClock (observationClock s zero b)) c)
    (hK : Γ ⊢[PRAAx] le (observationClock s zero b) K)
    (hP : Γ ⊢[PRAAx] le (observationClock s zero b) p)
    (hk : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock s) k)
    (hYB : Γ ⊢[PRAAx] le Y (unit B)) (hBb : Γ ⊢[PRAAx] le B b)
    (hvp : Γ ⊢[PRAAx] le v p) (hvl : Γ ⊢[PRAAx] le v l)
    (mesh : Γ ⊢[PRAAx] le (num 16*(B*B)*(one+B)*unit σ) b)
    (phase : Γ ⊢[PRAAx] le (num 16*(one+B)*b*unit σ) (unit p))
    (retime : Γ ⊢[PRAAx] le ((two*(B+num 6))*(one+B)*unit σ) (unit v))
    (value : Γ ⊢[PRAAx] le (num 8*b*unit σ) (unit s))
    (taylor : Γ ⊢[PRAAx] le
      (magnitude q J*outerNumerator J*outerNumerator J*outerNumerator J*unit σ) b) :
    Γ ⊢[PRAAx] distanceBounded (logarithmicHead q o c l K p a b j (b*H) b Y)
      (qnegative (GaussianRationalHornerDerivative.evaluate
        (tableAt q o J k (coefficientPrecisionFor q J k)) (centeredVertex J b H a j)))
      (num 5) (unit σ) :=
  let W := unit σ
  have hW := unit_positive (Γ := Γ) σ
  distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ (num 3) two W hW
      (head_against_prefix_increment_paid σ q o c K p l v a b j (b*H) b Y B
        (Common.pos_of_one_le hq) ho hRaw.andE₂.andE₂.andE₁ hb (le_of_lt ha) hb hYB hBb hvp hvl
        mesh phase retime)
      (negative_distance _ _ _ _ hW
        (distance_radius_mono _ _ _ _ two W (positive_product _ _ (unit_positive s) hb) hW
          (by ipra_le 𝔞 b * sl value + 𝔞 (unit s) * sl taylor)
          (prefix_increment_against_derivative_at_gap s Y q o J k a b g H j c K p hq ho hb ha hr
            hj hH hRaw hg hgb hgap hY hC hK hP hk))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerIncrementDerivative
