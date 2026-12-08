import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerDirichletHead
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedTaylorRightDividedDifference
import IPRADerivations.Analysis.Names.Differences.GaussianNamedDifference

/-!
# The Horner derivative of the scheduled table from increments of literal prefixes

Let `o < count q` be a nonprincipal character ordinal, `1 < a/b ≤ 4`, and let
`z = centeredVertex J b H a j`, `w = centeredVertex J b H a (j+1)` be two vertically adjacent
vertices of the mesh `1/b`, at the points `s` and `s + i/b`.

* `prefix_increment_against_derivative`: for every late cutoff `X` and late clocks, the scaled
  increment `(-i·b)·(P_X(s + i/b) - P_X(s))` of the literal Dirichlet prefix
  `P_X(s) = Σ_{n ≤ X} χ(n)·n^(-s)` is within

      8·b / 2^s + magnitude q J · (outerNumerator J)^3 / b

  of the Horner derivative of the scheduled Taylor table at `z`. The first term is the value
  comparison at the two vertices; the second is the second-order term of the Taylor polynomial,
  which does not depend on the distance of `s` from one.
* `logarithmic_head_against_derivative`: if in addition the order-one head
  `logarithmicHead … X = Σ_{n ≤ X} χ(n)·log n·n^(-s)` is within `A / D` of the negative of that
  scaled increment (hypothesis `increment`), it is within an explicit radius of the negative of the
  Horner derivative.

The hypothesis `increment` concerns finite sums only. It is not derived here.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerPrefixIncrement

open_ipra
open LeanProofs.IPRA.Analysis
open GeneratedExponentTables (count)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianNamedDifference (difference_distance negative_distance)
open GaussianRationalHorner (ofGaussian_represents positive_product qmul)
open GaussianRationalMetric (bounded bounded_of_same_denominator distanceBounded qnegative qsub)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_common_factor)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qadd_sub_cancel qsub_congr)
open QuadraticRightBoxGrid (centeredVertex)
open QuarticTaylorBudgets (coefficientPrecisionFor)
open RetainedRightOrdinateDifference (centered_vertex_succ inverseOrdinateStep
  inverse_ordinate_step_bound ordinate_step_inverse ordinateStep)
open RetainedTaylorDegreeBudget (outerNumerator magnitude)
open RetainedTaylorHornerRefinement (tableAt)
open RetainedTaylorRightDividedDifference (scheduled_derivative_error_at_step)
open RawCharacterFractionalLogName (tailIndex observationClock characterClock)
open RawCharacterFractionalLogTail (stage)
open RawCharacterPrunedSampling (shortPrefix)
open RetainedVaryingEulerProduct (logarithmicHead)
open PrimeWindowTowerDirichletHead (prefix_against_scheduled taylor_source)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem step_bound (S : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] bounded (ordinateStep S) one S := by
  have norm : Γ ⊢[PRAAx]
      ComplexLogarithmRemainder.normSq (ComplexPhase.numerator one zero : PTm n) ≐ one := by
    apply deriveNat
    rw [ComplexPhase.numerator,ComplexLogarithmRemainder.normSq_code (Γ := Γ)]
    simp [ZT.toZ,ZT.ofNat]
  exact bounded_of_same_denominator hS (ofGaussian_represents _ _ hS)
    (le_congr norm.eqSymm (by ipra_ring) (le_refl one))

/-- **The Horner derivative from prefix increments.** The scaled vertical increment of a late
literal Dirichlet prefix approximates the Horner derivative of the scheduled Taylor table at every
vertex to the right of one. -/
theorem prefix_increment_against_derivative (s X q o J k a b H j c K p : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] lt b a)
    (hr : Γ ⊢[PRAAx] le a (num 4*b)) (hj : Γ ⊢[PRAAx] lt j (two*(b*H)))
    (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hRaw : Γ ⊢[PRAAx] RetainedPrimePowerEulerLine.source q o c p b)
    (hX : Γ ⊢[PRAAx] le (stage (tailIndex s zero b) zero b) X)
    (hC : Γ ⊢[PRAAx] le (characterClock (observationClock s zero b)) c)
    (hK : Γ ⊢[PRAAx] le (observationClock s zero b) K)
    (hP : Γ ⊢[PRAAx] le (observationClock s zero b) p)
    (hk : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock s) k) :
    let C := tableAt q o J k (coefficientPrecisionFor q J k)
    let R := outerNumerator J
    Γ ⊢[PRAAx] distanceBounded
      (qmul (inverseOrdinateStep b)
        (qsub (shortPrefix X q o c K p a b (succ j) (b*H) b)
          (shortPrefix X q o c K p a b j (b*H) b)))
      (GaussianRationalHornerDerivative.evaluate C (centeredVertex J b H a j))
      ((b*(num 4+num 4))*b+(magnitude q J*R*R*R)*unit s) (unit s*b) := by
  intro C R
  let z := centeredVertex J b H a j
  let w := centeredVertex J b H a (succ j)
  let u := inverseOrdinateStep b
  let t := ordinateStep b
  have hU := unit_positive (Γ := Γ) s
  have hjz : Γ ⊢[PRAAx] le j (two*(b*H)) := le_of_lt hj
  have hjw : Γ ⊢[PRAAx] le (succ j) (two*(b*H)) := hj
  have atW := prefix_against_scheduled s X q o J k a b H (succ j) c K p hq ho hb ha hr hjw hH
    hRaw hX hC hK hP hk
  have atZ := prefix_against_scheduled s X q o J k a b H j c K p hq ho hb ha hr hjz hH
    hRaw hX hC hK hP hk
  have diff := difference_distance _ _ _ _ (num 4) (num 4) (unit s) hU atW atZ
  have scaled := distance_mul_left_one hU (inverse_ordinate_step_bound b) diff
  have srcZ := taylor_source q o J a b H j hq ho hb ha hr hjz hH
  have srcW := taylor_source q o J a b H (succ j) hq ho hb ha hr hjw hH
  have can := GaussianRationalHorner.ofGaussian_canonical (Γ := Γ)
    (ComplexPhase.numerator one zero) b hb
  have eqStep : Γ ⊢[PRAAx] qsub w z ≐ t :=
    (qsub_congr (centered_vertex_succ J b H a j hb).eqSymm (.eqRefl _)).eqTrans
      (qadd_sub_cancel z t can)
  have taylor := scheduled_derivative_error_at_step q o J k z w t u b (Common.pos_of_one_le hq)
    ho hb srcZ.andE₂.andE₂ srcW.andE₂.andE₂ eqStep (step_bound b hb) (ordinate_step_inverse b hb)
  have both := distance_triangle_common_factor _ _ _ _ (unit s) _ b one hU hb (le_refl one)
    (distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (Common.mul_one_right (unit s)).eqSymm
      scaled)
    (distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (Common.mul_one_right b).eqSymm taylor)
  exact distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (Common.mul_one_right _) both

/-- **The order-one head against the Horner derivative, from the increment of the prefix.** If
the order-one head is within `A / D` of the negative scaled increment of the literal prefix, it is
within an explicit radius of the negative Horner derivative of the scheduled table. -/
theorem logarithmic_head_against_derivative (s X q o J k a b H j c l K p A D : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] lt b a)
    (hr : Γ ⊢[PRAAx] le a (num 4*b)) (hj : Γ ⊢[PRAAx] lt j (two*(b*H)))
    (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hRaw : Γ ⊢[PRAAx] RetainedPrimePowerEulerLine.source q o c p b)
    (hX : Γ ⊢[PRAAx] le (stage (tailIndex s zero b) zero b) X)
    (hC : Γ ⊢[PRAAx] le (characterClock (observationClock s zero b)) c)
    (hK : Γ ⊢[PRAAx] le (observationClock s zero b) K)
    (hP : Γ ⊢[PRAAx] le (observationClock s zero b) p)
    (hk : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock s) k)
    (hD : Γ ⊢[PRAAx] le one D)
    (increment : Γ ⊢[PRAAx] distanceBounded (logarithmicHead q o c l K p a b j (b*H) b X)
      (qnegative (qmul (inverseOrdinateStep b)
        (qsub (shortPrefix X q o c K p a b (succ j) (b*H) b)
          (shortPrefix X q o c K p a b j (b*H) b)))) A D) :
    let C := tableAt q o J k (coefficientPrecisionFor q J k)
    let R := outerNumerator J
    Γ ⊢[PRAAx] distanceBounded (logarithmicHead q o c l K p a b j (b*H) b X)
      (qnegative (GaussianRationalHornerDerivative.evaluate C (centeredVertex J b H a j)))
      (A*(unit s*b)+((b*(num 4+num 4))*b+(magnitude q J*R*R*R)*unit s)*D) (D*(unit s*b)) := by
  intro C R
  have hU := unit_positive (Γ := Γ) s
  have hZ : Γ ⊢[PRAAx] le one (unit s*b) := positive_product _ _ hU hb
  have main := negative_distance _ _ _ _ hZ
    (prefix_increment_against_derivative s X q o J k a b H j c K p hq ho hb ha hr hj hH hRaw hX
      hC hK hP hk)
  have both := distance_triangle_common_factor _ _ _ _ D _ (unit s*b) one hD hZ (le_refl one)
    (distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (Common.mul_one_right D).eqSymm increment)
    (distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (Common.mul_one_right (unit s*b)).eqSymm
      main)
  exact distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (Common.mul_one_right _) both

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerPrefixIncrement
