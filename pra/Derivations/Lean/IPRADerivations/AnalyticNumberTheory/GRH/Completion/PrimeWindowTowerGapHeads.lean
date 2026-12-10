import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerDirichletHead
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedVaryingEulerLogQuotient

/-!
# The finite heads at a cutoff that depends on the gap only

A gap `g` for the point `s = a/b + i·t` is a positive number with `a/b ≥ 1 + 1/g`
(`RawCharacterDyadicRate.gap g a b`). The cutoff floors below are functions of the requested
precision and of `g`; they do not depend on the denominator `b` of the mesh.

* `prefix_against_name_at_gap`: the literal Dirichlet prefix `Σ_{n ≤ X} χ(n)·n^(-s)` is within
  `1 / 2^s` of the order-zero fractional-log name, for `X ≥ stage (tailIndex s zero g) zero g`.
* `logarithmic_head_against_name_at_gap`: the order-one head `Σ_{n ≤ X} χ(n)·log n·n^(-s)` is
  within `1 / 2^s` of the order-one name, for `X ≥ stage (tailIndex s one g) one g`.
* `prefix_against_scheduled_at_gap`: at a vertex `centeredVertex J b H a j` to the right of one the
  literal prefix is within `4 / 2^s` of the scheduled Taylor value, at the gap floor.
* `euler_order_zero_head`: the order-zero Euler moment is the finite Euler head.
* `euler_head_against_named_quotient_at_gap`: the finite Euler head `Σ_{n ≤ X} Λ(n)·χ(n)·n^(-s)`
  is within an explicit error of the quotient of the order-one name by the order-zero name, for
  `X ≥ namedCutoff s g zero`.

The clocks still depend on `b`; only the cutoffs matter for the comparison of increments on a
fine mesh.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerGapHeads

open_ipra
open LeanProofs.IPRA (shiftBody inst2_shiftBody)
open LeanProofs.IPRA.Analysis
open GeneratedExponentTables (count)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalHorner (qmul qmul_canonical qzero)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same)
open GaussianRationalFiniteSum (sum sum_canonical)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalQuotientPerturbation (quotient)
open GaussianRationalReciprocal (power_zero qone)
open GaussianRationalReconstruction (qsub_zero_right)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianNameEquivalence (cross_diagonal_at)
open QuadraticRightBoxGrid (centeredVertex)
open RawCharacterDyadicRate (gap)
open RawCharacterFractionalLogName (tailIndex observationClock characterClock)
open RawCharacterFractionalLogTail (stage)
open RawCharacterFractionalNameAgreement (zero_head)
open RawCharacterPrunedSampling (shortPrefix)
open RetainedFractionalVertexAgreement (cross_agreement)
open RetainedMobiusRightStripLower (denominatorLinear)
open RetainedTaylorEvaluationName (scheduled)
open RetainedVaryingEulerCoefficient (eulerTerm)
open RetainedVaryingEulerCutoff (data subst_data eulerBody euler_body_at)
open RetainedVaryingEulerCutoffClock (cutoffClock)
open RetainedVaryingEulerLogCutoff (orderData subst_orderData eulerOrderBody dirichletOrderBody
  weighted_body_at cutoffData)
open RetainedVaryingEulerLogPrecision (dirichlet_factor_as_log_prefix
  dirichlet_factor_against_name_at_gap)
open RetainedVaryingEulerLogQuotient (euler_moment_against_refined_quotient_at_gap)
open RetainedVaryingEulerLogRecurrence (namedCutoff namedClock nameData namedOrderBody factorError)
open RetainedVaryingEulerProduct (eulerHead logarithmicHead)
open PrimeWindowTowerDirichletHead (taylor_source)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The literal Dirichlet prefix against the order-zero name, at the gap floor. -/
theorem prefix_against_name_at_gap (s X q o c l K p a b g u v den : PTm n)
    (hs : Γ ⊢[PRAAx] RawCharacterFractionalLogName.source q o a b den)
    (hs' : Γ ⊢[PRAAx] RetainedPrimePowerEulerLine.source q o c p den)
    (hg : Γ ⊢[PRAAx] le one g) (hgb : Γ ⊢[PRAAx] le g b) (hgap : Γ ⊢[PRAAx] gap g a b)
    (hX : Γ ⊢[PRAAx] le (stage (tailIndex s zero g) zero g) X)
    (hC : Γ ⊢[PRAAx] le (characterClock (observationClock s zero b)) c)
    (hK : Γ ⊢[PRAAx] le (observationClock s zero b) K)
    (hP : Γ ⊢[PRAAx] le (observationClock s zero b) p)
    (hL : Γ ⊢[PRAAx] le (observationClock s zero b) l) :
    Γ ⊢[PRAAx] distanceBounded (shortPrefix X q o c K p a b u v den)
      (ap2 RawCharacterFractionalLogName.nameF s
        (RawCharacterFractionalLogName.data q o a b u v den zero)) one (unit s) :=
  distance_congr
    ((dirichlet_factor_as_log_prefix q o c l K p a b u v den X zero zero hs.andE₁).eqTrans
      (zero_head X q o c K p l a b u v den hs.andE₁))
    (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (dirichlet_factor_against_name_at_gap s q o c l K p a b g u v den X zero zero hs hs' hg hgb
      hgap hX hC hK hP hL)

/-- The order-one head against the order-one name, at the gap floor. -/
theorem logarithmic_head_against_name_at_gap (s X q o c l K p a b g u v den : PTm n)
    (hs : Γ ⊢[PRAAx] RawCharacterFractionalLogName.source q o a b den)
    (hs' : Γ ⊢[PRAAx] RetainedPrimePowerEulerLine.source q o c p den)
    (hg : Γ ⊢[PRAAx] le one g) (hgb : Γ ⊢[PRAAx] le g b) (hgap : Γ ⊢[PRAAx] gap g a b)
    (hX : Γ ⊢[PRAAx] le (stage (tailIndex s one g) one g) X)
    (hC : Γ ⊢[PRAAx] le (characterClock (observationClock s one b)) c)
    (hK : Γ ⊢[PRAAx] le (observationClock s one b) K)
    (hP : Γ ⊢[PRAAx] le (observationClock s one b) p)
    (hL : Γ ⊢[PRAAx] le (observationClock s one b) l) :
    Γ ⊢[PRAAx] distanceBounded (logarithmicHead q o c l K p a b u v den X)
      (ap2 RawCharacterFractionalLogName.nameF s
        (RawCharacterFractionalLogName.data q o a b u v den one)) one (unit s) :=
  distance_congr (dirichlet_factor_as_log_prefix q o c l K p a b u v den X zero one hs.andE₁)
    (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (dirichlet_factor_against_name_at_gap s q o c l K p a b g u v den X zero one hs hs' hg hgb
      hgap hX hC hK hP hL)

/-- A literal Dirichlet prefix at the gap floor is within `4 / 2^s` of the scheduled Taylor value
at the same vertex to the right of one. -/
theorem prefix_against_scheduled_at_gap (s M q o J k a b g H j c K p : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] lt b a)
    (hr : Γ ⊢[PRAAx] le a (num 4*b)) (hj : Γ ⊢[PRAAx] le j (two*(b*H)))
    (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hRaw : Γ ⊢[PRAAx] RetainedPrimePowerEulerLine.source q o c p b)
    (hg : Γ ⊢[PRAAx] le one g) (hgb : Γ ⊢[PRAAx] le g b) (hgap : Γ ⊢[PRAAx] gap g a b)
    (hM : Γ ⊢[PRAAx] le (stage (tailIndex s zero g) zero g) M)
    (hC : Γ ⊢[PRAAx] le (characterClock (observationClock s zero b)) c)
    (hK : Γ ⊢[PRAAx] le (observationClock s zero b) K)
    (hP : Γ ⊢[PRAAx] le (observationClock s zero b) p)
    (hk : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock s) k) :
    Γ ⊢[PRAAx] distanceBounded (shortPrefix M q o c K p a b j (b*H) b)
      (scheduled q o J k (centeredVertex J b H a j)) (num 4) (unit s) :=
  let z := centeredVertex J b H a j
  have hU := unit_positive (Γ := Γ) s
  distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ (one+two) one (unit s) hU
      (distance_triangle_same _ _ _ one two (unit s) hU
        (prefix_against_name_at_gap s M q o c p K p a b g j (b*H) b
          (.andI hq (.andI ho (.andI hb (.andI ha hb)))) hRaw hg hgb hgap hM hC hK hP hP)
        (distance_symmetric _ _ two (unit s) hU
          (cross_diagonal_at s (cross_agreement q o J a b H j hq ho hb ha hr hj hH))))
      (distance_symmetric _ _ one (unit s) hU
        (distance_congr (.eqRefl _) (RetainedTaylorEvaluationName.sample_at s q o J z).eqSymm
          (.eqRefl _) (.eqRefl _)
          (RetainedTaylorEvaluationName.later_observation s k q o J z
            (taylor_source q o J a b H j hq ho hb ha hr hj hH) hk))))

/-- The order-zero Euler moment is the finite Euler head. -/
theorem euler_order_zero_head (q o c l K p a b u v den X : PTm n) :
    Γ ⊢[PRAAx] sum (shiftBody eulerOrderBody) X
        (orderData l zero zero (data q o c l K p a b u v den)) ≐
      eulerHead q o c l K p a b u v den X := by
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ X _ _ ?_
  ipra_enter [_hi]
  rw [inst2_shiftBody, inst2_shiftBody]
  exact (weighted_body_at true eulerBody _ zero zero _ (succ (var 0))).eqTrans
    ((qmul_congr (power_zero _) (euler_body_at _ _ _ _ _ _ _ _ _ _ _ (succ (var 0)))).eqTrans
      ((qmul_commutative qone _).eqTrans
        ((qmul_one_right _ (qmul_canonical _ _)).eqTrans
          (euler_body_at _ _ _ _ _ _ _ _ _ _ _ (succ (var 0))).eqSymm)))

/-- **The finite Euler head against the named logarithmic quotient, at the gap cutoff.** For
`X ≥ namedCutoff s g zero` the finite Euler head is close to the quotient of the order-one name by
the order-zero name at the precision `s`. -/
theorem euler_head_against_named_quotient_at_gap (s q o a b g u v den floor X p : PTm n)
    (hs : Γ ⊢[PRAAx] RawCharacterFractionalLogName.source q o a b den)
    (hg : Γ ⊢[PRAAx] le one g) (hgb : Γ ⊢[PRAAx] le g b) (hgap : Γ ⊢[PRAAx] gap g a b)
    (hX : Γ ⊢[PRAAx] le (namedCutoff s g zero) X)
    (hP : Γ ⊢[PRAAx] le (namedClock s X b zero) p)
    (hPrec : Γ ⊢[PRAAx] le (two*denominatorLinear b) (unit s)) :
    let c := p+num 552
    let K := cutoffClock X (floor+p) p a b u v den
    let V := ap2 RawCharacterFractionalLogName.nameF s
      (RawCharacterFractionalLogName.data q o a b u v den zero)
    let U := ap2 RawCharacterFractionalLogName.nameF s
      (RawCharacterFractionalLogName.data q o a b u v den one)
    Γ ⊢[PRAAx] distanceBounded (eulerHead q o c p K p a b u v den X) (quotient U V)
      ((two*denominatorLinear b)*(one*factorError g zero+two)) (unit s) :=
  let c := p+num 552
  let K := cutoffClock X (floor+p) p a b u v den
  let U := ap2 RawCharacterFractionalLogName.nameF s
    (RawCharacterFractionalLogName.data q o a b u v den one)
  distance_congr (euler_order_zero_head q o c p K p a b u v den X)
    (by unfold quotient
        exact qmul_congr
          ((qsub_congr (.eqRefl U) (GaussianRationalFiniteSum.sum_zero _ _)).eqTrans
            (qsub_zero_right U
              (GaussianRationalHorner.canonical_congr
                (RawCharacterFractionalLogName.sample_at s q o a b u v den one)
                (by unfold RawCharacterFractionalLogName.sample; exact sum_canonical _ _ _))))
          (.eqRefl _))
    (.eqRefl _) (.eqRefl _)
    (euler_moment_against_refined_quotient_at_gap s q o a b g u v den floor X zero p hs hg
      hgb hgap hX hP hPrec)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerGapHeads
