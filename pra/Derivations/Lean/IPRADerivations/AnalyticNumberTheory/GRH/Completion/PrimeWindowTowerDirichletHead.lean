import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedFractionalVertexAgreement
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedVaryingEulerProduct

/-!
# The finite Dirichlet head at a free cutoff against the scheduled Taylor value

Let `o < count q` be a nonprincipal character ordinal and let `z = centeredVertex J b H a j` be the
grid vertex of the point `s = a/b + i·(j/b - H)` with `1 < a/b ≤ 4`. The finite Dirichlet head
`Σ_{n ≤ X} χ(n)·n^(-s)` is taken at a cutoff `X` and clocks `c`, `K`, `p` that are free, subject
only to lower bounds computed from the requested precision `s`.

* `prefix_against_scheduled`: the literal prefix `shortPrefix X …` is within `4 / 2^s` of the
  scheduled Taylor value `scheduled q o J k z`.
* `dirichlet_head_against_scheduled`: the same for `dirichletHead … X` at the clock
  `cutoffClock X floor …` used by the finite Euler product, for every floor that is at least the
  observation clock of the name.
* `prefix_lower_of_scheduled`: a lower bound `1/D` for the scheduled value gives the lower bound
  `1/(2D)` for the prefix.
* `euler_head_against_scheduled_quotient`: the finite Euler head `Σ_{n ≤ X} Λ(n)·χ(n)·n^(-s)` is
  within an explicit error of the quotient `N / V`, where `V` is the scheduled value, provided the
  order-one head `logarithmicHead … X` is within `A / 2^s` of `N` and `|N| ≤ B`. The hypothesis on
  the order-one head is the only one that is not supplied by existing estimates; the intended `N`
  is the negative of the Horner derivative of the scheduled table at `z`.

All cutoffs and clocks are explicit; no estimate depends on the real part being close to one,
except through the two cutoff floors `threshold b E` and `stage (tailIndex s zero b) zero b`.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerDirichletHead

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GeneratedExponentTables (count)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (bounded distanceBounded qsub_canonical)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric
  distance_triangle_same distance_triangle_common_factor)
open GaussianRationalQuotientPerturbation (quotient quotient_distance)
open GaussianNameEquivalence (cross_diagonal_at)
open QuadraticRightBoxGrid (centeredVertex)
open RightGridVertexTranslation (centered_vertex_inner_disk)
open RetainedWideVertexAgreement (query_eq_vertex)
open RetainedReportVertexAgreement (equivalent_inner_radius)
open RetainedFractionalVertexAgreement (cross_agreement)
open RetainedTaylorEvaluationName (scheduled)
open RawCharacterFractionalLogName (tailIndex observationClock characterClock)
open RawCharacterFractionalLogTail (stage)
open RawCharacterPrunedSampling (shortPrefix)
open RetainedVaryingEulerCutoffClock (cutoffClock clock_accepts_floor)
open RetainedVaryingEulerProduct (dirichletHead dirichlet_head_readback errorDenominator
  errorNumerator eulerHead euler_near_quotient logarithmicHead threshold)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem left_guard (a b : PTm n) (h : Γ ⊢[PRAAx] lt b a) :
    Γ ⊢[PRAAx] le b (num 32*a) :=
  by ipra_le 31 * 𝔞 a + sl h + 1

theorem taylor_source (q o J a b H j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] lt b a)
    (hr : Γ ⊢[PRAAx] le a (num 4*b)) (hj : Γ ⊢[PRAAx] le j (two*(b*H)))
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) :
    Γ ⊢[PRAAx] RetainedTaylorEvaluationName.source q o J (centeredVertex J b H a j) :=
  .andI (Common.pos_of_one_le hq) (.andI ho (.andI
    (GaussianRationalHorner.canonical_congr (query_eq_vertex J b H a j hb).eqSymm
      (qsub_canonical _ _))
    (equivalent_inner_radius J _
      (centered_vertex_inner_disk J b H a j hb (left_guard a b ha) hr
        (le_congr (.eqRefl _) (congrMul (.eqRefl _) (mul_comm b H)) hj) hH))))

/-- A literal Dirichlet prefix at a late free cutoff and late free clocks is within `4 / 2^s` of
the scheduled Taylor value at the same vertex to the right of one. -/
theorem prefix_against_scheduled (s M q o J k a b H j c K p : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] lt b a)
    (hr : Γ ⊢[PRAAx] le a (num 4*b)) (hj : Γ ⊢[PRAAx] le j (two*(b*H)))
    (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hRaw : Γ ⊢[PRAAx] RetainedPrimePowerEulerLine.source q o c p b)
    (hM : Γ ⊢[PRAAx] le (stage (tailIndex s zero b) zero b) M)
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
        (distance_congr (.eqRefl _)
          (RawCharacterFractionalLogName.sample_at s q o a b j (b*H) b zero).eqSymm
          (.eqRefl _) (.eqRefl _)
          (RawCharacterFractionalNameAgreement.prefix_against_name s M q o c K p a b j (b*H) b
            (.andI hq (.andI ho (.andI hb (.andI ha hb)))) hRaw hM hC hK hP))
        (distance_symmetric _ _ two (unit s) hU
          (cross_diagonal_at s (cross_agreement q o J a b H j hq ho hb ha hr hj hH))))
      (distance_symmetric _ _ one (unit s) hU
        (distance_congr (.eqRefl _) (RetainedTaylorEvaluationName.sample_at s q o J z).eqSymm
          (.eqRefl _) (.eqRefl _)
          (RetainedTaylorEvaluationName.later_observation s k q o J z
            (taylor_source q o J a b H j hq ho hb ha hr hj hH) hk))))

/-- The Dirichlet head of the finite Euler product, at its own cutoff clock, is within `4 / 2^s`
of the scheduled Taylor value. -/
theorem dirichlet_head_against_scheduled (s X q o J k a b H j c l floor p : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] lt b a)
    (hr : Γ ⊢[PRAAx] le a (num 4*b)) (hj : Γ ⊢[PRAAx] le j (two*(b*H)))
    (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hRaw : Γ ⊢[PRAAx] RetainedPrimePowerEulerLine.source q o c p b)
    (hX : Γ ⊢[PRAAx] le (stage (tailIndex s zero b) zero b) X)
    (hC : Γ ⊢[PRAAx] le (characterClock (observationClock s zero b)) c)
    (hfloor : Γ ⊢[PRAAx] le (observationClock s zero b) floor)
    (hP : Γ ⊢[PRAAx] le (observationClock s zero b) p)
    (hk : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock s) k) :
    let K := cutoffClock X floor p a b j (b*H) b
    Γ ⊢[PRAAx] distanceBounded (dirichletHead q o c l K p a b j (b*H) b X)
      (scheduled q o J k (centeredVertex J b H a j)) (num 4) (unit s) :=
  let K := cutoffClock X floor p a b j (b*H) b
  distance_congr (dirichlet_head_readback q o c l K p a b j (b*H) b X hq).eqSymm
    (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (prefix_against_scheduled s X q o J k a b H j c K p hq ho hb ha hr hj hH hRaw hX hC
      (le_trans hfloor (clock_accepts_floor X floor p a b j (b*H) b)) hP hk)

/-- A lower bound for the scheduled Taylor value passes to every late literal prefix, with half
the margin. -/
theorem prefix_lower_of_scheduled (s M q o J k a b H j c K p D : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] lt b a)
    (hr : Γ ⊢[PRAAx] le a (num 4*b)) (hj : Γ ⊢[PRAAx] le j (two*(b*H)))
    (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hRaw : Γ ⊢[PRAAx] RetainedPrimePowerEulerLine.source q o c p b)
    (hM : Γ ⊢[PRAAx] le (stage (tailIndex s zero b) zero b) M)
    (hC : Γ ⊢[PRAAx] le (characterClock (observationClock s zero b)) c)
    (hK : Γ ⊢[PRAAx] le (observationClock s zero b) K)
    (hP : Γ ⊢[PRAAx] le (observationClock s zero b) p)
    (hk : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock s) k)
    (hD : Γ ⊢[PRAAx] le one D) (hs : Γ ⊢[PRAAx] le (num 8*D) (unit s))
    (hLower : Γ ⊢[PRAAx] lower (scheduled q o J k (centeredVertex J b H a j)) one D) :
    Γ ⊢[PRAAx] lower (shortPrefix M q o c K p a b j (b*H) b) one (two*D) :=
  have hU := unit_positive (Γ := Γ) s
  GaussianRationalWeightedApartness.lower_after_relative_error _ _ one D one hD (le_refl _)
    hLower
    (distance_congr (.eqRefl _) (.eqRefl _) (one_mul _).eqSymm (.eqRefl _)
      (distance_radius_mono _ _ (num 4) (unit s) one (two*D) hU
        (positive_product two D Common.one_le_two hD) (by ipra_le sl hs)
        (distance_symmetric _ _ (num 4) (unit s) hU
          (prefix_against_scheduled s M q o J k a b H j c K p hq ho hb ha hr hj hH hRaw
            hM hC hK hP hk))))

/-- **The finite Euler head against the scheduled logarithmic quotient.** At a vertex to the right
of one where the scheduled Taylor value `V` is at least `1/G`, the finite Euler head at a cutoff
above both floors is close to `N / V` for every `N` that the order-one head approximates. The
errors of the finite Euler product, of the value comparison and of the supplied order-one
comparison are kept apart in the radius. -/
theorem euler_head_against_scheduled_quotient
    (s X E q o J k a b H j c l floor p G B A N : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] lt b a)
    (hr : Γ ⊢[PRAAx] le a (num 4*b)) (hj : Γ ⊢[PRAAx] le j (two*(b*H)))
    (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hRaw : Γ ⊢[PRAAx] RetainedPrimePowerEulerLine.source q o c p b)
    (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor p) c)
    (hE : Γ ⊢[PRAAx] le one E)
    (hXE : Γ ⊢[PRAAx] le (threshold b E) X)
    (hX : Γ ⊢[PRAAx] le (stage (tailIndex s zero b) zero b) X)
    (hC : Γ ⊢[PRAAx] le (characterClock (observationClock s zero b)) c)
    (hfloor : Γ ⊢[PRAAx] le (observationClock s zero b) floor)
    (hP : Γ ⊢[PRAAx] le (observationClock s zero b) p)
    (hk : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock s) k)
    (hG : Γ ⊢[PRAAx] le one G) (hs : Γ ⊢[PRAAx] le (num 8*G) (unit s))
    (guard : Γ ⊢[PRAAx] lower (scheduled q o J k (centeredVertex J b H a j)) one G)
    (cap : Γ ⊢[PRAAx] bounded N B one)
    (derivative : Γ ⊢[PRAAx] distanceBounded
      (logarithmicHead q o c l (cutoffClock X floor p a b j (b*H) b) p a b j (b*H) b X)
      N A (unit s)) :
    let K := cutoffClock X floor p a b j (b*H) b
    let V := scheduled q o J k (centeredVertex J b H a j)
    Γ ⊢[PRAAx] distanceBounded (eulerHead q o c l K p a b j (b*H) b X) (quotient N V)
      (((two*G)*errorNumerator X l p E)*unit s+
        (A*(two*G)+B*((two*G)*G*num 4))*errorDenominator l p E)
      (errorDenominator l p E*unit s) :=
  let K := cutoffClock X floor p a b j (b*H) b
  let Z := errorDenominator l p E
  have hU := unit_positive (Γ := Γ) s
  have h2G := positive_product two G Common.one_le_two hG
  have hZ : Γ ⊢[PRAAx] le one Z :=
    positive_product _ _ hE (positive_product _ _ (unit_positive p) (unit_positive l))
  have lowerP := prefix_lower_of_scheduled s X q o J k a b H j c K p G hq ho hb ha hr hj hH hRaw
    hX hC (le_trans hfloor (clock_accepts_floor X floor p a b j (b*H) b)) hP hk hG hs guard
  distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (Common.mul_one_right _)
    (distance_triangle_common_factor _ _ _ _ Z _ (unit s) one hZ hU (le_refl one)
      (distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (Common.mul_one_right Z).eqSymm
        (euler_near_quotient q o c l floor p a b j (b*H) b X E (two*G) hRaw hb ha hc hE hXE
          h2G lowerP))
      (distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (Common.mul_one_right (unit s)).eqSymm
        (quotient_distance (logarithmicHead q o c l K p a b j (b*H) b X) N
          (dirichletHead q o c l K p a b j (b*H) b X) _ A (num 4) (two*G) G B (unit s) h2G hG
          hU
          (lower_congr (dirichlet_head_readback q o c l K p a b j (b*H) b X hq).eqSymm
            (.eqRefl _) (.eqRefl _) lowerP)
          guard cap derivative
          (dirichlet_head_against_scheduled s X q o J k a b H j c l floor p hq ho hb ha hr hj
            hH hRaw hX hC hfloor hP hk))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerDirichletHead
