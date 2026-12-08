import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderPrincipalRealValueAlignment

/-!
# The pole-corrected principal source against the raw prefix at complex vertices

`source q J k` is the scheduled Taylor table of the pole-corrected principal function
`G(s) = (s-1)·L(s, χ₀)` of the level `q`, and `rawHead X q K p a b u v den` is the literal
principal Dirichlet prefix `Σ_{t ≤ X, gcd(t,q)=1} t^(-s)` at `s = a/b + i·(u-v)/den`. The vertex
is `z = centeredVertex J b H a j`, the centered coordinate of `s = a/b + i·(j/b - H)`, with
`1 ≤ a/b ≤ 4` and `H ≤ 8`; the pole is `c = centeredVertex J one zero one zero`.

* `regularizing_factor_at`: the regularizing factor at a canonical point `z` is `z - c`.
* `vertex_values_at_later_stages`: the values of the source at two late stages agree at `z`.
* `prescribed_vertex_value`: the pole-corrected raw prefix at the prescribed length against the
  source value at the report stage.
* `corrected_against_raw_product_at`: for a gap `R` (`a/b ≥ 1 + 1/R`) the pole-corrected raw
  prefix at a late length is within `(4·C·2^R + 2) / 2^t` of `(z - c)·rawHead (cutoff R t)`, where
  `C` bounds `|z - c|`.
* `report_against_raw_product_at`: the source value at a late report stage is within `4 / 2^r` of
  `(z - c)·rawHead (cutoff R t) q K p a b j (b·H) b`.

These are the statements of `PrimeRemainderPrincipalPrescribedReal` and
`PrimeRemainderPrincipalRealValueAlignment` at complex vertices instead of real points; the
ordinate of the raw prefix is `j/b - H`.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerPrincipalValue

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexQuarticVariation (weightedPhase)
open CountedDiskPrincipalPoleCollar (polePoint)
open CountedDiskPrincipalSplitChart (source_value)
open GaussianCoefficientNameBounds (bounded_radius_mono bounded_radius_mono_one unit unit_positive)
open GaussianDominantPairAlgebra (radius_bounded radiusPoint)
open GaussianDyadicRowTail (cutoff)
open GaussianExponentialReference (unit_monotone)
open GaussianNameArithmetic (sum_distance)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric
  distance_triangle_same)
open GaussianRationalHorner (canonical canonical_pair evaluate positive_product qadd qmul
  qmul_canonical qzero)
open GaussianRationalLinearProduct (add_sub_right qadd_zero_right)
open GaussianRationalMetric (bounded distanceBounded qsub qsub_canonical)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalPowerDifference (bounded_sum_one)
open GaussianRationalReciprocal (bound_congr bounded_negative)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSumAlgebra (qadd_associative)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qsub_congr qzero_add)
open GaussianRationalTranslation (evaluate_congr)
open GaussianReconstructionRoots (distance_triangle distance_zero_iff)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GeneratedVertexNormSamples (principalValue)
open PrimeRemainderChartCenter (pole_point_eq_vertex)
open PrimeRemainderPrincipalLogDerivative (reportLength reportStage report_length_large
  report_stage_late)
open PrimeRemainderPrincipalPoleCorrection (boundary_at_rate pole_factor_zero)
open PrincipalMeanFreePrefix (regularizingFactor)
open PrincipalPrescribedCofinalComparison (against_prescribed cost length phaseFloor weightFloor)
open PrincipalTaylorActiveAgreement (quarter_numerator)
open PrincipalTaylorActiveRadius (centered_vertex_quarter_gap_extended)
open PrincipalTaylorCommonRowError (rawHead)
open PrincipalTaylorPoleCorrection (boundaryValue)
open PrincipalTaylorPrescribedBudget (prescribedStage)
open PrincipalTaylorScheduledTable (scheduled_table_at)
open PrincipalTaylorSharedObservation (rawCorrected)
open PrincipalTaylorSplit (source)
open PrincipalTaylorStageAgreement (later_at_query queryStage)
open QuadraticRightBoxGrid (centeredVertex)
open QuarticTaylorBudgets (anchor_at_least_1024)
open QuarticTaylorCoefficientProgram (anchor)
open RationalNormalForm (normalize_well_formed)
open RawCharacterDyadicRate (gap)
open RawCharacterWeightedPhaseAgreement (coordinate ordinate)
open RetainedLocalEvaluatorAgreement (centeredQuery)
open RetainedReportVertexAgreement (equivalent_inner_radius)
open RetainedWideVertexAgreement (query_eq_vertex vertex_ordinate_bound)
open RightGridVertexTranslation (centered_vertex_inner_disk)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- **The regularizing factor is the displacement from the pole.** -/
theorem regularizing_factor_at (J z : PTm n) (hz : Γ ⊢[PRAAx] canonical z) :
    Γ ⊢[PRAAx] regularizingFactor (anchor J) z ≐ qsub z (polePoint J) := by
  let E := radiusPoint (monus (anchor J) one) one
  let c := polePoint J
  have split : Γ ⊢[PRAAx] qadd c (qsub z c) ≐ z := add_sub_right c z hz
  exact (qadd_congr (.eqRefl E) split.eqSymm).eqTrans
    ((qadd_associative E c (qsub z c)).eqSymm.eqTrans
      ((qadd_congr (pole_factor_zero J) (.eqRefl (qsub z c))).eqTrans
        (qzero_add _ (qsub_canonical z c))))

/-- The pole-corrected raw prefix is the displacement from the pole times the raw prefix, plus
the boundary value. -/
theorem corrected_prefix_at (q J N K p a b u v den z : PTm n) (hz : Γ ⊢[PRAAx] canonical z) :
    Γ ⊢[PRAAx] rawCorrected N q K p a b u v den (anchor J) z ≐
      qadd (qmul (qsub z (polePoint J)) (rawHead N q K p a b u v den))
        (boundaryValue q N (weightedPhase K p a b u v den N)) := by
  let W := rawHead N q K p a b u v den
  let E := radiusPoint (monus (anchor J) one) one
  let B := boundaryValue q N (weightedPhase K p a b u v den N)
  have add : Γ ⊢[PRAAx] qadd (qmul E W) (qmul z W) ≐ qmul (qadd E z) W :=
    (qadd_congr (qmul_commutative E W) (qmul_commutative z W)).eqTrans
      ((qmul_add W E z).eqSymm.eqTrans (qmul_commutative W (qadd E z)))
  exact qadd_congr (add.eqTrans (qmul_congr (regularizing_factor_at J z hz) (.eqRefl W)))
    (.eqRefl B)

private theorem query_canonical (J b H a j : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] canonical (centeredQuery J a b j (b*H) b) :=
  GaussianRationalHorner.canonical_congr (query_eq_vertex J b H a j hb)
    (canonical_pair _ _ (normalize_well_formed _ _ hb) (normalize_well_formed _ _ hb))

private theorem guards (J b H a j : PTm n) (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le b a)
    (h4 : Γ ⊢[PRAAx] le a (num 4*b)) (hj : Γ ⊢[PRAAx] le j (two*(b*H)))
    (hH : Γ ⊢[PRAAx] le H (num 8)) :
    Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient j (b*H) b) (anchor J) one ⋏
      bounded (coordinate a b j (b*H) b) (anchor J) one ⋏
      bounded (centeredQuery J a b j (b*H) b)
        (NonprincipalTaylorWideWeight.radiusNumeratorAt 3
          (succ (succ (RetainedTaylorWideCutoffTail.reducedAnchor J)))) (num 4) := by
  have hA := anchor_at_least_1024 (Γ := Γ) J
  have h12 : Γ ⊢[PRAAx] le (num 4+H) (anchor J) :=
    le_trans (add_le_add_left (num 4) hH)
      (le_trans (le_of_eq_add (d := num 1012) (by ipra_ring)) hA)
  have hHA : Γ ⊢[PRAAx] le H (anchor J) := le_trans (le_add_left H (num 4)) h12
  have phase : Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient j (b*H) b) H one :=
    vertex_ordinate_bound b H j hb hj
  have can := GaussianRationalHorner.ofGaussian_canonical (Γ := Γ) (ComplexPhase.numerator j (b*H))
    b hb
  have imag := bound_congr
    (GaussianDeterminantSignTransport.negative_involution (ordinate j (b*H) b) can)
    (.eqRefl _) (.eqRefl _) (bounded_negative _ _ _ (le_refl one) phase)
  have real : Γ ⊢[PRAAx] bounded (radiusPoint a b) (num 4) one :=
    bounded_radius_mono _ _ _ _ _ hb (le_refl _)
      (le_congr (Common.mul_one_right a).eqSymm (.eqRefl _) h4) (radius_bounded a b hb)
  have coord : Γ ⊢[PRAAx] bounded (coordinate a b j (b*H) b) (anchor J) one :=
    bounded_radius_mono_one h12 (bounded_sum_one real imag)
  have half : Γ ⊢[PRAAx] le b (two*a) :=
    le_trans ha (le_congr (one_mul a) (.eqRefl _) (mul_le_mul_right a Common.one_le_two))
  have hV := centered_vertex_quarter_gap_extended J b H a j hb half h4
    (le_congr (.eqRefl _) (by ipra_ring) hj)
    (le_trans hH (le_trans (le_of_eq_add (d := num 4) (by ipra_ring)) (le_add_left (num 12) J)))
  have inner := bound_congr (query_eq_vertex J b H a j hb).eqSymm (quarter_numerator J) (.eqRefl _)
    hV
  exact .andI (bounded_radius_mono_one hHA phase) (.andI coord inner)

/-- **Stage agreement at a vertex.** The source values at two late stages are within `2 / 2^v`
of each other. -/
theorem vertex_values_at_later_stages (v q J b H a j k l : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le b a)
    (h4 : Γ ⊢[PRAAx] le a (num 4*b)) (hj : Γ ⊢[PRAAx] le j (two*(b*H)))
    (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hk : Γ ⊢[PRAAx] le (queryStage q J v a j (b*H)) k)
    (hl : Γ ⊢[PRAAx] le (queryStage q J v a j (b*H)) l) :
    Γ ⊢[PRAAx] distanceBounded (evaluate (source q J k) (centeredVertex J b H a j))
      (evaluate (source q J l) (centeredVertex J b H a j)) two (unit v) := by
  let x := centeredQuery J a b j (b*H) b
  have eq := query_eq_vertex (Γ := Γ) J b H a j hb
  have left : Γ ⊢[PRAAx] le b (num 32*a) :=
    le_trans ha (le_congr (one_mul a) (.eqRefl _)
      (mul_le_mul_right a (Common.one_le_succ (num 31))))
  have inner : Γ ⊢[PRAAx] bounded x (RetainedTaylorDegreeBudget.innerNumerator J) (num 128) :=
    bound_congr eq.eqSymm (.eqRefl _) (.eqRefl _) (equivalent_inner_radius J _
      (centered_vertex_inner_disk J b H a j hb left h4 (le_congr (.eqRefl _) (by ipra_ring) hj) hH))
  have obs (r : PTm n) (hr : Γ ⊢[PRAAx] le (queryStage q J v a j (b*H)) r) :=
    later_at_query q J v a b j (b*H) b r hq hb hb left inner hr
  have read (r : PTm n) : Γ ⊢[PRAAx] principalValue q J r x ≐
      evaluate (source q J r) (centeredVertex J b H a j) :=
    evaluate_congr (scheduled_table_at q J r) eq
  have hU := unit_positive (Γ := Γ) v
  exact distance_congr (read k) (read l) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ hU (obs k hk) (distance_symmetric _ _ _ _ hU (obs l hl)))

/-- **The prescribed value at a vertex.** The pole-corrected raw prefix at the prescribed length
is within `cost q J / 2^(prescribedStage)` of the source value at the report stage. -/
theorem prescribed_vertex_value (q J u steps K p b H a j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le b a)
    (h4 : Γ ⊢[PRAAx] le a (num 4*b)) (hj : Γ ⊢[PRAAx] le j (two*(b*H)))
    (hH : Γ ⊢[PRAAx] le H (num 8))
    (hp : Γ ⊢[PRAAx] le (phaseFloor q J (reportLength u) steps a b j (b*H) b) p)
    (hK : Γ ⊢[PRAAx] le (weightFloor q J (reportLength u) p b) K) :
    let L := reportLength u
    let x := centeredQuery J a b j (b*H) b
    Γ ⊢[PRAAx] distanceBounded
      (rawCorrected (length q J L steps) q K p a b j (b*H) b (anchor J) x)
      (evaluate (source q J (reportStage q J u)) (centeredVertex J b H a j)) (cost q J)
      (unit (prescribedStage q J L)) := by
  intro L x
  have admits := guards J b H a j hb ha h4 hj hH
  have d := against_prescribed q J L steps K p a b j (b*H) b hq (report_length_large u) hb hb ha
    admits.andE₁ admits.andE₂.andE₁ admits.andE₂.andE₂ hp hK
  have read := (source_value q J L x).eqSymm.eqTrans
    (evaluate_congr (.eqRefl _) (query_eq_vertex J b H a j hb))
  exact distance_congr (.eqRefl _) read (.eqRefl _) (.eqRefl _) d

/-- The cost of replacing a late length by the gap cutoff and removing the boundary value, for a
displacement from the pole of size at most `C`. -/
def tailCost (C R : PTm n) : PTm n := C*(two*(two*unit R))+two

/-- **The pole-corrected prefix against the raw prefix at the gap cutoff.** -/
theorem corrected_against_raw_product_at (q J K p b H a j R N t C : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b)
    (hP : Γ ⊢[PRAAx] le (num 7) p) (hR : Γ ⊢[PRAAx] le one R) (hg : Γ ⊢[PRAAx] gap R a b)
    (hN : Γ ⊢[PRAAx] le (cutoff R t) N)
    (hC : Γ ⊢[PRAAx] bounded (qsub (centeredQuery J a b j (b*H) b) (polePoint J)) C one) :
    let x := centeredQuery J a b j (b*H) b
    Γ ⊢[PRAAx] distanceBounded (rawCorrected N q K p a b j (b*H) b (anchor J) x)
      (qmul (qsub x (polePoint J)) (rawHead (cutoff R t) q K p a b j (b*H) b)) (tailCost C R)
      (unit t) := by
  intro x
  let D := qsub x (polePoint J)
  let U := unit t
  let W := rawHead (cutoff R t) q K p a b j (b*H) b
  let E := boundaryValue q N (weightedPhase K p a b j (b*H) b N)
  have ht := unit_positive (Γ := Γ) t
  have raw := PrincipalWeightedDyadicRows.raw_tail q K p a b j (b*H) b R N t hq hP hb hg hb hR hN
  have prod := distance_mul_left_one ht hC raw
  have boundary : Γ ⊢[PRAAx] distanceBounded E qzero two U :=
    (distance_zero_iff E two U ht).iffMpr
      (boundary_at_rate q K p a b j (b*H) b R N t hq hP hb hb hg hN)
  exact distance_congr (corrected_prefix_at q J N K p a b j (b*H) b x
    (query_canonical J b H a j hb)).eqSymm
    (qadd_zero_right (qmul D W) (qmul_canonical _ _)) (.eqRefl _) (.eqRefl _)
    (sum_distance _ _ _ _ _ _ _ ht prod boundary)

/-- The stage of the auxiliary report whose prescribed length carries the comparison. -/
def referenceIndex (r q J a tpos tneg : PTm n) : PTm n :=
  queryStage q J r a tpos tneg+(r+binaryLength (cost q J))

/-- The length parameter of that report. -/
def witnessLength (r q J a tpos tneg : PTm n) : PTm n :=
  reportLength (referenceIndex r q J a tpos tneg)

private theorem reference_late (r q J a tpos tneg : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] le (referenceIndex r q J a tpos tneg)
      (prescribedStage q J (witnessLength r q J a tpos tneg)) := by
  let v := referenceIndex r q J a tpos tneg
  let L := witnessLength r q J a tpos tneg
  have h : Γ ⊢[PRAAx] le one (prescribedStage q J L) :=
    le_trans Common.one_le_two (le_add_right two _)
  exact le_congr (.eqRefl _) (Common.pos_of_one_le h).eqSymm (report_stage_late q J v hq)

/-- **The source value against the raw prefix at a complex vertex.** At a vertex
`z = centeredVertex J b H a j` with `1 ≤ a/b ≤ 4`, `H ≤ 8`, a gap `R` and `|z - c| ≤ C`, the value
of the pole-corrected principal source at every late report stage is within `4 / 2^r` of
`(z - c)·rawHead (cutoff R t) q K p a b j (b·H) b`. -/
theorem report_against_raw_product_at (r q J u steps K p b H a j R t C : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le b a)
    (h4 : Γ ⊢[PRAAx] le a (num 4*b)) (hj : Γ ⊢[PRAAx] le j (two*(b*H)))
    (hH : Γ ⊢[PRAAx] le H (num 8)) (hP : Γ ⊢[PRAAx] le (num 7) p)
    (hR : Γ ⊢[PRAAx] le one R) (hg : Γ ⊢[PRAAx] gap R a b)
    (hC : Γ ⊢[PRAAx] bounded
      (qsub (centeredVertex J b H a j) (centeredVertex J one zero one zero)) C one)
    (hu : Γ ⊢[PRAAx] le (queryStage q J r a j (b*H)) u)
    (hshell : Γ ⊢[PRAAx] le (tailCost C R*unit r) (unit t))
    (hN : Γ ⊢[PRAAx] le (cutoff R t)
      (length q J (witnessLength r q J a j (b*H)) steps))
    (hp : Γ ⊢[PRAAx] le
      (phaseFloor q J (witnessLength r q J a j (b*H)) steps a b j (b*H) b) p)
    (hK : Γ ⊢[PRAAx] le (weightFloor q J (witnessLength r q J a j (b*H)) p b) K) :
    let z := centeredVertex J b H a j
    Γ ⊢[PRAAx] distanceBounded (evaluate (source q J (reportStage q J u)) z)
      (qmul (qsub z (centeredVertex J one zero one zero))
        (rawHead (cutoff R t) q K p a b j (b*H) b)) (num 4) (unit r) := by
  intro z
  let x := centeredQuery J a b j (b*H) b
  let c := centeredVertex J one zero one zero
  let v := referenceIndex r q J a j (b*H)
  let L := witnessLength r q J a j (b*H)
  let P := unit (prescribedStage q J L)
  let Q := unit t
  let U := unit r
  let C₀ := cost q J
  let W := rawHead (cutoff R t) q K p a b j (b*H) b
  have hP' : Γ ⊢[PRAAx] le one P := unit_positive _
  have hQ : Γ ⊢[PRAAx] le one Q := unit_positive t
  have hU : Γ ⊢[PRAAx] le one U := unit_positive r
  have xz := query_eq_vertex (Γ := Γ) J b H a j hb
  have displacement : Γ ⊢[PRAAx] qsub x (polePoint J) ≐ qsub z c :=
    qsub_congr xz (pole_point_eq_vertex J)
  have hH' : Γ ⊢[PRAAx] le H (J+num 8) := le_trans hH (le_add_left (num 8) J)
  have kLate : Γ ⊢[PRAAx] le (queryStage q J r a j (b*H)) (reportStage q J u) :=
    le_trans hu (report_stage_late q J u hq)
  have lLate : Γ ⊢[PRAAx] le (queryStage q J r a j (b*H)) (reportStage q J v) :=
    le_trans (le_add_right _ _) (report_stage_late q J v hq)
  have agree := vertex_values_at_later_stages r q J b H a j (reportStage q J u)
    (reportStage q J v) hq hb ha h4 hj hH' kLate lLate
  have first := prescribed_vertex_value q J v steps K p b H a j hq hb ha h4 hj hH hp hK
  have second := corrected_against_raw_product_at q J K p b H a j R _ t C hq hb hP hR hg hN
    (bound_congr displacement.eqSymm (.eqRefl _) (.eqRefl _) hC)
  have raw : Γ ⊢[PRAAx] distanceBounded (evaluate (source q J (reportStage q J v)) z)
      (qmul (qsub z c) W) (C₀*Q+tailCost C R*P) (P*Q) :=
    distance_congr (.eqRefl _) (qmul_congr displacement (.eqRefl W)) (.eqRefl _) (.eqRefl _)
      (distance_triangle _ _ _ _ _ _ _ hP' hQ (distance_symmetric _ _ _ _ hP' first) second)
  have payC : Γ ⊢[PRAAx] le (C₀*U) P :=
    le_trans (le_congr (mul_comm _ _) (pw_add two r (binaryLength C₀)).eqSymm
      (mul_le_mul_left U (binary_length_correct C₀).andE₁))
      (unit_monotone (le_trans (le_add_left _ _) (reference_late r q J a j (b*H) hq)))
  have paid : Γ ⊢[PRAAx] le ((C₀*Q+tailCost C R*P)*U) (two*(P*Q)) :=
    le_congr (by ipra_ring) (by ipra_ring)
      (Common.add_le_add (mul_le_mul_right Q payC) (mul_le_mul_left P hshell))
  have cut := distance_radius_mono _ _ _ _ two U (positive_product _ _ hP' hQ) hU paid raw
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ hU agree cut)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerPrincipalValue
