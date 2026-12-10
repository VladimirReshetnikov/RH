import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerPrincipalValue

/-!
# The pole-corrected principal source against the raw prefix at vertices of every height

`PrimeWindowTowerPrincipalValue.report_against_raw_product_at` compares the value of the scheduled
Taylor table `source q J k` of `G(s) = (s − 1)·L(s, χ₀)` at a vertex `z = centeredVertex J b H a j`
(`s = a/b + i(j − bH)/b`, `1 ≤ a/b ≤ 4`) with `(z − c)·rawHead X …`, the displacement from the pole
times the literal principal prefix `Σ_{t ≤ X, gcd(t,q)=1} t^{-s}`. It is stated for `H ≤ 8`. The
restriction is used in one place only, the three disk conditions of
`PrincipalPrescribedCofinalComparison.against_prescribed`
(`|Im s| ≤ anchor J`, `|s| ≤ anchor J`, the vertex in the quarter disk), and these hold for every
`H ≤ J + 8`: `4 + H ≤ J + 12 ≤ anchor J = 1024·(J + 12)²`, and
`PrincipalTaylorActiveRadius.centered_vertex_quarter_gap_extended` needs only `H ≤ J + 12`.

* `prescribed_vertex_value_strip`: `PrimeWindowTowerPrincipalValue.prescribed_vertex_value` for
  `H ≤ J + 8`.
* `report_against_raw_product_strip`: `report_against_raw_product_at` for `H ≤ J + 8`: at a vertex
  with `1 ≤ a/b ≤ 4`, a gap `R` and `|z − c| ≤ C`, the value of the source at every late report
  stage is within `4/2^r` of `(z − c)·rawHead (cutoff R t) q K p a b j (bH) b`.

Not proved here: the hypotheses are those of the original theorem (the stage `u`, the cutoff, the
phase clock `p` and the weight clock `K` above explicit floors, and `tailCost C R·2^r ≤ 2^t`).
-/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.FarRightPrincipalValue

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
open PrimeWindowTowerPrincipalValue (corrected_against_raw_product_at vertex_values_at_later_stages
  tailCost referenceIndex witnessLength)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem guards (J b H a j : PTm n) (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le b a)
    (h4 : Γ ⊢[PRAAx] le a (num 4*b)) (hj : Γ ⊢[PRAAx] le j (two*(b*H)))
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) :
    Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient j (b*H) b) (anchor J) one ⋏
      bounded (coordinate a b j (b*H) b) (anchor J) one ⋏
      bounded (centeredQuery J a b j (b*H) b)
        (NonprincipalTaylorWideWeight.radiusNumeratorAt 3
          (succ (succ (RetainedTaylorWideCutoffTail.reducedAnchor J)))) (num 4) := by
  have hX : Γ ⊢[PRAAx] le one (J+num 12) :=
    le_trans (Common.one_le_succ (num 11)) (le_add_left _ J)
  have hsq : Γ ⊢[PRAAx] le (J+num 12) ((J+num 12)*(J+num 12)) :=
    le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left (J+num 12) hX)
  have h1024 : Γ ⊢[PRAAx] le (one*((J+num 12)*(J+num 12))) (num 1024*((J+num 12)*(J+num 12))) :=
    mul_le_mul_right ((J+num 12)*(J+num 12)) (Common.one_le_succ (num 1023))
  have h12 : Γ ⊢[PRAAx] le (num 4+H) (anchor J) :=
    le_trans (add_le_add_left (num 4) hH)
      (le_trans (le_of_eq_add (d := zero) (by ipra_ring))
        (le_trans hsq (le_congr (one_mul _) (QuarticTaylorBudgets.anchor_eq_square J).eqSymm h1024)))
  have phase : Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient j (b*H) b) H one :=
    vertex_ordinate_bound b H j hb hj
  have coord : Γ ⊢[PRAAx] bounded (coordinate a b j (b*H) b) (anchor J) one :=
    bounded_radius_mono_one h12 (bounded_sum_one
      (bounded_radius_mono _ _ _ _ _ hb (le_refl _)
        (le_congr (Common.mul_one_right a).eqSymm (.eqRefl _) h4) (radius_bounded a b hb))
      (bound_congr (GaussianDeterminantSignTransport.negative_involution (ordinate j (b*H) b)
        (GaussianRationalHorner.ofGaussian_canonical _ b hb))
        (.eqRefl _) (.eqRefl _) (bounded_negative _ _ _ (le_refl one) phase)))
  have half : Γ ⊢[PRAAx] le b (two*a) :=
    le_trans ha (le_congr (one_mul a) (.eqRefl _) (mul_le_mul_right a Common.one_le_two))
  have inner := bound_congr (query_eq_vertex J b H a j hb).eqSymm (quarter_numerator J) (.eqRefl _)
    (centered_vertex_quarter_gap_extended J b H a j hb half h4 (le_congr (.eqRefl _) (by ipra_ring) hj)
      (le_trans hH (le_of_eq_add (d := num 4) (by ipra_ring))))
  exact .andI (bounded_radius_mono_one (le_trans (le_add_left H (num 4)) h12) phase) (.andI coord inner)

/-- **The prescribed value at a vertex of height `H ≤ J + 8`.** The pole-corrected raw prefix at the prescribed length
is within `cost q J / 2^(prescribedStage)` of the source value at the report stage. -/
theorem prescribed_vertex_value_strip (q J u steps K p b H a j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le b a)
    (h4 : Γ ⊢[PRAAx] le a (num 4*b)) (hj : Γ ⊢[PRAAx] le j (two*(b*H)))
    (hH : Γ ⊢[PRAAx] le H (J+num 8))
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
  exact distance_congr (.eqRefl _) ((source_value q J L x).eqSymm.eqTrans
    (evaluate_congr (.eqRefl _) (query_eq_vertex J b H a j hb))) (.eqRefl _) (.eqRefl _)
    (against_prescribed q J L steps K p a b j (b*H) b hq (report_length_large u) hb hb ha
      admits.andE₁ admits.andE₂.andE₁ admits.andE₂.andE₂ hp hK)

private theorem reference_late (r q J a tpos tneg : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] le (referenceIndex r q J a tpos tneg)
      (prescribedStage q J (witnessLength r q J a tpos tneg)) :=
  le_congr (.eqRefl _) (Common.pos_of_one_le (le_trans Common.one_le_two (le_add_right two _) :
    Γ ⊢[PRAAx] le one (prescribedStage q J (witnessLength r q J a tpos tneg)))).eqSymm
    (report_stage_late q J _ hq)

/-- **The source value against the raw prefix at a complex vertex.** At a vertex
`z = centeredVertex J b H a j` with `1 ≤ a/b ≤ 4`, `H ≤ J + 8`, a gap `R` and `|z - c| ≤ C`, the value
of the pole-corrected principal source at every late report stage is within `4 / 2^r` of
`(z - c)·rawHead (cutoff R t) q K p a b j (b·H) b`. -/
theorem report_against_raw_product_strip (r q J u steps K p b H a j R t C : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le b a)
    (h4 : Γ ⊢[PRAAx] le a (num 4*b)) (hj : Γ ⊢[PRAAx] le j (two*(b*H)))
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) (hP : Γ ⊢[PRAAx] le (num 7) p)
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
  let v := referenceIndex r q J a j (b*H)
  let P := unit (prescribedStage q J (witnessLength r q J a j (b*H)))
  let Q := unit t
  let U := unit r
  have hP' : Γ ⊢[PRAAx] le one P := unit_positive _
  have hQ : Γ ⊢[PRAAx] le one Q := unit_positive t
  have hU : Γ ⊢[PRAAx] le one U := unit_positive r
  have displacement : Γ ⊢[PRAAx] qsub (centeredQuery J a b j (b*H) b) (polePoint J) ≐
      qsub z (centeredVertex J one zero one zero) :=
    qsub_congr (query_eq_vertex J b H a j hb) (pole_point_eq_vertex J)
  have raw : Γ ⊢[PRAAx] distanceBounded (evaluate (source q J (reportStage q J v)) z)
      (qmul (qsub z (centeredVertex J one zero one zero)) (rawHead (cutoff R t) q K p a b j (b*H) b))
      (cost q J*Q+tailCost C R*P) (P*Q) :=
    distance_congr (.eqRefl _) (qmul_congr displacement (.eqRefl _)) (.eqRefl _) (.eqRefl _)
      (distance_triangle _ _ _ _ _ _ _ hP' hQ
        (distance_symmetric _ _ _ _ hP' (prescribed_vertex_value_strip q J v steps K p b H a j hq hb ha h4 hj hH hp hK))
        (corrected_against_raw_product_at q J K p b H a j R _ t C hq hb hP hR hg hN
          (bound_congr displacement.eqSymm (.eqRefl _) (.eqRefl _) hC)))
  have payC : Γ ⊢[PRAAx] le (cost q J*U) P :=
    le_trans (le_congr (mul_comm _ _) (pw_add two r (binaryLength (cost q J))).eqSymm
      (mul_le_mul_left U (binary_length_correct (cost q J)).andE₁))
      (unit_monotone (le_trans (le_add_left _ _) (reference_late r q J a j (b*H) hq)))
  have paid : Γ ⊢[PRAAx] le ((cost q J*Q+tailCost C R*P)*U) (two*(P*Q)) :=
    le_congr (by ipra_ring) (by ipra_ring)
      (Common.add_le_add (mul_le_mul_right Q payC) (mul_le_mul_left P hshell))
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ hU
      (vertex_values_at_later_stages r q J b H a j (reportStage q J u) (reportStage q J v)
        hq hb ha h4 hj hH (le_trans hu (report_stage_late q J u hq))
        (le_trans (le_add_right _ _) (report_stage_late q J v hq)))
      (distance_radius_mono _ _ _ _ two U (positive_product _ _ hP' hQ) hU paid raw))

#print axioms report_against_raw_product_strip

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FarRightPrincipalValue
