import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerHeadTable
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerPrincipalColumn
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.PrimeWindowNearOneTaylorBound
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Bounds.PrincipalWeightedRawRow

/-!
# The head table against the sampled weights of the class sum

The class sum of `PrimeWindowTowerClassSum` is the sum over `t = 1, …, X` of
`entryWeight l K p a b u v den t · progressionValue q t`, where the factor
`weightedPhase K p a b u v den t` of the weight is the sampled value of `t^(-s)` at
`s = a/b + i·(u - v)/den`. The head table `plusTable q l jm d c m` of
`PrimeWindowTowerHeadTable` is the sum over `t = 1, …, m` of the polynomials
`logWeight l t · progressionValue q t · (1/t) · Σ_{k ≤ d} (-log t·(z - c))^k/k!`.

* `weighted_phase_root_clock`: two sampled weights at root clocks `K`, `K'` that are both at
  least `rawClock p b` are within `18/2^p` of each other.
* `sampled_weight_against_row`: the sampled weight `weightedPhase K p a b u v den t` is within
  `33/2^p` of the finite exponential row
  `(1/t)·Σ_{k ≤ d} (-log t·(s - 1))^k/k!` (`finiteWeight one jm d (s - 1) t`), for `t ≤ 2^B`.
* `head_row_agreement`: one summand of the class sum is within `33·B·(count q + 1)/2^p` of the
  value of the row at `z`, if `z - c` is the displacement `s - 1`
  (`RawCharacterWeightedPhaseAgreement.displacement one a b u v den`) and `t ≤ 2^B`.
* `head_agreement`: the first `m` summands of the class sum are within
  `m·33·B·(count q + 1)/2^p` of `plusTable(z)`, for `m ≤ 2^B`.
* `head_agreement_at_vertex`: the same at a vertex `z = centeredVertex J b H a j` of the mesh
  `1/b` within `1/N` of the pole `c = centeredVertex J one zero one zero`, where
  `s = a/b + i·(j - b·H)/b`.
* `head_table_agreement_at_vertex`: the negative of the first `m` summands against `headTable`.

The comparison of one sampled weight with a finite exponential row is
`PrincipalWeightedRawRow.weighted_phase_against_finite_weight` (anchor `1`, radius `1`), applied
at the root clock `K + rawClock tt b` with `tt = observationClockAtRadius p B 1 (d + 1)`; the
passage between two root clocks is `RawCharacterRealWeightAgreement.raw_weight_against_later`
with the bound `ComplexPhaseMagnitude.sample_bound_three` of the phase; the logarithmic weights
are bounded by `RetainedPrimePowerConvolution.log_weight_bound`; the displacement of a vertex is
read by `PrimeWindowTowerPrincipalColumn.displacement_represents` and
`PrimeWindowNearOneTaylorBound.displacement_represents`.

All statements are conditional on three inequalities between the parameters:

    rawClock p b ≤ K,                                 (the root clock of the sampled weights)
    meshPrecisionAtRadius p B 1 ≤ jm,                  (the mesh of the rational logarithms)
    p + B·(outer 1 - 1) ≤ 2·⌊(d + 1)/5⌋               (the degree; `outer 1 = 4`).

The accuracy is that of the phase clock `p` of the sampled weights; it is not improved by the
table.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerHeadAgreement

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexQuarticVariation (weightedPhase)
open GeneratedExponentTables (count)
open GaussianCoefficientNameBounds (bounded_radius_mono_den bounded_radius_mono_same unit
  unit_positive)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same)
open GaussianRationalFiniteSum (sum sum_index_congr)
open GaussianRationalHorner (canonical_unique evaluate qmul)
open GaussianRationalMetric (bounded distanceBounded qsub qsub_canonical)
open GaussianRationalPolynomialExponential (scalarBody scalarSum)
open GaussianRationalPowerAlgebra (qmul_commutative swap_last)
open GaussianRationalReciprocal (bound_congr bounded_negative bounded_product qone_bounded)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalTranslation (evaluate_congr)
open GaussianReciprocalHorner (qmul_associative)
open QuadraticRightBoxGrid (centeredVertex)
open QuarticTaylorCoefficientProgram (negativeLog)
open RawCharacterCommonTaylorRow (meshPrecisionAtRadius observationClockAtRadius)
open RawCharacterRealWeightAgreement (rawClock raw_weight_against_later)
open RawCharacterWeightedPhaseAgreement (displacement)
open RetainedAxisGridDistance (withinAxis)
open RetainedCharacterProgressionColumn (progressionValue residueBit)
open RetainedEulerWeightedProduct (logWeight)
open RetainedExponentialFoldComparison (finiteWeight)
open RetainedPrimePowerConvolution (log_weight_bound)
open RetainedTaylorAnchorFold (reciprocal)
open PrimeRemainderComplexFiniteEuler (entryWeight weightBody weightData)
open PrimeRemainderEulerCharacterFubini (parameters)
open PrimeWindowTowerClassSum (progression_entry)
open PrimeWindowTowerHeadTable
open PrimeWindowTowerModelTableSum (table_sum_distance)
open PrimeWindowTowerOrthogonality (progressionBody)
open PrincipalWeightedRawRow (weighted_phase_against_finite_weight)
open PrincipalWeightedRowBudget (outer outer_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The numerator of the error of one sampled weight against its finite exponential row. -/
def weightError : PTm n := num 3*(num 3+num 3)+num 15

/-- The numerator of the error of one row. -/
def rowError (q B : PTm n) : PTm n := (B*succ (count q))*weightError

/-- The scaled indicator of the class one is at most `count q + 1` in absolute value. -/
theorem progression_value_bounded (q t : PTm n) :
    Γ ⊢[PRAAx] bounded (progressionValue q t) (succ (count q)) one := by
  have bit : Γ ⊢[PRAAx] le (residueBit t q) one :=
    Common.eqb_le_one (rem (monus t one) q) zero
  have small : Γ ⊢[PRAAx] le (succ (count q)*residueBit t q) (succ (count q)) :=
    le_congr (.eqRefl _) (Common.mul_one_right _) (mul_le_mul_left (succ (count q)) bit)
  have value : Γ ⊢[PRAAx] bounded (progressionValue q t) (succ (count q)*residueBit t q) one :=
    GaussianDominantPairAlgebra.radius_bounded (succ (count q)*residueBit t q) one (le_refl one)
  exact bounded_radius_mono_same (le_refl one) small value

/-- **Two root clocks.** Sampled weights at two root clocks that are both at least
`rawClock p b` are within `18/2^p` of each other. -/
theorem weighted_phase_root_clock (p K K' a b u v den t : PTm n)
    (ht : Γ ⊢[PRAAx] le one t) (hb : Γ ⊢[PRAAx] le one b) (hden : Γ ⊢[PRAAx] le one den)
    (hK : Γ ⊢[PRAAx] le (rawClock p b) K) (hK' : Γ ⊢[PRAAx] le (rawClock p b) K') :
    Γ ⊢[PRAAx] distanceBounded (weightedPhase K p a b u v den t)
      (weightedPhase K' p a b u v den t) (num 3*(num 3+num 3)) (unit p) := by
  have first := raw_weight_against_later p p K t a b ht hb (le_refl p) hK
  have second := raw_weight_against_later p p K' t a b ht hb (le_refl p) hK'
  have weights := distance_triangle_same _ _ _ _ _ _ (unit_positive p) first
    (distance_symmetric _ _ _ _ (unit_positive p) second)
  have phase := ComplexPhaseMagnitude.sample_bound_three p t u v den (.andI ht hden)
  exact distance_congr (qmul_commutative _ _) (qmul_commutative _ _) (.eqRefl _) (.eqRefl _)
    (distance_mul_left_one (unit_positive p) phase weights)

/-- **One sampled weight against its finite exponential row.** -/
theorem sampled_weight_against_row (p jm d K t a b u v den B : PTm n)
    (ht : Γ ⊢[PRAAx] le one t) (hb : Γ ⊢[PRAAx] le one b) (hden : Γ ⊢[PRAAx] le one den)
    (hK : Γ ⊢[PRAAx] le (rawClock p b) K)
    (hz : Γ ⊢[PRAAx] bounded (displacement one a b u v den) one one)
    (hnew : Γ ⊢[PRAAx] le (meshPrecisionAtRadius p B one) jm)
    (hi : Γ ⊢[PRAAx] le t (unit B))
    (h : Γ ⊢[PRAAx] le (p+B*monus (outer one) one) (two*quo (succ d) (num 5))) :
    Γ ⊢[PRAAx] distanceBounded (weightedPhase K p a b u v den t)
      (finiteWeight one jm d (displacement one a b u v den) t) weightError (unit p) := by
  let tt := observationClockAtRadius p B one (succ d)
  let K' := K+rawClock tt b
  exact distance_triangle_same _ _ _ _ _ _ (unit_positive p)
    (weighted_phase_root_clock p K K' a b u v den t ht hb hden hK
      (le_trans hK (le_add_right _ _)))
    (weighted_phase_against_finite_weight p jm d tt K' t one a b u v den B one ht hb hden
      (le_add_left _ _) hz hnew (le_refl _) hi (outer_positive one) h)

/-- **One row.** -/
theorem head_row_agreement (q cc l K p a b u v den jm d c z B i : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hden : Γ ⊢[PRAAx] le one den)
    (hζ : Γ ⊢[PRAAx] qsub z c ≐ displacement one a b u v den)
    (hz : Γ ⊢[PRAAx] bounded (displacement one a b u v den) one one)
    (hK : Γ ⊢[PRAAx] le (rawClock p b) K)
    (hnew : Γ ⊢[PRAAx] le (meshPrecisionAtRadius p B one) jm)
    (hi : Γ ⊢[PRAAx] le (succ i) (unit B))
    (h : Γ ⊢[PRAAx] le (p+B*monus (outer one) one) (two*quo (succ d) (num 5))) :
    Γ ⊢[PRAAx] distanceBounded
      (inst2 (progressionBody weightBody) i (parameters q cc (weightData l K p a b u v den)))
      (evaluate (ap2 rowF i (headData q l jm d c)) z) (rowError q B) (unit p) := by
  let t := succ i
  let LW := logWeight l t
  let PV := progressionValue q t
  let WP := weightedPhase K p a b u v den t
  let FW := finiteWeight one jm d (displacement one a b u v den) t
  have lhs : Γ ⊢[PRAAx]
      inst2 (progressionBody weightBody) i (parameters q cc (weightData l K p a b u v den)) ≐
        qmul (qmul LW PV) WP :=
    (progression_entry q cc l K p a b u v den i).eqTrans (swap_last LW WP PV)
  have rhs : Γ ⊢[PRAAx] evaluate (ap2 rowF i (headData q l jm d c)) z ≐ qmul (qmul LW PV) FW :=
    (evaluate_congr (row_at q l jm d c i) (.eqRefl z)).eqTrans
      ((row_term_evaluation q l jm d c t z).eqTrans
        ((qmul_associative (qmul LW PV) (reciprocal one t)
            (scalarSum (qmul (negativeLog jm t) (qsub z c)) d)).eqTrans
          (qmul_congr (.eqRefl _)
            (qmul_congr (.eqRefl _)
              (sum_index_congr scalarBody (.eqRefl _) (qmul_congr (.eqRefl _) hζ))))))
  have core : Γ ⊢[PRAAx] distanceBounded WP FW weightError (unit p) :=
    sampled_weight_against_row p jm d K t a b u v den B (Common.one_le_succ i) hb hden hK hz
      hnew hi h
  have cap : Γ ⊢[PRAAx] bounded (qmul LW PV) (B*succ (count q)) one :=
    bound_congr (.eqRefl _) (.eqRefl _) (one_mul one)
      (bounded_product LW PV B one (succ (count q)) one (le_refl one) (le_refl one)
        (log_weight_bound l t B hi) (progression_value_bounded q t))
  exact distance_congr lhs.eqSymm rhs.eqSymm (.eqRefl _) (.eqRefl _)
    (distance_mul_left_one (unit_positive p) cap core)

/-- **The first `m` summands of the class sum against the table.** -/
theorem head_agreement (q cc l K p a b u v den jm d c z B m : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hden : Γ ⊢[PRAAx] le one den)
    (hζ : Γ ⊢[PRAAx] qsub z c ≐ displacement one a b u v den)
    (hz : Γ ⊢[PRAAx] bounded (displacement one a b u v den) one one)
    (hK : Γ ⊢[PRAAx] le (rawClock p b) K)
    (hnew : Γ ⊢[PRAAx] le (meshPrecisionAtRadius p B one) jm)
    (hm : Γ ⊢[PRAAx] le m (unit B))
    (h : Γ ⊢[PRAAx] le (p+B*monus (outer one) one) (two*quo (succ d) (num 5))) :
    Γ ⊢[PRAAx] distanceBounded
      (sum (progressionBody weightBody) m (parameters q cc (weightData l K p a b u v den)))
      (evaluate (plusTable q l jm d c m) z) (m*rowError q B) (unit p) :=
  table_sum_distance rowF row_lengths (progressionBody weightBody) m
    (parameters q cc (weightData l K p a b u v den)) (headData q l jm d c) z (rowError q B)
    (unit p) (unit_positive p)
    (head_row_agreement q cc l K p a b u v den jm d c z B _ hb.wk hden.wk hζ.wk hz.wk hK.wk
      hnew.wk (le_trans Prf.hyp0 hm.wk) h.wk)

/-- The displacement of a vertex from the pole is the displacement of its point from one. -/
theorem vertex_displacement (J b H a j : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] qsub (centeredVertex J b H a j) (centeredVertex J one zero one zero) ≐
      displacement one a b j (b*H) b :=
  canonical_unique _ _ _ b (qsub_canonical _ _) (qsub_canonical _ _) hb
    (PrimeWindowTowerPrincipalColumn.displacement_represents J b H a j hb)
    (PrimeWindowNearOneTaylorBound.displacement_represents b H a j hb)

/-- **The head of the class sum at a vertex near the pole.** -/
theorem head_agreement_at_vertex (q cc l K p J b H a j N jm d B m : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hN : Γ ⊢[PRAAx] le one N)
    (near : Γ ⊢[PRAAx] withinAxis b H a j N)
    (hK : Γ ⊢[PRAAx] le (rawClock p b) K)
    (hnew : Γ ⊢[PRAAx] le (meshPrecisionAtRadius p B one) jm)
    (hm : Γ ⊢[PRAAx] le m (unit B))
    (h : Γ ⊢[PRAAx] le (p+B*monus (outer one) one) (two*quo (succ d) (num 5))) :
    Γ ⊢[PRAAx] distanceBounded
      (sum (progressionBody weightBody) m (parameters q cc (weightData l K p a b j (b*H) b)))
      (evaluate (plusTable q l jm d (centeredVertex J one zero one zero) m)
        (centeredVertex J b H a j))
      (m*rowError q B) (unit p) :=
  head_agreement q cc l K p a b j (b*H) b jm d (centeredVertex J one zero one zero)
    (centeredVertex J b H a j) B m hb hb (vertex_displacement J b H a j hb)
    (bounded_radius_mono_den (le_refl one) hN
      (PrimeWindowNearOneTaylorBound.displacement_bound b H a j N hb hN near))
    hK hnew hm h

/-- **The negative of the head of the class sum against the head table.** -/
theorem head_table_agreement_at_vertex (q cc l K p J b H a j N jm d B m : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hN : Γ ⊢[PRAAx] le one N)
    (near : Γ ⊢[PRAAx] withinAxis b H a j N)
    (hK : Γ ⊢[PRAAx] le (rawClock p b) K)
    (hnew : Γ ⊢[PRAAx] le (meshPrecisionAtRadius p B one) jm)
    (hm : Γ ⊢[PRAAx] le m (unit B))
    (h : Γ ⊢[PRAAx] le (p+B*monus (outer one) one) (two*quo (succ d) (num 5))) :
    Γ ⊢[PRAAx] distanceBounded
      (qmul minusOne
        (sum (progressionBody weightBody) m (parameters q cc (weightData l K p a b j (b*H) b))))
      (evaluate (headTable q l jm d (centeredVertex J one zero one zero) m)
        (centeredVertex J b H a j))
      (one*(m*rowError q B)) (unit p) :=
  distance_congr (.eqRefl _) (head_table_evaluation _ _ _ _ _ _ _).eqSymm (.eqRefl _) (.eqRefl _)
    (distance_mul_left_one (unit_positive p)
      (bounded_negative _ one one (le_refl one) qone_bounded)
      (head_agreement_at_vertex q cc l K p J b H a j N jm d B m hb hN near hK hnew hm h))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerHeadAgreement
