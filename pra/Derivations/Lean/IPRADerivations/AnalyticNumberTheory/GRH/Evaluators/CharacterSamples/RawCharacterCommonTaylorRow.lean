import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterTaylorMeshRetiming
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterPrecision
import IPRADerivations.Analysis.Exponential.Estimates.GaussianExponentialRationalRadiusTail

/-!
# A common mesh and term count for the original raw row

A computed later named observation pays both mesh retiming and the
requested finite term count. The remaining explicit factorial comparison
controls the discarded terms at the common harmonic sample.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RawCharacterCommonTaylorRow

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_radius_mono distance_radius_mono_den distance_triangle_same)
open GaussianRationalExponentialTail (scalarPrefix)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPolynomialExponential (scalarBody factorial_positive)
open GaussianRationalRoundedPower (multiply_distance_bound)
open Products (fact)
open QuarticTaylorCoefficientProgram (negativeLog)
open RawCharacterHarmonicExponentialReading
  (anchorClock exponentClock logClock radius anchorTaylorRow weighted_phase_against_taylor_row_uniform)
open RawCharacterNamedAnchorExponential (inversePower)
open RawCharacterTaylorMeshRetiming
  (rowInput row_input_bound meshPrecision actualRowMesh actualRowDegree inverse_power_bound row_mesh_distance
    row_input_bound_at_radius row_mesh_distance_at_radius)
open RawCharacterWeightedPhaseAgreement (displacement)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def commonRow (j M N A z : PTm n) : PTm n :=
  qmul (inversePower A N) (scalarPrefix (rowInput j N z) M)

def observationClock (p B M : PTm n) : PTm n := meshPrecision p B+M

theorem observation_clock_later (p B M : PTm n) : Γ ⊢[PRAAx] le p (observationClock p B M) :=
  le_trans (le_add_right p _) (le_add_right (meshPrecision p B) M)

theorem actual_mesh_later (s N A z : PTm n) : Γ ⊢[PRAAx] le s (actualRowMesh s N A z) := by
  ipra_le! using [actualRowMesh, RawCharacterHarmonicExponentialReading.meshClock, GaussianFastValueCut.exponent,
    GaussianRadiusExponentialName.inputPrecision, anchorClock, logClock, exponentClock]

theorem actual_terms_later (s N A z : PTm n) :
    Γ ⊢[PRAAx] le s (succ (actualRowDegree s N A z)) := by
  unfold actualRowDegree RawCharacterHarmonicExponentialReading.cutoff
  ipra_rw [GaussianRationalExponentialTail.last_successor (radius N z) (anchorClock s N A z + num 4)]
  ipra_le! using [anchorClock, GaussianFastValueCut.exponent, GaussianRationalExponentialTail.cutoff]

/-- The established exponential cutoff pays both factorial guards. -/
theorem factorial_guards_of_cutoff (p B M : PTm n) (hM : Γ ⊢[PRAAx] le (ExponentialTail.Nt B p) M) :
    Γ ⊢[PRAAx] le (two*B) (succ M) ⋏ le ((two*pw B M)*unit p) (fact M) := by
  have cap : Γ ⊢[PRAAx] le (unit (p + num 4) * pw B M) (fact M) :=
    GaussianScalarExponentialProductTail.term_dyadic_bound B p M hM
  have power := GaussianExponentialReference.unit_monotone
    (by ipra_le! : Γ ⊢[PRAAx] le (succ p) (p + num 4))
  have hsucc : Γ ⊢[PRAAx] unit (succ p) ≐ unit p * two := pw_succ two p
  refine .andI (by ipra_le! with [hM] using [ExponentialTail.Nt]) ?_
  ipra_le! with [cap, mul_le_mul_right (pw B M) power, hsucc]

private theorem common_degree_distance_of_input_bound (p j M L N A z B : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hInput : Γ ⊢[PRAAx] bounded (rowInput j N z) B one)
    (hML : Γ ⊢[PRAAx] le M L) (hTail : Γ ⊢[PRAAx] le (two*B) (succ M))
    (hBudget : Γ ⊢[PRAAx] le ((two*pw B M)*unit p) (fact M)) :
    Γ ⊢[PRAAx] distanceBounded (commonRow j L N A z) (commonRow j M N A z) one (unit p) := by
  let q := rowInput j N z
  let k := monus L M
  have tail := GaussianExponentialRationalRadiusTail.finite_remainder q B one M k
    (le_refl one) hInput (by ipra_le! with [hTail])
  have align : Γ ⊢[PRAAx] scalarPrefix q (M + k) ≐ scalarPrefix q L :=
    GaussianRationalFiniteSum.sum_index_congr scalarBody (eq_add_of_le hML).eqSymm (.eqRefl q)
  have error := distance_congr align (.eqRefl _) (.eqRefl _)
    ((congrMul (pw_base_one M) (.eqRefl _)).eqTrans (one_mul _)) tail
  have small := distance_radius_mono _ _ _ _ one (unit p) (factorial_positive M) (unit_positive p)
    (by ipra_le! with [hBudget]) error
  exact multiply_distance_bound _ _ _ _ _ (unit_positive p) (inverse_power_bound A N hN) small

theorem common_degree_distance (p j M L N A z B : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hz : Γ ⊢[PRAAx] bounded z one one) (hj : Γ ⊢[PRAAx] bounded (negativeLog j N) B one)
    (hML : Γ ⊢[PRAAx] le M L) (hTail : Γ ⊢[PRAAx] le (two*B) (succ M))
    (hBudget : Γ ⊢[PRAAx] le ((two*pw B M)*unit p) (fact M)) :
    Γ ⊢[PRAAx] distanceBounded (commonRow j L N A z) (commonRow j M N A z) one (unit p) :=
  common_degree_distance_of_input_bound p j M L N A z B hN (row_input_bound j N z B hz hj) hML hTail hBudget

private theorem finish_common_row (p v cost t j M N A z B : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hM : Γ ⊢[PRAAx] le M t)
    (hInput : Γ ⊢[PRAAx] bounded (rowInput j N z) B one)
    (hTail : Γ ⊢[PRAAx] le (two*B) (succ M))
    (hBudget : Γ ⊢[PRAAx] le ((two*pw B M)*unit p) (fact M))
    (pay : Γ ⊢[PRAAx] le (cost*unit p) (unit v))
    (retimed : Γ ⊢[PRAAx] distanceBounded (anchorTaylorRow t N A z)
      (commonRow j (succ (actualRowDegree t N A z)) N A z) cost (unit v)) :
    Γ ⊢[PRAAx] distanceBounded (anchorTaylorRow t N A z) (commonRow j M N A z) two (unit p) := by
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ (unit_positive p)
      (distance_radius_mono _ _ _ _ one (unit p) (unit_positive v) (unit_positive p)
        (by ipra_le! with [pay]) retimed)
      (common_degree_distance_of_input_bound p j M _ N A z B hN hInput
        (le_trans hM (actual_terms_later t N A z)) hTail hBudget))

theorem actual_row_against_common (p j M N A z B : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hz : Γ ⊢[PRAAx] bounded z one one)
    (hnew : Γ ⊢[PRAAx] le (meshPrecision p B) j)
    (hold : Γ ⊢[PRAAx] bounded (negativeLog (actualRowMesh (observationClock p B M) N A z) N) B one)
    (hj : Γ ⊢[PRAAx] bounded (negativeLog j N) B one)
    (hTail : Γ ⊢[PRAAx] le (two*B) (succ M)) (hBudget : Γ ⊢[PRAAx] le ((two*pw B M)*unit p) (fact M)) :
    Γ ⊢[PRAAx] distanceBounded (anchorTaylorRow (observationClock p B M) N A z)
      (commonRow j M N A z) two (unit p) := by
  let v := meshPrecision p B
  let t := observationClock p B M
  have hp : Γ ⊢[PRAAx] le v (actualRowMesh t N A z) :=
    le_trans (le_add_right v M) (actual_mesh_later t N A z)
  exact finish_common_row p v _ t j M N A z B hN (le_add_left M v)
    (row_input_bound j N z B hz hj) hTail hBudget
    (GaussianFastValueCut.query_budget (pw (num 3) B*two) p)
    (row_mesh_distance v (actualRowMesh t N A z) j (actualRowDegree t N A z) N A z B hN hz hp hnew hold hj)

private theorem weighted_phase_via_row (p t K N A a b tpos tneg den row : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le one den)
    (later : Γ ⊢[PRAAx] le p t)
    (hK : Γ ⊢[PRAAx] le (RawCharacterRealWeightAgreement.rawClock t b) K)
    (tail : Γ ⊢[PRAAx] distanceBounded (anchorTaylorRow t N A (displacement A a b tpos tneg den))
      row two (unit p)) :
    Γ ⊢[PRAAx] distanceBounded (ComplexQuarticVariation.weightedPhase K p a b tpos tneg den N)
      row (num 15) (unit p) := by
  have phase := distance_symmetric _ _ _ _ (unit_positive p)
    (RawCharacterPrecision.weighted_phase_later K p t a b tpos tneg den N hN later)
  have raw := distance_radius_mono_den (unit_positive p) (GaussianExponentialReference.unit_monotone later)
    (weighted_phase_against_taylor_row_uniform t K N A a b tpos tneg den hN hb hd hK)
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ (unit_positive p) phase
      (distance_triangle_same _ _ _ _ _ _ (unit_positive p) raw tail))

theorem weighted_phase_against_common_row (p j M K N A a b tpos tneg den B : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le one den)
    (hK : Γ ⊢[PRAAx] le (RawCharacterRealWeightAgreement.rawClock (observationClock p B M) b) K)
    (hz : Γ ⊢[PRAAx] bounded (displacement A a b tpos tneg den) one one)
    (hnew : Γ ⊢[PRAAx] le (meshPrecision p B) j)
    (hold : Γ ⊢[PRAAx] bounded
      (negativeLog (actualRowMesh (observationClock p B M) N A (displacement A a b tpos tneg den)) N) B one)
    (hj : Γ ⊢[PRAAx] bounded (negativeLog j N) B one)
    (hTail : Γ ⊢[PRAAx] le (two*B) (succ M)) (hBudget : Γ ⊢[PRAAx] le ((two*pw B M)*unit p) (fact M)) :
    Γ ⊢[PRAAx] distanceBounded (ComplexQuarticVariation.weightedPhase K p a b tpos tneg den N)
      (commonRow j M N A (displacement A a b tpos tneg den)) (num 15) (unit p) := by
  exact weighted_phase_via_row p (observationClock p B M) K N A a b tpos tneg den _
    hN hb hd (observation_clock_later p B M) hK
    (actual_row_against_common p j M N A _ B hN hz hnew hold hj hTail hBudget)

/-- The harmonic mesh pays both the larger exponential radius and the
scale by which multiplication enlarges the input error. -/
def meshPrecisionAtRadius (p B L : PTm n) : PTm n :=
  GaussianFastValueCut.exponent (pw (num 3) (B*L)*(L*two)) p

def observationClockAtRadius (p B L M : PTm n) : PTm n := meshPrecisionAtRadius p B L+M

ipra_subst meshPrecisionAtRadius [GaussianFastValueCut.subst_exponent,pw,subst_ap2,two]
ipra_subst observationClockAtRadius

theorem actual_row_against_common_at_radius (p j M N A z B L : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hz : Γ ⊢[PRAAx] bounded z L one)
    (hnew : Γ ⊢[PRAAx] le (meshPrecisionAtRadius p B L) j)
    (hold : Γ ⊢[PRAAx] bounded (negativeLog (actualRowMesh (observationClockAtRadius p B L M) N A z) N) B one)
    (hj : Γ ⊢[PRAAx] bounded (negativeLog j N) B one)
    (hTail : Γ ⊢[PRAAx] le (two*(B*L)) (succ M))
    (hBudget : Γ ⊢[PRAAx] le ((two*pw (B*L) M)*unit p) (fact M)) :
    Γ ⊢[PRAAx] distanceBounded (anchorTaylorRow (observationClockAtRadius p B L M) N A z)
      (commonRow j M N A z) two (unit p) := by
  let v := meshPrecisionAtRadius p B L
  let t := observationClockAtRadius p B L M
  have hp : Γ ⊢[PRAAx] le v (actualRowMesh t N A z) :=
    le_trans (le_add_right v M) (actual_mesh_later t N A z)
  exact finish_common_row p v _ t j M N A z (B*L) hN (le_add_left M v)
    (row_input_bound_at_radius j N z B L hz hj) hTail hBudget
    (GaussianFastValueCut.query_budget (pw (num 3) (B*L)*(L*two)) p)
    (row_mesh_distance_at_radius v (actualRowMesh t N A z) j (actualRowDegree t N A z)
      N A z B L hN hz hp hnew hold hj)

/-- The literal raw sampling and common finite exponential row compare
on an arbitrary bounded disk at the radius-dependent harmonic clock. -/
theorem weighted_phase_against_common_row_at_radius (p j M K N A a b tpos tneg den B L : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le one den)
    (hK : Γ ⊢[PRAAx] le (RawCharacterRealWeightAgreement.rawClock (observationClockAtRadius p B L M) b) K)
    (hz : Γ ⊢[PRAAx] bounded (displacement A a b tpos tneg den) L one)
    (hnew : Γ ⊢[PRAAx] le (meshPrecisionAtRadius p B L) j)
    (hold : Γ ⊢[PRAAx] bounded
      (negativeLog (actualRowMesh (observationClockAtRadius p B L M) N A (displacement A a b tpos tneg den)) N) B one)
    (hj : Γ ⊢[PRAAx] bounded (negativeLog j N) B one)
    (hTail : Γ ⊢[PRAAx] le (two*(B*L)) (succ M))
    (hBudget : Γ ⊢[PRAAx] le ((two*pw (B*L) M)*unit p) (fact M)) :
    Γ ⊢[PRAAx] distanceBounded (ComplexQuarticVariation.weightedPhase K p a b tpos tneg den N)
      (commonRow j M N A (displacement A a b tpos tneg den)) (num 15) (unit p) := by
  exact weighted_phase_via_row p (observationClockAtRadius p B L M) K N A a b tpos tneg den _
    hN hb hd (le_trans (le_add_right p _) (le_add_right _ M)) hK
    (actual_row_against_common_at_radius p j M N A _ B L hN hz hnew hold hj hTail hBudget)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RawCharacterCommonTaylorRow
