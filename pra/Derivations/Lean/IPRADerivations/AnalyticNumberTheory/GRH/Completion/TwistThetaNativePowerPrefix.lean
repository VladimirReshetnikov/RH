import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaNativeTablePrefix

/-! Match the cofinal raw evaluator weights to the original finite
Dirichlet prefix. Both the character and the reciprocal power may
be sampled earlier in the stored polynomial. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaNativePowerPrefix

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootPhaseCutoffs (phasePrecisionFloor productBudget)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEulerIntegrandName (powerF powerData power_regular)
open GaussianGammaEulerHeadShift (shifted subst_shifted)
open GaussianNameEquivalence (point_at_later)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_den distance_triangle_same)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRoundedPower (distance_mul_left_one multiply_distance_bound)
open GaussianRationalSyntheticDivision (qmul_congr)
open GeneratedExponentTables (count subst_count)
open RawCharacterRealWeightAgreement (rawClock)
open RawCharacterWeightedPhaseAgreement (coordinate)
open RetainedCharacterDyadicRadius (phaseClock)
open TwistThetaCharacterAmplitudes (characterData subst_characterData rawCharacterBody raw_character_at)
open TwistThetaCoefficientPhaseTransfer (native_clock_transfer subst_phaseClock)
open TwistThetaNativeProgression (body data subst_data)
open TwistThetaNativeTablePrefix (weighted_at)
open TwistThetaOrdinaryDirichletPrefix (uniform_weight subst_coordinate subst_rawClock)
open TwistThetaOrdinaryDirichletTail (weightedSumFor weightedBody)
open TwistThetaOriginalTruncation (character_unit)
open TwistThetaResidueClasses (nativeTwist)
open TwistThetaRightDilatedCommonClock (coefficient)
open TwistThetaRightDirichletPrefix (dirichletPrefix prefixBody prefixData term_at subst_prefixData)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rowCost : PTm n := num 3*productBudget+num 36

ipra_subst rowCost [productBudget]

theorem earlier_row (q o d c s i r w B : PTm n) :
    Γ ⊢[PRAAx] inst2 (prefixBody rawCharacterBody) i (prefixData d (characterData q o c s) r w B) ≐
      qmul (nativeTwist q o d c (succ i)) (coefficient i r w B) :=
  (term_at rawCharacterBody i d (characterData q o c s) r w B).eqTrans
    (qmul_congr (qmul_congr (.eqRefl _) (raw_character_at q o c s i)) (.eqRefl _))

theorem row_distance (q o d c c₀ s i K p r w B a b tpos tneg den : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (phase : Γ ⊢[PRAAx] le (phaseClock r) c₀) (later : Γ ⊢[PRAAx] le c₀ c)
    (hB : Γ ⊢[PRAAx] le one B) (hb : Γ ⊢[PRAAx] le one b) (hden : Γ ⊢[PRAAx] le one den)
    (hK : Γ ⊢[PRAAx] le (rawClock p b) K) (hpr : Γ ⊢[PRAAx] le r p)
    (align : Γ ⊢[PRAAx] GaussianEulerIntegrandName.coefficient (shifted (shifted w B) B) B ≐
      coordinate a b tpos tneg den) :
    Γ ⊢[PRAAx] distanceBounded
      (inst2 (weightedBody body) i (TwistThetaOrdinaryDirichletTail.data (data q o d c) K p a b tpos tneg den))
      (inst2 (prefixBody rawCharacterBody) i (prefixData d (characterData q o c₀ s) r w B)) rowCost (unit r) := by
  let z := shifted (shifted w B) B
  let m := succ i
  have pos := Common.pos_of_one_le hq
  have hU := unit_positive (Γ := Γ) r
  have floor : Γ ⊢[PRAAx] le (phasePrecisionFloor r) c₀ := by
    ipra_le! with [phase] using [phaseClock, phasePrecisionFloor]
  have sample := native_clock_transfer q o c₀ c m r pos ho floor later
  have twist := multiply_distance_bound _ _ _ _ _ hU (character_unit d m) sample
  have wt := CorrectedCharacterScheduledTail.weight_bounded_three K p a b tpos tneg den i hden
  have first := distance_congr (qmul_commutative _ _) (qmul_commutative _ _) (.eqRefl _) (.eqRefl _)
    (distance_mul_left_one hU wt twist)
  have reg := power_regular z B one m (.andI hB (.andI (le_refl one) (Common.one_le_succ i)))
  have power := point_at_later powerF (powerData z B one m) r p reg hpr
  have change := distance_radius_mono_den hU (GaussianExponentialReference.unit_monotone hpr)
    (uniform_weight m K p w B a b tpos tneg den (Common.one_le_succ i) hB hb hden hK align)
  have cap := TwistThetaNativeDirichletProduct.twist_bound q o d c₀ m r pos ho phase
  have last := distance_mul_left_one hU cap (distance_triangle_same _ _ _ _ _ _ hU change power)
  exact distance_congr (weighted_at q o d c K p a b tpos tneg den i).eqSymm
    (earlier_row q o d c₀ s i r w B).eqSymm (by unfold rowCost; ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ hU first last)

theorem prefix_distance (N q o d c c₀ s K p r w B a b tpos tneg den : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (phase : Γ ⊢[PRAAx] le (phaseClock r) c₀) (later : Γ ⊢[PRAAx] le c₀ c)
    (hB : Γ ⊢[PRAAx] le one B) (hb : Γ ⊢[PRAAx] le one b) (hden : Γ ⊢[PRAAx] le one den)
    (hK : Γ ⊢[PRAAx] le (rawClock p b) K) (hpr : Γ ⊢[PRAAx] le r p)
    (align : Γ ⊢[PRAAx] GaussianEulerIntegrandName.coefficient (shifted (shifted w B) B) B ≐
      coordinate a b tpos tneg den) :
    Γ ⊢[PRAAx] distanceBounded (weightedSumFor body N (data q o d c) K p a b tpos tneg den)
      (dirichletPrefix rawCharacterBody N d (characterData q o c₀ s) r w B) (N*rowCost) (unit r) := by
  ipra_qsum_dist [_hi] with [hq, ho, phase, later, hB, hb, hden, hK, hpr, align]
    using [weightedSumFor, dirichletPrefix, subst_data, subst_prefixData, subst_characterData, subst_count,
      subst_phaseClock, subst_rowCost, TwistThetaOrdinaryDirichletTail.subst_data, subst_rawClock,
      GaussianEulerIntegrandName.subst_coefficient, subst_coordinate, subst_shifted]
  ipra_scope i sh Δ shifting [q, o, d, c, c₀, s, K, p, r, w, B, a, b, tpos, tneg, den]
  exact row_distance q' o' d' c' c₀' s' i K' p' r' w' B' a' b' tpos' tneg' den'
    hq ho phase later hB hb hden hK hpr align

#print axioms row_distance
#print axioms prefix_distance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaNativePowerPrefix
