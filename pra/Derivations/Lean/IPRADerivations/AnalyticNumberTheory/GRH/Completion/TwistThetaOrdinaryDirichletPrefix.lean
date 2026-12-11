import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryDirichletTail
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryMellinDirichletRow
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOriginalTruncation
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterNamedBaseProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterPrunedSampling
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderLegendreSampleReadback
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaTableCoefficientReadback

/-! Compare the fixed ordinary Dirichlet prefix to its original table
sampling and to the Mellin column weights. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryDirichletPrefix

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexQuarticAbel (productBody)
open ComplexQuarticVariation (weightedPhase)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianEulerIntegrandName (powerF powerData)
open GaussianGammaEulerHeadShift (shifted subst_shifted)
open GaussianNameEquivalence (cross_diagonal_at cross_symm)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalSyntheticDivision (qmul_congr)
open GeneratedExponentTables (block indexOfRaw)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open PrimeRemainderLegendrePacket (legendreRaw)
open RawCharacterWeightedPhaseAgreement (coordinate ordinate)
open RawCharacterRealWeightAgreement (rawClock comparisonBit)
open CharacterHalfTurnReadback (halfTurnClock)
open CharacterRootQuarterSeparation (halfTurnDenominator halfTurnPrecision)
open CharacterRootQuarterFactors (separationFactor)
open CharacterRootQuarterProduct (fourthPowerBudget)
open CharacterCyclicRootMultiplication (cyclicProductBudget)
open CharacterRootWrappedProduct (wrapBudget)
open CharacterRootPhaseCutoffs (productBudget)
open TwistThetaCandidateReadback (primeCharacter)
open TwistThetaOrdinaryDirichletTail (weightedPrefix subst_weightedPrefix coefficientBody coefficient_at weight_at)
open TwistThetaOrdinaryMellinDirichletRow (reciprocal_time_power target_coordinate)
open TwistThetaRightDilatedCommonClock (coefficient)
open TwistThetaStripMellinDilation (subst_coefficient)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def powerWeightBody : PTm 2 :=
  let y := sndT (var 1)
  coefficient (var 0) (fstT y) (fstT (sndT y)) (sndT (sndT y))
def powerBody : PTm 2 := productBody coefficientBody powerWeightBody
def powerData (d p w B : PTm n) : PTm n := pairT d (pairT p (pairT w B))
def powerPrefix (N d p w B : PTm n) : PTm n := sum powerBody N (powerData d p w B)

ipra_subst powerData
ipra_subst powerPrefix
ipra_subst ordinate [ComplexPhase.subst_numerator, GaussianRationalHorner.subst_ofGaussian]
ipra_subst coordinate [RawCharacterNamedRationalPower.weightCoordinate, subst_ordinate,
  GaussianDominantPairAlgebra.subst_radiusPoint, GaussianRationalHorner.subst_qadd]
ipra_subst comparisonBit
ipra_subst rawClock [subst_comparisonBit, GaussianFastValueCut.subst_exponent]
ipra_subst indexOfRaw [LeanProofs.IPRA.Foundations.FilteredEnumeration.rank, subst_ap2]
ipra_subst halfTurnDenominator [separationFactor, two, one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
ipra_subst halfTurnPrecision [subst_halfTurnDenominator, GaussianRootSchedule.subst_binaryLength, fourthPowerBudget,
  productBudget, pw, subst_ap2, two, one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
ipra_subst halfTurnClock [subst_halfTurnDenominator, subst_halfTurnPrecision, GaussianRootSchedule.subst_binaryLength,
  CharacterRootPhaseCutoffs.subst_phasePrecisionFloor, cyclicProductBudget, wrapBudget, productBudget, pw,
  subst_ap2, two, one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

theorem weighted_row (i d K p a b tpos tneg den : PTm n) :
    Γ ⊢[PRAAx] inst2 TwistThetaOrdinaryDirichletTail.body i
      (TwistThetaOrdinaryDirichletTail.data d K p a b tpos tneg den) ≐
      qmul (primeCharacter d (succ i)) (weightedPhase K p a b tpos tneg den (succ i)) := by
  rw [TwistThetaOrdinaryDirichletTail.body, GaussianRationalAbel.product_at]
  exact qmul_congr (by simpa only [TwistThetaOrdinaryDirichletTail.data, TwistThetaPrimePrefixRadius.character_at] using
    (coefficient_at d i (ComplexQuarticEvaluator.data K p zero a b tpos tneg den)))
    (weight_at d i K p a b tpos tneg den)

theorem power_row (i d p w B : PTm n) :
    Γ ⊢[PRAAx] inst2 powerBody i (powerData d p w B) ≐ qmul (primeCharacter d (succ i)) (coefficient i p w B) := by
  let y := pairT p (pairT w B)
  have ht := snd_pair (Γ := Γ) d y
  have hp := (congrFst ht).eqTrans (fst_pair p (pairT w B))
  have hwb := (congrSnd ht).eqTrans (snd_pair p (pairT w B))
  have hw := (congrFst hwb).eqTrans (fst_pair w B)
  have hB := (congrSnd hwb).eqTrans (snd_pair w B)
  rw [powerBody, GaussianRationalAbel.product_at]
  apply qmul_congr
  · simpa only [powerData, y, TwistThetaPrimePrefixRadius.character_at] using (coefficient_at d i y)
  · unfold powerWeightBody
    simp only [powerData, inst2, subst_coefficient, subst_fstT, subst_sndT, Syn.subst_var,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ipra_congr (coefficient (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl i, hp, hw, hB]

theorem uniform_weight (N K p w B a b tpos tneg den : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hB : Γ ⊢[PRAAx] le one B) (hb : Γ ⊢[PRAAx] le one b)
    (hden : Γ ⊢[PRAAx] le one den) (hK : Γ ⊢[PRAAx] le (rawClock p b) K)
    (align : Γ ⊢[PRAAx] GaussianEulerIntegrandName.coefficient (shifted (shifted w B) B) B ≐ coordinate a b tpos tneg den) :
    Γ ⊢[PRAAx] distanceBounded (weightedPhase K p a b tpos tneg den N)
      (TwistThetaRightPhase.rawPhase p (shifted (shifted w B) B) B one N) (num 16) (unit p) := by
  let z := shifted (shifted w B) B
  let c := coordinate a b tpos tneg den
  have eq : Γ ⊢[PRAAx] RawCharacterNamedAnchorExponential.data N (GaussianEulerIntegrandName.coefficient z B) ≐
      RawCharacterNamedAnchorExponential.data N c := by
    ipra_congr (RawCharacterNamedAnchorExponential.data (var 0) (var 1) : PTm 2)
      with [.eqRefl N, align]
  have agree := GaussianNameEquivalence.cross_data_congr _ _ _ _ _ _ (.eqRefl _) eq
    (reciprocal_time_power z B N hB hN)
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ (unit_positive p)
      (RawCharacterNamedBaseProduct.raw_against_named p K N a b tpos tneg den hN hb hden hK)
      (cross_diagonal_at p (cross_symm _ _ _ _ agree)))

/-- The exact Legendre-weighted finite prefix used by the Mellin columns
has the same leading rows as the finite quartic evaluator. -/
theorem weight_prefix_distance (N d K p w B a b tpos tneg den : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hb : Γ ⊢[PRAAx] le one b) (hden : Γ ⊢[PRAAx] le one den)
    (hK : Γ ⊢[PRAAx] le (rawClock p b) K)
    (align : Γ ⊢[PRAAx] GaussianEulerIntegrandName.coefficient (shifted (shifted w B) B) B ≐ coordinate a b tpos tneg den) :
    Γ ⊢[PRAAx] distanceBounded (weightedPrefix N d K p a b tpos tneg den)
      (powerPrefix N d p w B) (N*num 16) (unit p) := by
  have hU := unit_positive (Γ := Γ) p
  ipra_qsum_dist [_hi] with [hB, hb, hden, hK, align, hU]
    using [weightedPrefix, powerPrefix, subst_powerData, TwistThetaOrdinaryDirichletTail.subst_data,
      subst_rawClock,
      GaussianEulerIntegrandName.subst_coefficient, subst_coordinate, subst_shifted]
  ipra_scope i sh Δ
  have base := uniform_weight (succ i) (sh K) (sh p) (sh w) (sh B) (sh a) (sh b)
    (sh tpos) (sh tneg) (sh den) (Common.one_le_succ i) hB hb hden hK align
  have prod := GaussianRationalRoundedPower.multiply_distance_bound _ _ _ _ _ hU
    (TwistThetaOriginalTruncation.character_unit (sh d) (succ i)) base
  exact distance_congr (weighted_row i (sh d) (sh K) (sh p) (sh a) (sh b) (sh tpos) (sh tneg) (sh den)).eqSymm
    (power_row i (sh d) (sh p) (sh w) (sh B)).eqSymm (.eqRefl _) (.eqRefl _) prod

private theorem original_table_row (d c K p a b tpos tneg den i : PTm n)
    (hd : Γ ⊢[PRAAx] d ≐ succ (pred d)) :
    let j := indexOfRaw d (legendreRaw d)
    let T := entry (block d) j
    let V := NonprincipalExponentCoefficient.valueTable (sndT T) d (fstT T) c
    Γ ⊢[PRAAx] inst2 CorrectedCharacterWeightedTail.body i
      (CorrectedCharacterScheduledTail.tableData V d K p a b tpos tneg den) ≐
      qmul (ChangedLevelCharacterSamples.sample d j c (succ i)) (weightedPhase K p a b tpos tneg den (succ i)) := by
  intro j T V
  exact (CorrectedCharacterScheduledTail.body_at V d K p a b tpos tneg den i).eqTrans
    (qmul_congr (ChangedLevelCharacterSamples.table_sample_at d j c (succ i) hd) (.eqRefl _))

/-- At the computed retained Legendre ordinal, every original table row
has the actual signed character coefficient to the same precision. -/
theorem original_prefix_distance (N d c K p a b tpos tneg den s : PTm n)
    (prime : Γ ⊢[PRAAx] Primes.prime d) (odd : Γ ⊢[PRAAx] par d ≐ one)
    (hden : Γ ⊢[PRAAx] le one den)
    (hc : Γ ⊢[PRAAx] le (CharacterHalfTurnReadback.halfTurnClock (RawExponentTableProgram.totientT d) s) c) :
    let j := indexOfRaw d (legendreRaw d)
    Γ ⊢[PRAAx] distanceBounded (RawCharacterPrunedSampling.shortPrefix N d j c K p a b tpos tneg den)
      (weightedPrefix N d K p a b tpos tneg den) (N*num 3) (unit s) := by
  intro j
  have hU := unit_positive (Γ := Γ) s
  have prime' := LeanProofs.IPRA.AnalyticNumberTheory.Fermat.prime_shift prime
  ipra_qsum_dist [_hi] with [odd, hden, hc, hU]
    using [j, RawCharacterPrunedSampling.shortPrefix, CorrectedCharacterScheduledTail.rawFiniteValue,
      weightedPrefix, CorrectedCharacterScheduledTail.subst_tableData, NonprincipalExponentCoefficient.subst_valueTable,
      subst_indexOfRaw, GeneratedExponentTables.subst_block,
      PrimeRemainderLegendrePacket.subst_legendreRaw, subst_entry, subst_fstT, subst_sndT,
      TwistThetaOrdinaryDirichletTail.subst_data, subst_halfTurnClock,
      RawExponentTableProgram.subst_totientT]
  ipra_scope i sh Δ
  have hp : Δ ⊢[PRAAx] Primes.prime (sh d) := prime'.wk
  have hP := Common.pos_of_two_le hp.andE₁
  have rad := CorrectedCharacterScheduledTail.weight_bounded_three
    (sh K) (sh p) (sh a) (sh b) (sh tpos) (sh tneg) (sh den) i hden
  have signed := PrimeRemainderLegendreSampleReadback.sampled_legendre_sign (sh d) (succ i) (sh c) (sh s) hp odd hc
  have coeff := distance_congr (.eqRefl _)
    (TwistThetaTableCoefficientReadback.quadratic_coefficient_eq (sh d) (succ i) hp).eqSymm
    (.eqRefl _) (.eqRefl _) signed
  have prod := GaussianRationalRoundedPower.distance_mul_left_one hU rad coeff
  exact distance_congr
    ((GaussianRationalPowerAlgebra.qmul_commutative _ _).eqTrans
      (original_table_row (sh d) (sh c) (sh K) (sh p) (sh a) (sh b) (sh tpos) (sh tneg) (sh den) i hP).eqSymm)
    ((GaussianRationalPowerAlgebra.qmul_commutative _ _).eqTrans
      (weighted_row i (sh d) (sh K) (sh p) (sh a) (sh b) (sh tpos) (sh tneg) (sh den)).eqSymm)
    (Common.mul_one_right _) (.eqRefl _) prod

#print axioms weight_prefix_distance
#print axioms original_prefix_distance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryDirichletPrefix
