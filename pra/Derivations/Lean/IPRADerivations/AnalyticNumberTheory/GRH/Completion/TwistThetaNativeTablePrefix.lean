import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaNativeDirichletCofinal
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderSignedLocalMean

/-! Compare the twisted table used by the raw evaluator with the
original sampled twist at the same phase clock and the same weights. -/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaNativeTablePrefix

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open ChangedLevelCharacterSamples (sample)
open CharacterCyclicRootMultiplication (cyclicProductBudget)
open CharacterRootPhaseCutoffs (subst_phasePrecisionFloor)
open ComplexQuarticVariation (weightedPhase)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric)
open GaussianRationalHorner (qmul positive_product)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalSyntheticDivision (qmul_congr)
open GeneratedExponentTables (block count subst_block subst_count)
open PrimeRemainderLegendreSampleReadback (twistPhaseClock)
open PrimeRemainderSignedLocalMean (subst_table)
open PrimeRemainderTwistOrdinal (table)
open TwistThetaNativeProgression (body data subst_data body_at)
open TwistThetaOrdinaryDirichletPrefix (subst_halfTurnClock)
open TwistThetaOrdinaryDirichletTail (weightedSumFor weightedBody lift_at weight_at)
open TwistThetaResidueClasses (nativeTwist)
open TwistThetaTableCoefficientReadback (native_twist_table_coefficient)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def budget : PTm n := num 3*(pw (num 3) (num 8)+cyclicProductBudget)

ipra_subst budget [cyclicProductBudget, CharacterRootWrappedProduct.wrapBudget,
  CharacterRootPhaseCutoffs.productBudget, pw, subst_ap2, PTm.subst_num]
ipra_subst twistPhaseClock [subst_phasePrecisionFloor, subst_halfTurnClock, RawExponentTableProgram.subst_totientT]

theorem weighted_at (q o d c K p a b tpos tneg den i : PTm n) :
    let x := data q o d c
    Γ ⊢[PRAAx] inst2 (weightedBody body) i (TwistThetaOrdinaryDirichletTail.data x K p a b tpos tneg den) ≐
      qmul (nativeTwist q o d c (succ i)) (weightedPhase K p a b tpos tneg den (succ i)) := by
  intro x
  rw [weightedBody, GaussianRationalAbel.product_at]
  exact qmul_congr ((lift_at body x i (ComplexQuarticEvaluator.data K p zero a b tpos tneg den)).eqTrans
    (body_at q o d c i)) (weight_at x i K p a b tpos tneg den)

theorem table_at (M j c K p a b tpos tneg den i : PTm n)
    (hM : Γ ⊢[PRAAx] le one M) :
    let T := entry (block M) j
    let V := NonprincipalExponentCoefficient.valueTable (sndT T) M (fstT T) c
    Γ ⊢[PRAAx] inst2 CorrectedCharacterWeightedTail.body i
      (CorrectedCharacterScheduledTail.tableData V M K p a b tpos tneg den) ≐
      qmul (sample M j c (succ i)) (weightedPhase K p a b tpos tneg den (succ i)) := by
  intro T V
  exact (CorrectedCharacterScheduledTail.body_at V M K p a b tpos tneg den i).eqTrans
    (qmul_congr (ChangedLevelCharacterSamples.table_sample_at M j c (succ i) (Common.pos_of_one_le hM)) (.eqRefl _))

theorem prefix_distance (N q o d c K p a b tpos tneg den s : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q)) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (odd : Γ ⊢[PRAAx] par d ≐ one) (cop : Γ ⊢[PRAAx] gcd q d ≐ one)
    (hden : Γ ⊢[PRAAx] le one den) (late : Γ ⊢[PRAAx] le (twistPhaseClock d s) c) :
    Γ ⊢[PRAAx] distanceBounded
      (RawCharacterPrunedSampling.shortPrefix N (q*d) (entry (table q d) o) c K p a b tpos tneg den)
      (weightedSumFor body N (data q o d c) K p a b tpos tneg den) (N*budget) (unit s) := by
  have hU := unit_positive (Γ := Γ) s
  ipra_qsum_dist [_hi] with [hq, ho, hd, odd, hden, late, hU]
    using [subst_data, subst_count, subst_block, subst_table, subst_twistPhaseClock, subst_budget,
      AnalyticNumberTheory.Fermat.subst_prime, par, RawCharacterPrunedSampling.shortPrefix,
      CorrectedCharacterScheduledTail.rawFiniteValue, weightedSumFor, CorrectedCharacterScheduledTail.subst_tableData,
      NonprincipalExponentCoefficient.subst_valueTable, subst_entry, subst_fstT, subst_sndT,
      TwistThetaOrdinaryDirichletTail.subst_data]
  ipra_scope i sh Δ shifting [q, o, d, c, K, p, a, b, tpos, tneg, den, s]
  have cop' : Δ ⊢[PRAAx] gcd q' d' ≐ one := by
    simpa only [q', d', sh, Fm.shift, Syn.shift, Fm.subst_eq, AnalyticNumberTheory.SievePairSum.subst_gcd',
      one, PTm.subst_succ, PTm.subst_zero] using (cop.shift.wk : Δ ⊢[PRAAx] Fm.shift (gcd q d ≐ one))
  have hM := positive_product _ _ hq (le_trans Common.one_le_two hd.andE₁)
  have coeff := native_twist_table_coefficient q' d' o' c' (succ i) s' (Common.one_le_succ _)
    hq hd odd cop' ho late
  have weight := CorrectedCharacterScheduledTail.weight_bounded_three K' p' a' b' tpos' tneg' den' i hden
  have close := GaussianRationalRoundedPower.distance_mul_left_one hU weight (distance_symmetric _ _ _ _ hU coeff)
  exact distance_congr
    ((qmul_commutative _ _).eqTrans (table_at (q'*d') (entry (table q' d') o') c' K' p' a' b'
      tpos' tneg' den' i hM).eqSymm)
    ((qmul_commutative _ _).eqTrans (weighted_at q' o' d' c' K' p' a' b' tpos' tneg' den' i).eqSymm)
    (.eqRefl _) (.eqRefl _) close

#print axioms weighted_at
#print axioms prefix_distance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaNativeTablePrefix
