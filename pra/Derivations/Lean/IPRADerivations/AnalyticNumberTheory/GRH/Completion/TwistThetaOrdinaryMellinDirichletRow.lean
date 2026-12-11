import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaStripMellinDilation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaStripMollifierVertex
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterWeightedPhaseAgreement
import IPRADerivations.Analysis.Names.Arithmetic.NameTactics

/-! The reciprocal-time power in the ordinary Mellin column and the
original corrected Dirichlet evaluator denote the same complex power. -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryMellinDirichletRow

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEulerIntegrandName (coefficient powerF powerData power_input)
open GaussianGammaCanonicalExponent (constantF constant_regular)
open GaussianGammaEulerHeadShift (shifted)
open GaussianGammaEulerShift (negativeLogData negative_log_regular)
open GaussianGammaFiniteApproximantName (logExponentF log_regular)
open GaussianNameEquivalence (crossEquivalent cross_refl cross_symm cross_trans cross_diagonal_at)
open GaussianNameRingLaws (zeroF zero_at zero_fast)
open GaussianPositiveRationalLogarithm (baseF negativeF logF)
open GaussianRationalHorner (qzero)
open GaussianRationalMetric (distanceBounded)
open RawCharacterWeightedPhaseAgreement (coordinate factoredF factoredData rowCost)
open TwistThetaStripMollifierVertex (phaseNumerator phaseDenominator)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem mesh_log_one_at (p : PTm n) : Γ ⊢[PRAAx] ap2 baseF p one ≐ qzero := by
  let Q := GammaEulerConstantName.mesh p
  let D := Products.fact (Q*one)
  let a := GammaMeshRobinLogBridge.harmonicNumerator one Q
  have eqMul : Γ ⊢[PRAAx] Q*one ≐ Q := by ipra_ring
  have same : Γ ⊢[PRAAx] LeanProofs.IPRA.AnalyticNumberTheory.Harmonic.S (Q*one) D ≐
      LeanProofs.IPRA.AnalyticNumberTheory.Harmonic.S Q D := by
    ipra_congr (LeanProofs.IPRA.AnalyticNumberTheory.Harmonic.S (var 0) (var 1) : PTm 2)
      with [eqMul, .eqRefl D]
  have integer : Γ ⊢[PRAAx] ZT.eq a (ZT.ofNat D * ZT.ofNat zero) := by
    apply ZT.derive
    have e := natEq same
    simp only [ZT.toZ_mul, ZT.toZ_ofNat]
    simp only [a, D, GammaMeshRobinLogBridge.harmonicNumerator, ZT.toZ]
    ipra_simps
    linear_combination e
  have norm := RationalIntegerNormalization.normalize_integer a (ZT.ofNat zero) D
    (GammaEulerMesh.factorial_positive _) integer
  have zeroCode : Γ ⊢[PRAAx] RationalIntegerNormalization.integerCode (ZT.ofNat (zero : PTm n)) ≐
      RationalGaussianEmbedding.scalarZero :=
    (RationalIntegerNormalization.normalize_integer (ZT.ofNat zero) (ZT.ofNat zero) one (le_refl one)
      (by apply ZT.derive; simp only [ZT.toZ_mul, ZT.toZ_ofNat]; ipra_simps; ring)).eqSymm
  exact (GaussianGammaFiniteApproximantName.log_sample_at p one).eqTrans
    ((RationalGaussianRealPart.embed_congr (norm.eqTrans zeroCode)).eqTrans RationalGaussianEmbedding.embed_zero)

theorem reciprocal_time_log (N : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] crossEquivalent logF negativeF (GaussianPositiveRationalLogarithm.data one N) (negativeLogData N) := by
  have vanish : Γ ⊢[PRAAx] crossEquivalent baseF zeroF one (negativeLogData N) := by
    apply NameTactics.cross_of_sample_eq _ _ _ _ (log_regular one (le_refl one)) (zero_fast (negativeLogData N))
    simpa only [baseF, Syn.shift, one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using
      (mesh_log_one_at (Γ := Γ.map Fm.shift) (var 0)).eqTrans
        (zero_at (var 0) (Syn.shift (negativeLogData N))).eqSymm
  have negative := negative_log_regular N hN
  exact cross_trans _ _ _ _ _ _ (NameTactics.add_cross vanish (cross_refl _ _ negative))
    (GaussianNameRingLaws.add_zero_left _ _ negative)

/-- The two original programs agree with independent observation clocks. -/
theorem reciprocal_time_power (w B N : PTm n) (hB : Γ ⊢[PRAAx] le one B) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] crossEquivalent powerF RawCharacterNamedAnchorExponential.nameF
      (powerData w B one N) (RawCharacterNamedAnchorExponential.data N (coefficient w B)) := by
  let c := coefficient w B
  let x := negativeLogData N
  have hc := constant_regular (Γ := Γ) c
  have hn := negative_log_regular N hN
  have source : Γ ⊢[PRAAx] GaussianEulerIntegrandName.source w B one N :=
    .andI hB (.andI (le_refl one) hN)
  have e := cross_trans _ _ _ _ _ _
    (NameTactics.multiply_cross (cross_refl _ _ hc) (reciprocal_time_log N hN))
    (GaussianNameRingLaws.multiply_commutative constantF logExponentF c x hc hn)
  exact GaussianExponentialRadiusIndependence.independent_radii_proper _ _ _ _ _ _
    (power_input w B one N source)
    (GaussianGammaFiniteApproximantName.exponential_input _ _
      (RawCharacterNamedAnchorExponential.exponent_regular N c hN)) e

/-- The actual finite quartic row is close to the exact reciprocal-time
weight, including its signed phase. Any integral Taylor anchor is allowed. -/
theorem raw_weight_against_power (p K N A w B a b tpos tneg den : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hN : Γ ⊢[PRAAx] le one N) (hb : Γ ⊢[PRAAx] le one b)
    (hK : Γ ⊢[PRAAx] le (RawCharacterRealWeightAgreement.rawClock p b) K)
    (align : Γ ⊢[PRAAx] coefficient w B ≐ coordinate a b tpos tneg den) :
    Γ ⊢[PRAAx] distanceBounded (ComplexQuarticVariation.weightedPhase K p a b tpos tneg den N)
      (ap2 powerF p (powerData w B one N)) (rowCost N a b tpos tneg den+two) (unit p) := by
  let c := coordinate a b tpos tneg den
  have dataEq : Γ ⊢[PRAAx] RawCharacterNamedAnchorExponential.data N (coefficient w B) ≐
      RawCharacterNamedAnchorExponential.data N c := by
    ipra_congr (RawCharacterNamedAnchorExponential.data (var 0) (var 1) : PTm 2) with [.eqRefl N, align]
  have power := GaussianNameEquivalence.cross_data_congr _ _ _ _ _ _ (.eqRefl _) dataEq
    (reciprocal_time_power w B N hB hN)
  have hc := GaussianRationalHorner.qadd_canonical (Γ := Γ)
    (RawCharacterNamedRationalPower.weightCoordinate a b)
    (RawCharacterWeightedPhaseAgreement.ordinate tpos tneg den)
  have anchor : Γ ⊢[PRAAx] crossEquivalent RawCharacterNamedAnchorExponential.nameF factoredF
      (RawCharacterNamedAnchorExponential.data N c) (factoredData N A a b tpos tneg den) :=
    RawCharacterNamedAnchorExponential.anchor_factorization N A c hN hc
  exact GaussianRationalDistanceOrder.distance_triangle_same _ _ _ _ _ _ (unit_positive p)
    (RawCharacterWeightedPhaseAgreement.weighted_phase_against_anchor p K N A a b tpos tneg den hN hb hK)
    (cross_diagonal_at p (cross_symm _ _ _ _ (cross_trans _ _ _ _ _ _ power anchor)))

/-- Normalize the actual detector query at the original rational target. -/
theorem target_coordinate (A D : PTm n) (B : ZT n) (hD : Γ ⊢[PRAAx] le one D) :
    let w := phaseNumerator A D B
    let E := phaseDenominator D
    Γ ⊢[PRAAx] coefficient (shifted (shifted w E) E) E ≐
      coordinate (D+two*A) E B.pos B.neg D := by
  intro w E
  have hE : Γ ⊢[PRAAx] le one E := by ipra_pos with [hD] using [E, phaseDenominator]
  ipra_gauss_eq with [hD, hE] using [coefficient, w, E, phaseNumerator, phaseDenominator, shifted,
    GaussianGammaEulerHeadLower.translated, coordinate, RawCharacterNamedRationalPower.weightCoordinate,
    RawCharacterWeightedPhaseAgreement.ordinate, GaussianDominantPairAlgebra.radiusPoint,
    GaussianDominantPairAlgebra.radiusNumerator, ComplexPhase.numerator]

#print axioms target_coordinate
#print axioms reciprocal_time_power
#print axioms raw_weight_against_power

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryMellinDirichletRow
