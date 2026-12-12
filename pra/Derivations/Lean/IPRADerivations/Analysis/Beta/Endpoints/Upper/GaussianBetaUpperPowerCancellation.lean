import IPRADerivations.Analysis.Logarithm.PositiveAxis.GaussianPositiveRationalLogarithmProperness
import IPRADerivations.Analysis.Euler.Integration.GaussianEulerIntegrandName
import IPRADerivations.Analysis.Exponential.IntegerPowers.GaussianRobinMeshExponential

/-!
# Cancellation of the actual two exponential factors at the upper beta endpoint

The unchanged rational-time power at encoded time ((bN)/b) uses
the same logarithm value as the original positive integer mesh name.
Its exponent and the original finite Euler exponent sum to the
negative logarithm of (N). The actual exponential product is
therefore the original exact reciprocal of (N).
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianBetaUpperPowerCancellation

open_ipra
open GaussianGammaFiniteApproximantName (logF logExponentF logExponentData exponentialInputData exponential_input)
open GaussianGammaEulerShift (negativeLogData)
open GaussianEulerIntegrandName (coefficient powerExponentF powerExponentData powerRadius powerF powerData)
open GaussianGammaCanonicalExponent (constantF constant_at constant_regular)
open GaussianNameArithmetic (addF addData add_fast multiplyF multiplyData multiply_fast)
open GaussianNameEquivalence (crossEquivalent cross_refl cross_symm cross_trans)
open GaussianGammaAdjacentCutoff (multiply_cross)
open GaussianRationalHorner (qadd qzero positive_product ofGaussian canonical_unique represents_congr)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qmul_zero_left)
open GaussianRationalMatrixFiniteSums (minusOne)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalMetric (distanceBounded qnegative qnegative_represents)
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S hB)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem mesh_at_one (Q : PTm n) : Γ ⊢[PRAAx]
    GammaMeshRobinLogBridge.harmonicLog one Q ≐ (RationalGaussianEmbedding.scalarZero : PTm n) := by
  let D := Products.fact (Q*one)
  have sums : Γ ⊢[PRAAx] S (Q*one) D ≐ S Q D := congrAp2 (sumF hB) (by ipra_ring) (.eqRefl _)
  exact (RationalIntegerNormalization.normalize_integer (GammaMeshRobinLogBridge.harmonicNumerator one Q)
    (ZT.ofNat zero) D (GammaEulerMesh.factorial_positive _) (by
      apply ZT.derive; simp only [ZT.toZ_mul,ZT.toZ_ofNat]
      change Groth.ι (IPRA.Q.mk Γ (S (Q*one) D))-Groth.ι (IPRA.Q.mk Γ (S Q D)) =
        Groth.ι (IPRA.Q.mk Γ D)*Groth.ι (IPRA.Q.mk Γ zero)
      rw [natEq sums]; simp)).eqTrans
    (RationalIntegerNormalization.normalize_integer (Γ := Γ) (ZT.ofNat zero) (ZT.ofNat zero) (one : PTm n)
      (le_refl one) (by apply ZT.derive; simp only [ZT.toZ_mul,ZT.toZ_ofNat]; ipra_simps; ring)).eqSymm

theorem integer_log_at_one (p : PTm n) : Γ ⊢[PRAAx] ap2 logF p one ≐ (qzero : PTm n) := by
  refine (GaussianGammaFiniteApproximantName.log_sample_at p one).eqTrans
    (Prf.eqTrans ?_ RationalGaussianEmbedding.embed_zero)
  ipra_congr (RationalGaussianEmbedding.embed (var 0) : PTm 1) with [mesh_at_one (GammaEulerConstantName.mesh p)]

theorem negative_log_at_one (p : PTm n) : Γ ⊢[PRAAx] ap2 logExponentF p (negativeLogData one) ≐ (qzero : PTm n) :=
  let t := GaussianFastValueCut.exponent (GaussianNameArithmetic.multiplyModulus logF constantF one minusOne) p
  (GaussianNameArithmetic.multiply_at logF constantF one minusOne p).eqTrans
    ((GaussianNameArithmetic.recode_congr
      ((qmul_congr (integer_log_at_one t) (constant_at t minusOne)).eqTrans (qmul_zero_left minusOne))).eqTrans
      (GaussianExponentialReference.recode_fixed _ GaussianRationalSyntheticDivision.qzero_canonical))

def logClock (p : PTm n) : PTm n := GaussianFastValueCut.exponent two p

theorem rational_log_integer_at (p N : PTm n) : Γ ⊢[PRAAx]
    GaussianPositiveRationalLogarithm.sample p N one ≐ ap2 logF (logClock p) N :=
  let t := logClock p
  let hU := GaussianRationalHorner.canonical_congr (GaussianGammaFiniteApproximantName.log_sample_at t N)
    (RationalGaussianEmbedding.embed_canonical _)
  (GaussianPositiveRationalLogarithm.sample_at p N one).eqTrans
    ((GaussianNameArithmetic.recode_congr ((qadd_congr (.eqRefl _) (negative_log_at_one t)).eqTrans
      (GaussianReciprocalHorner.qadd_zero_right _ hU))).eqTrans (GaussianExponentialReference.recode_fixed _ hU))

private theorem integer_diagonal (p N : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] distanceBounded (GaussianPositiveRationalLogarithm.sample p N one) (ap2 logF p N) two (unit p) := by
  let t := logClock p; let U := unit p; let V := unit t
  have hUV : Γ ⊢[PRAAx] le U V := GaussianExponentialReference.unit_monotone (le_add_right _ _)
  exact distance_congr (rational_log_integer_at p N).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (distance_radius_mono _ _ _ _ two U (positive_product _ _ (unit_positive t) (unit_positive p)) (unit_positive p)
      (by ipra_le (Groth.ι (IPRA.Q.mk Γ U))*sl hUV)
      (GaussianNameEquivalence.point_at logF N t p (GaussianGammaFiniteApproximantName.log_regular N hN)))

theorem rational_log_integer (N : PTm n) (hN : Γ ⊢[PRAAx] le one N) : Γ ⊢[PRAAx]
    crossEquivalent GaussianPositiveRationalLogarithm.logF logF (GaussianPositiveRationalLogarithm.data N one) N := by
  refine GaussianNameEquivalence.diagonal_to_cross _ _ _ _
    (GaussianPositiveRationalLogarithm.name_regular N one (.andI hN (le_refl _)))
    (GaussianGammaFiniteApproximantName.log_regular N hN) (.allI ?_)
  simpa only [GaussianNameEquivalence.diagonalEquivalent, GaussianPositiveRationalLogarithm.subst_data,
    GaussianPositiveRationalLogarithm.sample, Syn.shift, ConciseIPRA.PTm.subst_succ,
    ConciseIPRA.PTm.subst_zero, GaussianEuclideanPointDistance.unit] using
    integer_diagonal (var 0) (Syn.shift N) (by simpa [Fm.shift, Syn.shift] using hN.shift)

theorem upper_log (b N : PTm n) (hb : Γ ⊢[PRAAx] le one b) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] crossEquivalent GaussianPositiveRationalLogarithm.logF logF
      (GaussianPositiveRationalLogarithm.data (b*N) b) N :=
  cross_trans _ _ _ _ _ _ (GaussianPositiveRationalLogarithmProperness.original_logarithm_proper
    (b*N) b N one (.andI (positive_product _ _ hb hN) hb) (.andI hN (le_refl _)) (by ipra_ring))
    (rational_log_integer N hN)

theorem coefficient_cancellation (z B : PTm n) (hB : Γ ⊢[PRAAx] le one B) : Γ ⊢[PRAAx]
    qadd (coefficient z B) (qnegative (ofGaussian z B)) ≐ minusOne := by
  apply canonical_unique _ _ (ComplexLogarithmRemainder.neg (ComplexLogarithmRemainder.scale B ComplexLogarithmRemainder.oneCode))
    _ (GaussianRationalHorner.qadd_canonical _ _) (GaussianRationalMetric.qnegative_canonical _) hB
    (hrv := qnegative_represents _ _ _ (GaussianRationalReciprocal.qone_represents_scaled (Γ := Γ) B))
  apply represents_congr (.eqRefl _) (hAB := .eqRefl _)
    (h := GaussianRationalHorner.qadd_represents _ _ _ _ B hB (GaussianEulerIntegrandName.coefficient_represents z B hB)
      (qnegative_represents _ _ _ (GaussianRationalHorner.ofGaussian_represents z B hB)))
  apply GaussianRootAlgebra.equal_of_values
  all_goals simp only [GaussianRootAlgebra.re_add,GaussianRootAlgebra.im_add,GaussianRootAlgebra.re_sub,
    GaussianRootAlgebra.im_sub,GaussianRootAlgebra.re_neg,GaussianRootAlgebra.im_neg]; ring

theorem exponent_sum (z B b N : PTm n) (hB : Γ ⊢[PRAAx] le one B) (hb : Γ ⊢[PRAAx] le one b)
    (hN : Γ ⊢[PRAAx] le one N) : Γ ⊢[PRAAx]
    crossEquivalent (addF powerExponentF logExponentF) logExponentF
      (addData (powerExponentData z B (b*N) b) (logExponentData z B N)) (negativeLogData N) :=
  let c := coefficient z B; let d := qnegative (ofGaussian z B)
  let j := GaussianPositiveRationalLogarithm.name_regular (b*N) b (.andI (positive_product _ _ hb hN) hb)
  let l := GaussianGammaFiniteApproximantName.log_regular N hN
  let hc := constant_regular (Γ := Γ) c
  let q := GaussianGammaFiniteApproximantName.log_exponent_regular z B N hN
  cross_trans _ _ _ _ _ _
    (GaussianNameArithmetic.add_equivalent powerExponentF logExponentF logExponentF logExponentF
      (powerExponentData z B (b*N) b) (multiplyData logF constantF N c) (logExponentData z B N) (logExponentData z B N)
      (multiply_fast _ _ _ _ hc j) (multiply_fast _ _ _ _ l hc) q q
      (GaussianNameEquivalence.cross_to_diagonal _ _ _ _ (cross_trans _ _ _ _ _ _
        (multiply_cross constantF constantF GaussianPositiveRationalLogarithm.logF logF c c
          (GaussianPositiveRationalLogarithm.data (b*N) b) N hc hc j l (cross_refl _ _ hc) (upper_log b N hb hN))
        (GaussianNameRingLaws.multiply_commutative constantF logF c N hc l)))
      (GaussianNameEquivalence.cross_to_diagonal _ _ _ _ (cross_refl _ _ q)))
    (cross_trans _ _ _ _ _ _
      (cross_symm _ _ _ _ (GaussianNameRingLaws.distributive logF constantF constantF N c d l hc (constant_regular d)))
      (multiply_cross logF logF (addF constantF constantF) constantF N N (addData c d) minusOne
        l l (add_fast _ _ _ _ hc (constant_regular d)) (constant_regular _) (cross_refl _ _ l)
        (cross_trans _ _ _ _ _ _ (GaussianGammaEulerShift.constant_sum_cross c d)
          (GaussianGammaWeierstrassApproximant.constant_data_cross _ _ (coefficient_cancellation z B hB)))))

theorem original_product (z B b N : PTm n) (hB : Γ ⊢[PRAAx] le one B) (hb : Γ ⊢[PRAAx] le one b)
    (hN : Γ ⊢[PRAAx] le one N) : Γ ⊢[PRAAx]
    crossEquivalent (multiplyF powerF (GaussianRadiusExponentialName.nameF logExponentF)) constantF
      (multiplyData powerF (GaussianRadiusExponentialName.nameF logExponentF)
        (powerData z B (b*N) b) (exponentialInputData logExponentF (logExponentData z B N)))
      (GaussianGammaEulerShiftLimit.reciprocalPoint N) :=
  let y := logExponentData z B N; let u := negativeLogData N
  cross_trans _ _ _ _ _ _
    (GaussianGammaFoldedApproximantBalance.exponential_product_equivalent powerExponentF logExponentF logExponentF
      (powerRadius z B (b*N) b) (GaussianNameBounds.U logExponentF y) (GaussianNameBounds.U logExponentF u)
      (powerExponentData z B (b*N) b) y u
      (exponential_input _ _ (GaussianEulerIntegrandName.power_exponent_regular z B (b*N) b
        (.andI hB (.andI (positive_product _ _ hb hN) hb))))
      (exponential_input _ _ (GaussianGammaFiniteApproximantName.log_exponent_regular z B N hN))
      (exponential_input _ _ (GaussianGammaEulerShift.negative_log_regular N hN))
      (exponent_sum z B b N hB hb hN))
    (GaussianRobinMeshExponential.mesh_exponential_inverse N hN)

theorem original_beta_upper_power_cancellation_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 4
    ((le one (var 1) ⋏ le one (var 2) ⋏ le one (var 3)) ⟶
      crossEquivalent (multiplyF powerF (GaussianRadiusExponentialName.nameF logExponentF)) constantF
        (multiplyData powerF (GaussianRadiusExponentialName.nameF logExponentF)
          (powerData (var 0) (var 1) (var 2*var 3) (var 2))
          (exponentialInputData logExponentF (logExponentData (var 0) (var 1) (var 3))))
        (GaussianGammaEulerShiftLimit.reciprocalPoint (var 3))) :=
  closeUniv 4 (.impI (original_product _ _ _ _ Prf.hyp0.andE₁ Prf.hyp0.andE₂.andE₁ Prf.hyp0.andE₂.andE₂))

end LeanProofs.IPRA.Analysis.GaussianBetaUpperPowerCancellation
