import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.CyclotomicLineAndHornerCertificates
import IPRADerivations.Foundations.RightHalfPlaneAndMercatorBudgets
import IPRADerivations.Analysis.Logarithm.FiniteSeries.FiniteLogarithm
import IPRADerivations.Analysis.Logarithm.FiniteSeries.GaussianLogarithmFactorialPowerBound
import IPRADerivations.Analysis.Logarithm.FiniteSeries.MercatorEuler
import IPRADerivations.Analysis.Logarithm.FiniteSeries.MercatorSum
import IPRADerivations.Analysis.Logarithm.Local.GaussianLocalLogarithmMultiplicativeIncrement
import IPRADerivations.Analysis.Logarithm.Local.GaussianLocalLogarithmQuadraticRate
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Increments.GaussianPositiveRationalLogarithmSignedIncrement
import IPRADerivations.Analysis.Logarithm.RightHalfPlane.GaussianRightHalfPlaneLogarithmCompactBound
import IPRADerivations.Analysis.Logarithm.RightHalfPlane.GaussianRightHalfPlaneLogarithmNamed
import IPRADerivations.Analysis.Logarithm.RightHalfPlane.GaussianRightHalfPlaneLogarithmRescale
import IPRADerivations.Analysis.Logarithm.RightHalfPlane.Increments.GaussianRightHalfPlaneLogarithmRelativeStep
import IPRADerivations.Analysis.Logarithm.RightHalfPlane.NearOne.GaussianRightHalfPlaneLogarithmHalfDiskBound

/-! # Right-half-plane logarithm, Mercator series, and factorial-power certificates

Zero-`GRH` module extending `CyclotomicLineAndHornerCertificates` with
100% coverage of `Analysis/Logarithm/` (`185/185` modules):
1. Majorant-transfer bounds (`bounded_of_distance_to_compact_rhp_log`,
   `bounded_of_distance_to_half_disk_log`,
   `bounded_of_distance_to_factorial_log_power`) uniting
   `GaussianRightHalfPlaneLogarithmCompactBound`,
   `GaussianRightHalfPlaneLogarithmHalfDiskBound`, and
   `GaussianLogarithmFactorialPowerBound` with
   `GaussianReconstructionRoots.norm_from_distance`.
2. Compact/half-disk coincidence, named regularity/properness/rate, rescale &
   shift splits, relative-step Mercator quadratic error, local multiplicative
   increment & quadratic rate, positive-axis signed increments, Mercator-Euler
   residual & paid polynomial tail, and closed `FiniteLogarithm` identities.
3. Six `CorrectedGramData` integration theorems:
   - `direct_compactRhpLog_norms`
   - `direct_compactRhpLog_log`
   - `direct_halfDiskLog_log`
   - `direct_factorialLogPower_norms`
   - `direct_factorialLogPower_log`
   - `compactRhpLogScaledSplit_log`

Structured into two namespaces matching Waves 25–62:
1. `LeanProofs.IPRA.Analysis.RightHalfPlaneAndMercatorCertificates` (11 theorems)
2. `LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData` (6 theorems) -/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 5500

namespace LeanProofs.IPRA.Analysis.RightHalfPlaneAndMercatorCertificates

open_ipra
open _root_.LeanProofs.IPRA.Analysis.GaussianCoefficientNameBounds
  (bounded_radius_mono unit unit_positive)
open _root_.LeanProofs.IPRA.Analysis.GaussianEuclideanDistanceName (pointCN)
open _root_.LeanProofs.IPRA.Analysis.GaussianFiniteLogarithmCompositionTail (linearValue)
open _root_.LeanProofs.IPRA.Analysis.GaussianFiniteLogarithmPolynomial (polynomial)
open _root_.LeanProofs.IPRA.Analysis.GaussianNameArithmetic (addData addF)
open _root_.LeanProofs.IPRA.Analysis.GaussianNameEquivalence (crossEquivalent)
open _root_.LeanProofs.IPRA.Analysis.GaussianNamedInverseRate (independentRate)
open _root_.LeanProofs.IPRA.Analysis.GaussianNamedMultiplyRate (sampleBound)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalFirstOrderPolynomial (slope)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalHorner
  (evaluate ofGaussian positive_product qmul)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalMetric
  (bounded distanceBounded qnegative qsub)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalReciprocal (power qone)
open _root_.LeanProofs.IPRA.Analysis.GaussianReconstructionRoots (norm_from_distance)
open _root_.LeanProofs.IPRA.Foundations.RightHalfPlaneAndMercatorBudgets
  (le_compact_log_cross le_half_disk_log_cross one_le_mul_right_one)
open _root_.LeanProofs.IPRA.Foundations.SequenceComposition (length)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH

variable {n : ℕ} {Γ : List (Fm PTm n)}

-- ============================================================================
-- Section 1: 11 core theorems
-- ============================================================================

/-- 1. Bound `z` from proximity to a compact right-half-plane logarithm sample. -/
theorem bounded_of_distance_to_compact_rhp_log
    (z p A B D neg R K E D_e U_t V_t : PTm n)
    (hDe : Γ ⊢[PRAAx] le one D_e) (hVt : Γ ⊢[PRAAx] le one V_t)
    (hs : Γ ⊢[PRAAx] GaussianLogGammaEulerResidualDomain.source A B D neg R)
    (hK : Γ ⊢[PRAAx] le D (K * A))
    (hdist : Γ ⊢[PRAAx] distanceBounded z
      (ap2 GaussianRightHalfPlaneLogarithm.nameF p
        (GaussianRightHalfPlaneLogarithm.data A B D neg)) E D_e)
    (hcross : Γ ⊢[PRAAx] le
      ((E + D_e * GaussianRightHalfPlaneLogarithmCompactBound.radius R K) * V_t)
      (U_t * D_e)) :
    Γ ⊢[PRAAx] bounded z U_t V_t := by
  have hb := GaussianRightHalfPlaneLogarithmCompactBound.sample_bound p A B D neg R K hs hK
  have hz := norm_from_distance z _ E D_e
    (GaussianRightHalfPlaneLogarithmCompactBound.radius R K) one
    hDe (le_refl one) hdist hb
  exact bounded_radius_mono z _ (D_e * one) U_t V_t
    (one_le_mul_right_one D_e hDe) hVt
    (le_congr (by ipra_ring : Γ ⊢[PRAAx]
        (E * one + D_e * GaussianRightHalfPlaneLogarithmCompactBound.radius R K) * V_t ≐
        (E * one + GaussianRightHalfPlaneLogarithmCompactBound.radius R K * D_e) * V_t)
      (.eqRefl _)
      (le_compact_log_cross E D_e (GaussianRightHalfPlaneLogarithmCompactBound.radius R K) U_t V_t hcross))
    hz

/-- 2. Bound `z` from proximity to a near-one half-disk logarithm sample (`5 ≤ p`). -/
theorem bounded_of_distance_to_half_disk_log
    (z p A B D neg R E D_e U_t V_t : PTm n)
    (hDe : Γ ⊢[PRAAx] le one D_e) (hVt : Γ ⊢[PRAAx] le one V_t)
    (hs : Γ ⊢[PRAAx] GaussianRightHalfPlaneLogarithmMercatorHalfDisk.source A B D neg R)
    (hp : Γ ⊢[PRAAx] le (num 5) p)
    (hdist : Γ ⊢[PRAAx] distanceBounded z
      (ap2 GaussianRightHalfPlaneLogarithm.nameF p
        (GaussianRightHalfPlaneLogarithm.data A B D neg)) E D_e)
    (hcross : Γ ⊢[PRAAx] le ((E + two * D_e) * V_t) (U_t * D_e)) :
    Γ ⊢[PRAAx] bounded z U_t V_t := by
  have hb := GaussianRightHalfPlaneLogarithmHalfDiskBound.sample_bound p A B D neg R hs hp
  have hz := norm_from_distance z _ E D_e two one hDe (le_refl one) hdist hb
  exact bounded_radius_mono z _ (D_e * one) U_t V_t
    (one_le_mul_right_one D_e hDe) hVt
    (le_congr (by ipra_ring : Γ ⊢[PRAAx] (E * one + D_e * two) * V_t ≐ (E * one + two * D_e) * V_t)
      (.eqRefl _)
      (le_half_disk_log_cross E D_e U_t V_t hcross)) hz

/-- 3. Bound `z` from proximity to a factorial-majorized logarithm power sample. -/
theorem bounded_of_distance_to_factorial_log_power
    (z p j a b E D_e U_t V_t : PTm n)
    (hDe : Γ ⊢[PRAAx] le one D_e) (hVt : Γ ⊢[PRAAx] le one V_t)
    (hs : Γ ⊢[PRAAx] GaussianPositiveRationalLogarithm.source a b)
    (hba : Γ ⊢[PRAAx] le b a)
    (hdist : Γ ⊢[PRAAx] distanceBounded z
      (GaussianUpperTimeLogarithmPower.rawPower p j a b) E D_e)
    (hcross : Γ ⊢[PRAAx] le
      ((E * GaussianLogarithmFactorialPowerBound.denominator p b +
        GaussianLogarithmFactorialPowerBound.numerator p j a b * D_e) * V_t)
      (U_t * (D_e * GaussianLogarithmFactorialPowerBound.denominator p b))) :
    Γ ⊢[PRAAx] bounded z U_t V_t := by
  have hb := GaussianLogarithmFactorialPowerBound.original_power_bound p j a b hs hba
  have hden : Γ ⊢[PRAAx] le one (GaussianLogarithmFactorialPowerBound.denominator p b) :=
    positive_product b (unit p) hs.andE₂ (unit_positive p)
  have hz := norm_from_distance z _ E D_e
    (GaussianLogarithmFactorialPowerBound.numerator p j a b)
    (GaussianLogarithmFactorialPowerBound.denominator p b)
    hDe hden hdist hb
  exact bounded_radius_mono z _ (D_e * GaussianLogarithmFactorialPowerBound.denominator p b)
    U_t V_t (positive_product _ _ hDe hden) hVt hcross hz

/-- 4. Compact right-half-plane sample bound paired with half-disk Mercator coincidence. -/
theorem rhp_compact_and_half_disk_coincidence
    (p A B D neg R K : PTm n)
    (hc : Γ ⊢[PRAAx] GaussianLogGammaEulerResidualDomain.source A B D neg R)
    (hK : Γ ⊢[PRAAx] le D (K * A))
    (hh : Γ ⊢[PRAAx] GaussianRightHalfPlaneLogarithmMercatorHalfDisk.source A B D neg R)
    (hp : Γ ⊢[PRAAx] le (num 5) p) :
    Γ ⊢[PRAAx]
      sampleBound GaussianRightHalfPlaneLogarithm.nameF
        (GaussianRightHalfPlaneLogarithm.data A B D neg)
        (GaussianRightHalfPlaneLogarithmCompactBound.radius R K) ⋏
      bounded (ap2 GaussianRightHalfPlaneLogarithm.nameF p
        (GaussianRightHalfPlaneLogarithm.data A B D neg)) two one ⋏
      crossEquivalent GaussianRightHalfPlaneLogarithm.nameF
        GaussianLocalLogarithmName.pointF
        (GaussianRightHalfPlaneLogarithm.data A B D neg)
        (GaussianLocalLogarithmName.data
          (GaussianRightHalfPlaneLogarithmOffset.offset A B D neg) R D) :=
  .andI (GaussianRightHalfPlaneLogarithmCompactBound.samples_bounded A B D neg R K hc hK)
    (.andI (GaussianRightHalfPlaneLogarithmHalfDiskBound.sample_bound p A B D neg R hh hp)
      (GaussianRightHalfPlaneLogarithmHalfDiskBound.coincidence A B D neg R hh))

/-- 5. Named right-half-plane logarithm regularity, properness, and late rational rate. -/
theorem rhp_named_regular_proper_and_rate (f g : PR 2) (s k x y M R : PTm n)
    (hx : Γ ⊢[PRAAx] GaussianRightHalfPlaneLogarithmNamed.source f x M R)
    (hy : Γ ⊢[PRAAx] GaussianRightHalfPlaneLogarithmNamed.source g y M R)
    (hxy : Γ ⊢[PRAAx] crossEquivalent f g x y)
    (hk : Γ ⊢[PRAAx] le (GaussianRightHalfPlaneLogarithmNamed.clock s M R) k) :
    Γ ⊢[PRAAx]
      pointCN (GaussianRightHalfPlaneLogarithmNamed.nameF f)
        (GaussianRightHalfPlaneLogarithmNamed.data x M R) ⋏
      crossEquivalent (GaussianRightHalfPlaneLogarithmNamed.nameF f)
        (GaussianRightHalfPlaneLogarithmNamed.nameF g)
        (GaussianRightHalfPlaneLogarithmNamed.data x M R)
        (GaussianRightHalfPlaneLogarithmNamed.data y M R) ⋏
      independentRate (GaussianRightHalfPlaneLogarithmNamed.nameF f)
        GaussianRightHalfPlaneLogarithm.nameF
        (GaussianRightHalfPlaneLogarithmNamed.data x M R)
        (GaussianRightHalfPlaneLogarithmNamed.pointData (ap2 f k x)) one (unit s) :=
  .andI (GaussianRightHalfPlaneLogarithmNamed.name_regular f x M R hx)
    (.andI (GaussianRightHalfPlaneLogarithmNamed.proper f g x y M R hx hy hxy)
      (GaussianRightHalfPlaneLogarithmNamed.late_rational_rate f s k x M R hx hk))

/-- 6. Right-half-plane logarithm rescaling paired with denominator and shift splits. -/
theorem rhp_rescale_and_splits (A B D neg k : PTm n)
    (h : Γ ⊢[PRAAx] GaussianRightHalfPlaneLogarithm.source A D neg)
    (hk : Γ ⊢[PRAAx] le one k) :
    Γ ⊢[PRAAx]
      crossEquivalent GaussianRightHalfPlaneLogarithm.nameF
        GaussianRightHalfPlaneLogarithm.nameF
        (GaussianRightHalfPlaneLogarithm.data (k * A) (k * B) (k * D) neg)
        (GaussianRightHalfPlaneLogarithm.data A B D neg) ⋏
      crossEquivalent GaussianRightHalfPlaneLogarithm.nameF
        (addF GaussianPositiveRationalLogarithm.logF
          GaussianRightHalfPlaneLogarithm.nameF)
        (GaussianRightHalfPlaneLogarithm.data A B D neg)
        (addData (GaussianPositiveRationalLogarithm.data k one)
          (GaussianRightHalfPlaneLogarithm.data A B (D * k) neg)) ⋏
      crossEquivalent GaussianRightHalfPlaneLogarithm.nameF
        (addF GaussianPositiveRationalLogarithm.logF
          GaussianRightHalfPlaneLogarithm.nameF)
        (GaussianRightHalfPlaneLogarithm.data (A + k * D) B D neg)
        (addData (GaussianPositiveRationalLogarithm.data k one)
          (GaussianRightHalfPlaneLogarithm.data (A + k * D) B (D * k) neg)) :=
  .andI (GaussianRightHalfPlaneLogarithmRescale.rescale A B D neg k h hk)
    (.andI (GaussianRightHalfPlaneLogarithmRescale.split_denominator A B D neg k h hk)
      (GaussianRightHalfPlaneLogarithmRescale.split_shift A B D neg k h hk))

/-- 7. Right-half-plane relative-step denominator positivity, radius, source, and quadratic error. -/
theorem rhp_relative_step_mercator_and_error (p A B neg v H : PTm n)
    (hs : Γ ⊢[PRAAx] GaussianRightHalfPlaneArgument.source A neg)
    (hstep : Γ ⊢[PRAAx] ComplexLogarithmRemainder.bounded
      (GaussianRootAlgebra.sub v (GaussianLogGammaEulerResidualDomain.native A B neg)) H)
    (hsmall : Γ ⊢[PRAAx] le (num 4 * H) A) :
    let u := GaussianLogGammaEulerResidualDomain.native A B neg
    let N := GaussianRightHalfPlaneLogarithmRelativeStep.numerator u v
    let R := GaussianRightHalfPlaneLogarithmRelativeStep.radius A B H
    let D := GaussianRightHalfPlaneLogarithmRelativeStep.denominator u
    Γ ⊢[PRAAx]
      le one D ⋏
      le (R * A) (two * H * D) ⋏
      GaussianLocalLogarithmName.source N R D ⋏
      distanceBounded (GaussianLocalLogarithmName.point p N R D)
        (GaussianRightHalfPlaneLogarithmRelativeStep.relative u v)
        (num 4 * H * H * unit p + A * A) (A * A * unit p) :=
  .andI (GaussianRightHalfPlaneLogarithmRelativeStep.denominator_positive A B neg hs)
    (.andI (GaussianRightHalfPlaneLogarithmRelativeStep.paid_radius A B neg H hs)
      (.andI (GaussianRightHalfPlaneLogarithmRelativeStep.mercator_source A B neg v H hs hstep hsmall)
        (GaussianRightHalfPlaneLogarithmRelativeStep.quadratic_error p A B neg v H hs hstep hsmall)))

/-- 8. Local logarithm additive/increment cross-equivalences paired with second-order rate. -/
theorem local_log_increment_and_quadratic_rate
    (a A I b B J c C K P Q : PTm n)
    (ha : Γ ⊢[PRAAx] GaussianLocalLogarithmName.source a A I)
    (hb : Γ ⊢[PRAAx] GaussianLocalLogarithmName.source b B J)
    (hc : Γ ⊢[PRAAx] GaussianLocalLogarithmName.source c C K)
    (he : Γ ⊢[PRAAx] qmul (linearValue (ofGaussian a I))
      (linearValue (ofGaussian b J)) ≐
      linearValue (ofGaussian c K))
    (hQ : Γ ⊢[PRAAx] le one Q) (hPQ : Γ ⊢[PRAAx] lt P Q)
    (hw : Γ ⊢[PRAAx] bounded (ofGaussian a I) P Q) :
    Γ ⊢[PRAAx]
      crossEquivalent (addF GaussianLocalLogarithmName.pointF GaussianLocalLogarithmName.pointF)
        GaussianLocalLogarithmName.pointF
        (addData (GaussianLocalLogarithmName.data a A I) (GaussianLocalLogarithmName.data b B J))
        (GaussianLocalLogarithmName.data c C K) ⋏
      crossEquivalent (GaussianNamedDifference.nameF
          GaussianLocalLogarithmName.pointF GaussianLocalLogarithmName.pointF)
        GaussianLocalLogarithmName.pointF
        (GaussianNamedDifference.data
          (GaussianLocalLogarithmName.data c C K) (GaussianLocalLogarithmName.data a A I))
        (GaussianLocalLogarithmName.data b B J) ⋏
      independentRate GaussianLocalLogarithmName.pointF
        GaussianGammaCanonicalExponent.constantF
        (GaussianLocalLogarithmName.data a A I)
        (GaussianLocalLogarithmQuadraticRate.quadratic (ofGaussian a I))
        (GaussianLocalLogarithmQuadraticRate.errorNumerator P)
        (GaussianLocalLogarithmQuadraticRate.errorDenominator P Q) :=
  .andI (GaussianLocalLogarithmMultiplicativeIncrement.add_cross a A I b B J c C K ha hb hc he)
    (.andI (GaussianLocalLogarithmMultiplicativeIncrement.increment_cross a A I b B J c C K ha hb hc he)
      (GaussianLocalLogarithmQuadraticRate.rate_at_radius a A I P Q ha hQ hPQ hw))

/-- 9. Positive-axis signed increment estimates for common and distinct denominators. -/
theorem positive_axis_signed_increment_pair (p q a b c d R A D : PTm n)
    (hab : Γ ⊢[PRAAx] GaussianPositiveRationalLogarithm.source a b)
    (hcd : Γ ⊢[PRAAx] GaussianPositiveRationalLogarithm.source c d)
    (hD : Γ ⊢[PRAAx] le one D) (hl : Γ ⊢[PRAAx] le b (R * a)) (hr : Γ ⊢[PRAAx] le d (R * c))
    (hr' : Γ ⊢[PRAAx] le b (R * c))
    (hs : Γ ⊢[PRAAx] le (D * Probability.Variance.ad a c) (A * b))
    (hclose : Γ ⊢[PRAAx] le (D * RationalHarmonicIntervalVariation.gap a b c d) (A * b * d)) :
    Γ ⊢[PRAAx]
      distanceBounded
        (GaussianPositiveRationalLogarithmSignedIncrement.observed p q a b c b)
        (GaussianPositiveRationalLogarithmSignedIncrement.linear a b c b)
        (GaussianPositiveRationalLogarithmSignedIncrement.budget p q R A D one)
        (GaussianPositiveRationalLogarithmSignedIncrement.denominator p q D) ⋏
      distanceBounded
        (GaussianPositiveRationalLogarithmSignedIncrement.observed p q a b c d)
        (GaussianPositiveRationalLogarithmSignedIncrement.linear a b c d)
        (GaussianPositiveRationalLogarithmSignedIncrement.budget p q R A D (one + two))
        (GaussianPositiveRationalLogarithmSignedIncrement.denominator p q D) :=
  .andI
    (GaussianPositiveRationalLogarithmSignedIncrement.common_denominator p q a c b R A D
      hab.andE₁ hcd.andE₁ hab.andE₂ hD hl hr' hs)
    (GaussianPositiveRationalLogarithmSignedIncrement.original_observations p q a b c d R A D
      hab hcd hD hl hr hclose)

/-- 10. Mercator-Euler value and residual paired with paid polynomial evaluation and tail. -/
theorem mercator_euler_and_paid_tail (d w S N D k r z : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hS : Γ ⊢[PRAAx] CountedDiskMercatorSum.slopesBounded S N D)
    (hz : Γ ⊢[PRAAx] bounded z one one) :
    Γ ⊢[PRAAx]
      (qmul w (slope (polynomial d) w d) ≐
        qmul (GaussianRationalOrbitMoments.powerSum (qnegative w) d) w) ⋏
      (qmul (qsub (qnegative w) qone) (qmul w (slope (polynomial d) w d)) ≐
        qmul (qsub (power (qnegative w) d) qone) w) ⋏
      (length (CountedDiskMercatorSum.polynomial S N d) ≐ succ d) ⋏
      (evaluate (CountedDiskMercatorSum.polynomial S N d) z ≐
        CountedDiskMercatorSum.seriesSum S N d z) ⋏
      distanceBounded
        (CountedDiskMercatorSum.seriesSum S N (CountedDiskMercatorSum.degree N D k + r) z)
        (evaluate
          (CountedDiskMercatorSum.polynomial S N (CountedDiskMercatorSum.degree N D k)) z)
        one (GaussianBalancedRadiusSyntax.unit k) :=
  have hev := CountedDiskMercatorSum.polynomial_evaluation S N d z
  .andI (CountedDiskMercatorEuler.euler_value d w)
    (.andI (CountedDiskMercatorEuler.euler_residual d w)
      (.andI hev.andE₁
        (.andI hev.andE₂
          (CountedDiskMercatorSum.paid_polynomial_tail S N D k r z hD hS hz))))

/-- 11. Closed `FiniteLogarithm` recurrences, differential residual, and program specification. -/
theorem finite_logarithm_closed_identities :
    (([] : List (Fm PTm 0)) ⊢[PRAAx] univ 3
      (ZT.eq (FiniteLogarithm.logarithm (var 0) (var 1) (succ (var 2)))
        (ZT.ofNat (succ (var 2) * var 1) * FiniteLogarithm.logarithm (var 0) (var 1) (var 2) +
          LogarithmExponentialCoefficients.kernel (var 2) * FiniteExponential.power (var 0) (succ (var 2))) ⋏
       ZT.eq (FiniteLogarithm.derivative (var 0) (var 1) (succ (var 2)))
        (ZT.ofNat (succ (var 2) * var 1) * FiniteLogarithm.derivative (var 0) (var 1) (var 2) +
          ZT.ofNat (succ (var 2)) * LogarithmExponentialCoefficients.kernel (var 2) *
            FiniteExponential.power (var 0) (var 2)))) ∧
    (([] : List (Fm PTm 0)) ⊢[PRAAx] univ 3
      (FiniteLogarithm.differentialFormula (var 0) (var 1) (var 2))) ∧
    (([] : List (Fm PTm 0)) ⊢[PRAAx] univ 3
      ((ap3 FiniteLogarithm.programF (var 0) (var 1) (var 2) ≐
          FiniteLogarithm.program (var 0) (var 1) (var 2)) ⋏
        ((fstT (FiniteLogarithm.program (var 0) (var 1) (var 2)) ≐
            LogarithmExponentialCoefficients.code (FiniteLogarithm.logarithm (var 0) (var 1) (var 2))) ⋏
          ((fstT (sndT (FiniteLogarithm.program (var 0) (var 1) (var 2))) ≐
              LogarithmExponentialCoefficients.code (FiniteLogarithm.derivative (var 0) (var 1) (var 2))) ⋏
            ((sndT (sndT (FiniteLogarithm.program (var 0) (var 1) (var 2))) ≐
                FiniteExponential.denominator (var 1) (var 2)) ⋏
              (le one (var 1) ⟶ le one (FiniteExponential.denominator (var 1) (var 2)))))))) :=
  ⟨FiniteLogarithm.logarithmic_recurrences_closed,
   FiniteLogarithm.logarithmic_differential_closed,
   FiniteLogarithm.logarithmic_program_closed⟩

#print axioms bounded_of_distance_to_compact_rhp_log
#print axioms bounded_of_distance_to_half_disk_log
#print axioms bounded_of_distance_to_factorial_log_power
#print axioms rhp_compact_and_half_disk_coincidence
#print axioms rhp_named_regular_proper_and_rate
#print axioms rhp_rescale_and_splits
#print axioms rhp_relative_step_mercator_and_error
#print axioms local_log_increment_and_quadratic_rate
#print axioms positive_axis_signed_increment_pair
#print axioms mercator_euler_and_paid_tail
#print axioms finite_logarithm_closed_identities

end LeanProofs.IPRA.Analysis.RightHalfPlaneAndMercatorCertificates

-- ============================================================================
-- Section 2: `CorrectedGramData` integration (6 theorems)
-- ============================================================================

namespace LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData

open_ipra
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalMetric (distanceBounded)
open _root_.LeanProofs.IPRA.Analysis.MonicNormHeightAndRateBudgets
  (toGramRates toGramRates_positive)
open _root_.LeanProofs.IPRA.Analysis.RationalAddressScale (applyRows)
open _root_.LeanProofs.IPRA.Analysis.RationalGaussianEmbedding (embed)
open _root_.LeanProofs.IPRA.Analysis.RationalLogarithmRate (logBound)
open _root_.LeanProofs.IPRA.Analysis.RationalPrimeValuation (nonzero)
open _root_.LeanProofs.IPRA.Analysis.RightHalfPlaneAndMercatorCertificates
  (bounded_of_distance_to_compact_rhp_log bounded_of_distance_to_factorial_log_power
   bounded_of_distance_to_half_disk_log)
open _root_.LeanProofs.IPRA.Foundations.HeightBudgetsAndVolumeCancellation (HeightBudget)

variable {n : ℕ} {Δ : List (Fm PTm n)}

/-- 12. `CorrectedGramData` norms from compact right-half-plane logarithm proximity. -/
theorem direct_compactRhpLog_norms (a : CorrectedGramData n)
    (q_G q_Z r D : PTm n)
    (pG AG BG DG negG RG KG EG DeG : PTm n)
    (pZ AZ BZ DZ negZ RZ KZ EZ DeZ : PTm n)
    (b : HeightBudget n) (W A_col B_col C_col D_col s_rem : PTm n)
    (hm : Δ ⊢[PRAAx] le one a.degree) (hh : Δ ⊢[PRAAx] le one a.rowCount)
    (hr : Δ ⊢[PRAAx] le r a.columnCount) (hD : Δ ⊢[PRAAx] le one D)
    (sep : Δ ⊢[PRAAx] a.separable W)
    (tests : Δ ⊢[PRAAx] a.strictRateTests r A_col B_col C_col D_col s_rem
      (toGramRates b D (a.auxiliary r)))
    (hDeG : Δ ⊢[PRAAx] le one DeG)
    (hsG : Δ ⊢[PRAAx] GaussianLogGammaEulerResidualDomain.source AG BG DG negG RG)
    (hKG : Δ ⊢[PRAAx] le DG (KG * AG))
    (hdistG : Δ ⊢[PRAAx] distanceBounded (embed q_G)
      (ap2 GaussianRightHalfPlaneLogarithm.nameF pG
        (GaussianRightHalfPlaneLogarithm.data AG BG DG negG)) EG DeG)
    (hcrossG : Δ ⊢[PRAAx] le
      ((EG + DeG * GaussianRightHalfPlaneLogarithmCompactBound.radius RG KG) *
        (toGramRates b D (a.auxiliary r)).gammaDen)
      ((toGramRates b D (a.auxiliary r)).gammaNum * DeG))
    (hDeZ : Δ ⊢[PRAAx] le one DeZ)
    (hsZ : Δ ⊢[PRAAx] GaussianLogGammaEulerResidualDomain.source AZ BZ DZ negZ RZ)
    (hKZ : Δ ⊢[PRAAx] le DZ (KZ * AZ))
    (hdistZ : Δ ⊢[PRAAx] distanceBounded (embed q_Z)
      (ap2 GaussianRightHalfPlaneLogarithm.nameF pZ
        (GaussianRightHalfPlaneLogarithm.data AZ BZ DZ negZ)) EZ DeZ)
    (hcrossZ : Δ ⊢[PRAAx] le
      ((EZ + DeZ * GaussianRightHalfPlaneLogarithmCompactBound.radius RZ KZ) *
        (toGramRates b D (a.auxiliary r)).volumeDen)
      ((toGramRates b D (a.auxiliary r)).volumeNum * DeZ)) :
    Δ ⊢[PRAAx] (a.withConstantScalars q_G q_Z).norms r (toGramRates b D (a.auxiliary r)) := by
  have hpos := toGramRates_positive b D (a.auxiliary r) hD
  have hG_cap := bounded_of_distance_to_compact_rhp_log (embed q_G) pG AG BG DG negG RG KG EG DeG
    (toGramRates b D (a.auxiliary r)).gammaNum (toGramRates b D (a.auxiliary r)).gammaDen
    hDeG hpos.andE₂.andE₂.andE₁ hsG hKG hdistG hcrossG
  have hZ_cap := bounded_of_distance_to_compact_rhp_log (embed q_Z) pZ AZ BZ DZ negZ RZ KZ EZ DeZ
    (toGramRates b D (a.auxiliary r)).volumeNum (toGramRates b D (a.auxiliary r)).volumeDen
    hDeZ hpos.andE₂.andE₂.andE₂ hsZ hKZ hdistZ hcrossZ
  exact a.constScalars_norms_of_strict q_G q_Z r D b W A_col B_col C_col D_col s_rem
    hm hh hr hD sep tests hG_cap hZ_cap

/-- 13. Direct `logBound` from compact right-half-plane logarithm proximity. -/
theorem direct_compactRhpLog_log (a : CorrectedGramData n)
    (q_G q_Z r P D : PTm n)
    (pG AG BG DG negG RG KG EG DeG : PTm n)
    (pZ AZ BZ DZ negZ RZ KZ EZ DeZ : PTm n)
    (b : HeightBudget n) (W A_col B_col C_col D_col s_rem : PTm n)
    (hm : Δ ⊢[PRAAx] le one a.degree) (hh : Δ ⊢[PRAAx] le one a.rowCount)
    (hr : Δ ⊢[PRAAx] le r a.columnCount) (hD : Δ ⊢[PRAAx] le one D)
    (sep : Δ ⊢[PRAAx] a.separable W)
    (tests : Δ ⊢[PRAAx] a.strictRateTests r A_col B_col C_col D_col s_rem
      (toGramRates b D (a.auxiliary r)))
    (hD_rk : Δ ⊢[PRAAx] a.fullRankOf a.D)
    (hqG_nz : Δ ⊢[PRAAx] nonzero q_G) (hqZ_nz : Δ ⊢[PRAAx] nonzero q_Z)
    (hDeG : Δ ⊢[PRAAx] le one DeG)
    (hsG : Δ ⊢[PRAAx] GaussianLogGammaEulerResidualDomain.source AG BG DG negG RG)
    (hKG : Δ ⊢[PRAAx] le DG (KG * AG))
    (hdistG : Δ ⊢[PRAAx] distanceBounded (embed q_G)
      (ap2 GaussianRightHalfPlaneLogarithm.nameF pG
        (GaussianRightHalfPlaneLogarithm.data AG BG DG negG)) EG DeG)
    (hcrossG : Δ ⊢[PRAAx] le
      ((EG + DeG * GaussianRightHalfPlaneLogarithmCompactBound.radius RG KG) *
        (toGramRates b D (a.auxiliary r)).gammaDen)
      ((toGramRates b D (a.auxiliary r)).gammaNum * DeG))
    (hDeZ : Δ ⊢[PRAAx] le one DeZ)
    (hsZ : Δ ⊢[PRAAx] GaussianLogGammaEulerResidualDomain.source AZ BZ DZ negZ RZ)
    (hKZ : Δ ⊢[PRAAx] le DZ (KZ * AZ))
    (hdistZ : Δ ⊢[PRAAx] distanceBounded (embed q_Z)
      (ap2 GaussianRightHalfPlaneLogarithm.nameF pZ
        (GaussianRightHalfPlaneLogarithm.data AZ BZ DZ negZ)) EZ DeZ)
    (hcrossZ : Δ ⊢[PRAAx] le
      ((EZ + DeZ * GaussianRightHalfPlaneLogarithmCompactBound.radius RZ KZ) *
        (toGramRates b D (a.auxiliary r)).volumeDen)
      ((toGramRates b D (a.auxiliary r)).volumeNum * DeZ)) :
    Δ ⊢[PRAAx] logBound ((a.withConstantScalars q_G q_Z).q r) P D
      (ZT.ofNat (a.degree * P) * b.padded.arch (a.auxiliary r)) := by
  have hpos := toGramRates_positive b D (a.auxiliary r) hD
  have hG_cap := bounded_of_distance_to_compact_rhp_log (embed q_G) pG AG BG DG negG RG KG EG DeG
    (toGramRates b D (a.auxiliary r)).gammaNum (toGramRates b D (a.auxiliary r)).gammaDen
    hDeG hpos.andE₂.andE₂.andE₁ hsG hKG hdistG hcrossG
  have hZ_cap := bounded_of_distance_to_compact_rhp_log (embed q_Z) pZ AZ BZ DZ negZ RZ KZ EZ DeZ
    (toGramRates b D (a.auxiliary r)).volumeNum (toGramRates b D (a.auxiliary r)).volumeDen
    hDeZ hpos.andE₂.andE₂.andE₂ hsZ hKZ hdistZ hcrossZ
  exact a.constScalars_log_of_strict q_G q_Z r P D b W A_col B_col C_col D_col s_rem
    hm hh hr hD sep tests hqG_nz hqZ_nz hD_rk hG_cap hZ_cap

/-- 14. Direct `logBound` from near-one half-disk logarithm proximity. -/
theorem direct_halfDiskLog_log (a : CorrectedGramData n)
    (q_G q_Z r P D : PTm n)
    (pG AG BG DG negG RG EG DeG : PTm n)
    (pZ AZ BZ DZ negZ RZ EZ DeZ : PTm n)
    (b : HeightBudget n) (W A_col B_col C_col D_col s_rem : PTm n)
    (hm : Δ ⊢[PRAAx] le one a.degree) (hh : Δ ⊢[PRAAx] le one a.rowCount)
    (hr : Δ ⊢[PRAAx] le r a.columnCount) (hD : Δ ⊢[PRAAx] le one D)
    (sep : Δ ⊢[PRAAx] a.separable W)
    (tests : Δ ⊢[PRAAx] a.strictRateTests r A_col B_col C_col D_col s_rem
      (toGramRates b D (a.auxiliary r)))
    (hD_rk : Δ ⊢[PRAAx] a.fullRankOf a.D)
    (hqG_nz : Δ ⊢[PRAAx] nonzero q_G) (hqZ_nz : Δ ⊢[PRAAx] nonzero q_Z)
    (hDeG : Δ ⊢[PRAAx] le one DeG)
    (hsG : Δ ⊢[PRAAx] GaussianRightHalfPlaneLogarithmMercatorHalfDisk.source AG BG DG negG RG)
    (hpG : Δ ⊢[PRAAx] le (num 5) pG)
    (hdistG : Δ ⊢[PRAAx] distanceBounded (embed q_G)
      (ap2 GaussianRightHalfPlaneLogarithm.nameF pG
        (GaussianRightHalfPlaneLogarithm.data AG BG DG negG)) EG DeG)
    (hcrossG : Δ ⊢[PRAAx] le ((EG + two * DeG) * (toGramRates b D (a.auxiliary r)).gammaDen)
      ((toGramRates b D (a.auxiliary r)).gammaNum * DeG))
    (hDeZ : Δ ⊢[PRAAx] le one DeZ)
    (hsZ : Δ ⊢[PRAAx] GaussianRightHalfPlaneLogarithmMercatorHalfDisk.source AZ BZ DZ negZ RZ)
    (hpZ : Δ ⊢[PRAAx] le (num 5) pZ)
    (hdistZ : Δ ⊢[PRAAx] distanceBounded (embed q_Z)
      (ap2 GaussianRightHalfPlaneLogarithm.nameF pZ
        (GaussianRightHalfPlaneLogarithm.data AZ BZ DZ negZ)) EZ DeZ)
    (hcrossZ : Δ ⊢[PRAAx] le ((EZ + two * DeZ) * (toGramRates b D (a.auxiliary r)).volumeDen)
      ((toGramRates b D (a.auxiliary r)).volumeNum * DeZ)) :
    Δ ⊢[PRAAx] logBound ((a.withConstantScalars q_G q_Z).q r) P D
      (ZT.ofNat (a.degree * P) * b.padded.arch (a.auxiliary r)) := by
  have hpos := toGramRates_positive b D (a.auxiliary r) hD
  have hG_cap := bounded_of_distance_to_half_disk_log (embed q_G) pG AG BG DG negG RG EG DeG
    (toGramRates b D (a.auxiliary r)).gammaNum (toGramRates b D (a.auxiliary r)).gammaDen
    hDeG hpos.andE₂.andE₂.andE₁ hsG hpG hdistG hcrossG
  have hZ_cap := bounded_of_distance_to_half_disk_log (embed q_Z) pZ AZ BZ DZ negZ RZ EZ DeZ
    (toGramRates b D (a.auxiliary r)).volumeNum (toGramRates b D (a.auxiliary r)).volumeDen
    hDeZ hpos.andE₂.andE₂.andE₂ hsZ hpZ hdistZ hcrossZ
  exact a.constScalars_log_of_strict q_G q_Z r P D b W A_col B_col C_col D_col s_rem
    hm hh hr hD sep tests hqG_nz hqZ_nz hD_rk hG_cap hZ_cap

/-- 15. `CorrectedGramData` norms from factorial-majorized logarithm power proximity. -/
theorem direct_factorialLogPower_norms (a : CorrectedGramData n)
    (q_G q_Z r D : PTm n)
    (pG jG aG bG EG DeG : PTm n)
    (pZ jZ aZ bZ EZ DeZ : PTm n)
    (b : HeightBudget n) (W A_col B_col C_col D_col s_rem : PTm n)
    (hm : Δ ⊢[PRAAx] le one a.degree) (hh : Δ ⊢[PRAAx] le one a.rowCount)
    (hr : Δ ⊢[PRAAx] le r a.columnCount) (hD : Δ ⊢[PRAAx] le one D)
    (sep : Δ ⊢[PRAAx] a.separable W)
    (tests : Δ ⊢[PRAAx] a.strictRateTests r A_col B_col C_col D_col s_rem
      (toGramRates b D (a.auxiliary r)))
    (hDeG : Δ ⊢[PRAAx] le one DeG)
    (hsG : Δ ⊢[PRAAx] GaussianPositiveRationalLogarithm.source aG bG)
    (hbaG : Δ ⊢[PRAAx] le bG aG)
    (hdistG : Δ ⊢[PRAAx] distanceBounded (embed q_G)
      (GaussianUpperTimeLogarithmPower.rawPower pG jG aG bG) EG DeG)
    (hcrossG : Δ ⊢[PRAAx] le
      ((EG * GaussianLogarithmFactorialPowerBound.denominator pG bG +
        GaussianLogarithmFactorialPowerBound.numerator pG jG aG bG * DeG) *
        (toGramRates b D (a.auxiliary r)).gammaDen)
      ((toGramRates b D (a.auxiliary r)).gammaNum *
        (DeG * GaussianLogarithmFactorialPowerBound.denominator pG bG)))
    (hDeZ : Δ ⊢[PRAAx] le one DeZ)
    (hsZ : Δ ⊢[PRAAx] GaussianPositiveRationalLogarithm.source aZ bZ)
    (hbaZ : Δ ⊢[PRAAx] le bZ aZ)
    (hdistZ : Δ ⊢[PRAAx] distanceBounded (embed q_Z)
      (GaussianUpperTimeLogarithmPower.rawPower pZ jZ aZ bZ) EZ DeZ)
    (hcrossZ : Δ ⊢[PRAAx] le
      ((EZ * GaussianLogarithmFactorialPowerBound.denominator pZ bZ +
        GaussianLogarithmFactorialPowerBound.numerator pZ jZ aZ bZ * DeZ) *
        (toGramRates b D (a.auxiliary r)).volumeDen)
      ((toGramRates b D (a.auxiliary r)).volumeNum *
        (DeZ * GaussianLogarithmFactorialPowerBound.denominator pZ bZ))) :
    Δ ⊢[PRAAx] (a.withConstantScalars q_G q_Z).norms r (toGramRates b D (a.auxiliary r)) := by
  have hpos := toGramRates_positive b D (a.auxiliary r) hD
  have hG_cap := bounded_of_distance_to_factorial_log_power (embed q_G) pG jG aG bG EG DeG
    (toGramRates b D (a.auxiliary r)).gammaNum (toGramRates b D (a.auxiliary r)).gammaDen
    hDeG hpos.andE₂.andE₂.andE₁ hsG hbaG hdistG hcrossG
  have hZ_cap := bounded_of_distance_to_factorial_log_power (embed q_Z) pZ jZ aZ bZ EZ DeZ
    (toGramRates b D (a.auxiliary r)).volumeNum (toGramRates b D (a.auxiliary r)).volumeDen
    hDeZ hpos.andE₂.andE₂.andE₂ hsZ hbaZ hdistZ hcrossZ
  exact a.constScalars_norms_of_strict q_G q_Z r D b W A_col B_col C_col D_col s_rem
    hm hh hr hD sep tests hG_cap hZ_cap

/-- 16. Direct `logBound` from factorial-majorized logarithm power proximity. -/
theorem direct_factorialLogPower_log (a : CorrectedGramData n)
    (q_G q_Z r P D : PTm n)
    (pG jG aG bG EG DeG : PTm n)
    (pZ jZ aZ bZ EZ DeZ : PTm n)
    (b : HeightBudget n) (W A_col B_col C_col D_col s_rem : PTm n)
    (hm : Δ ⊢[PRAAx] le one a.degree) (hh : Δ ⊢[PRAAx] le one a.rowCount)
    (hr : Δ ⊢[PRAAx] le r a.columnCount) (hD : Δ ⊢[PRAAx] le one D)
    (sep : Δ ⊢[PRAAx] a.separable W)
    (tests : Δ ⊢[PRAAx] a.strictRateTests r A_col B_col C_col D_col s_rem
      (toGramRates b D (a.auxiliary r)))
    (hD_rk : Δ ⊢[PRAAx] a.fullRankOf a.D)
    (hqG_nz : Δ ⊢[PRAAx] nonzero q_G) (hqZ_nz : Δ ⊢[PRAAx] nonzero q_Z)
    (hDeG : Δ ⊢[PRAAx] le one DeG)
    (hsG : Δ ⊢[PRAAx] GaussianPositiveRationalLogarithm.source aG bG)
    (hbaG : Δ ⊢[PRAAx] le bG aG)
    (hdistG : Δ ⊢[PRAAx] distanceBounded (embed q_G)
      (GaussianUpperTimeLogarithmPower.rawPower pG jG aG bG) EG DeG)
    (hcrossG : Δ ⊢[PRAAx] le
      ((EG * GaussianLogarithmFactorialPowerBound.denominator pG bG +
        GaussianLogarithmFactorialPowerBound.numerator pG jG aG bG * DeG) *
        (toGramRates b D (a.auxiliary r)).gammaDen)
      ((toGramRates b D (a.auxiliary r)).gammaNum *
        (DeG * GaussianLogarithmFactorialPowerBound.denominator pG bG)))
    (hDeZ : Δ ⊢[PRAAx] le one DeZ)
    (hsZ : Δ ⊢[PRAAx] GaussianPositiveRationalLogarithm.source aZ bZ)
    (hbaZ : Δ ⊢[PRAAx] le bZ aZ)
    (hdistZ : Δ ⊢[PRAAx] distanceBounded (embed q_Z)
      (GaussianUpperTimeLogarithmPower.rawPower pZ jZ aZ bZ) EZ DeZ)
    (hcrossZ : Δ ⊢[PRAAx] le
      ((EZ * GaussianLogarithmFactorialPowerBound.denominator pZ bZ +
        GaussianLogarithmFactorialPowerBound.numerator pZ jZ aZ bZ * DeZ) *
        (toGramRates b D (a.auxiliary r)).volumeDen)
      ((toGramRates b D (a.auxiliary r)).volumeNum *
        (DeZ * GaussianLogarithmFactorialPowerBound.denominator pZ bZ))) :
    Δ ⊢[PRAAx] logBound ((a.withConstantScalars q_G q_Z).q r) P D
      (ZT.ofNat (a.degree * P) * b.padded.arch (a.auxiliary r)) := by
  have hpos := toGramRates_positive b D (a.auxiliary r) hD
  have hG_cap := bounded_of_distance_to_factorial_log_power (embed q_G) pG jG aG bG EG DeG
    (toGramRates b D (a.auxiliary r)).gammaNum (toGramRates b D (a.auxiliary r)).gammaDen
    hDeG hpos.andE₂.andE₂.andE₁ hsG hbaG hdistG hcrossG
  have hZ_cap := bounded_of_distance_to_factorial_log_power (embed q_Z) pZ jZ aZ bZ EZ DeZ
    (toGramRates b D (a.auxiliary r)).volumeNum (toGramRates b D (a.auxiliary r)).volumeDen
    hDeZ hpos.andE₂.andE₂.andE₂ hsZ hbaZ hdistZ hcrossZ
  exact a.constScalars_log_of_strict q_G q_Z r P D b W A_col B_col C_col D_col s_rem
    hm hh hr hD sep tests hqG_nz hqZ_nz hD_rk hG_cap hZ_cap

/-- 17. Direct `logBound` for scaled split-buffer tables from compact right-half-plane log proximity. -/
theorem compactRhpLogScaledSplit_log (a : CorrectedGramData n)
    (B_P B_Q G_aux m_G_aux : PTm n) (f_aux : ZT 2) (x N r_t d_out : PTm n)
    (q_G q_Z r P D : PTm n)
    (pG AG BG DG negG RG KG EG DeG : PTm n)
    (pZ AZ BZ DZ negZ RZ KZ EZ DeZ : PTm n)
    (b : HeightBudget n) (W A_col B_col C_col D_col s_rem : PTm n)
    (hm : Δ ⊢[PRAAx] le one a.degree) (hh : Δ ⊢[PRAAx] le one a.rowCount)
    (hr : Δ ⊢[PRAAx] le r a.columnCount) (hD : Δ ⊢[PRAAx] le one D)
    (sep : Δ ⊢[PRAAx] (a.withScaledSplitTables B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).separable W)
    (tests : Δ ⊢[PRAAx] (a.withScaledSplitTables B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).strictRateTests r
      A_col B_col C_col D_col s_rem
      (toGramRates b D ((a.withScaledSplitTables B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).auxiliary r)))
    (hD_rk : Δ ⊢[PRAAx] (a.withScaledSplitTables B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).fullRankOf
      (a.withScaledSplitTables B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).D)
    (hqG_nz : Δ ⊢[PRAAx] nonzero q_G) (hqZ_nz : Δ ⊢[PRAAx] nonzero q_Z)
    (hDeG : Δ ⊢[PRAAx] le one DeG)
    (hsG : Δ ⊢[PRAAx] GaussianLogGammaEulerResidualDomain.source AG BG DG negG RG)
    (hKG : Δ ⊢[PRAAx] le DG (KG * AG))
    (hdistG : Δ ⊢[PRAAx] distanceBounded (embed q_G)
      (ap2 GaussianRightHalfPlaneLogarithm.nameF pG
        (GaussianRightHalfPlaneLogarithm.data AG BG DG negG)) EG DeG)
    (hcrossG : Δ ⊢[PRAAx] le
      ((EG + DeG * GaussianRightHalfPlaneLogarithmCompactBound.radius RG KG) *
        (toGramRates b D ((a.withScaledSplitTables B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).auxiliary r)).gammaDen)
      ((toGramRates b D ((a.withScaledSplitTables B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).auxiliary r)).gammaNum * DeG))
    (hDeZ : Δ ⊢[PRAAx] le one DeZ)
    (hsZ : Δ ⊢[PRAAx] GaussianLogGammaEulerResidualDomain.source AZ BZ DZ negZ RZ)
    (hKZ : Δ ⊢[PRAAx] le DZ (KZ * AZ))
    (hdistZ : Δ ⊢[PRAAx] distanceBounded (embed q_Z)
      (ap2 GaussianRightHalfPlaneLogarithm.nameF pZ
        (GaussianRightHalfPlaneLogarithm.data AZ BZ DZ negZ)) EZ DeZ)
    (hcrossZ : Δ ⊢[PRAAx] le
      ((EZ + DeZ * GaussianRightHalfPlaneLogarithmCompactBound.radius RZ KZ) *
        (toGramRates b D ((a.withScaledSplitTables B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).auxiliary r)).volumeDen)
      ((toGramRates b D ((a.withScaledSplitTables B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).auxiliary r)).volumeNum * DeZ)) :
    let fm := a.withScaledSplitTables B_P B_Q G_aux m_G_aux f_aux x N r_t d_out
    Δ ⊢[PRAAx] logBound ((fm.withConstantScalars q_G q_Z).q r) P D
      (ZT.ofNat (fm.degree * P) * b.padded.arch (fm.auxiliary r)) :=
  (a.withScaledSplitTables B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).direct_compactRhpLog_log
    q_G q_Z r P D
    pG AG BG DG negG RG KG EG DeG
    pZ AZ BZ DZ negZ RZ KZ EZ DeZ
    b W A_col B_col C_col D_col s_rem
    hm hh hr hD sep tests hD_rk hqG_nz hqZ_nz
    hDeG hsG hKG hdistG hcrossG hDeZ hsZ hKZ hdistZ hcrossZ

#print axioms direct_compactRhpLog_norms
#print axioms direct_compactRhpLog_log
#print axioms direct_halfDiskLog_log
#print axioms direct_factorialLogPower_norms
#print axioms direct_factorialLogPower_log
#print axioms compactRhpLogScaledSplit_log

end LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData
