import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderPositiveLaplaceDensity
import IPRADerivations.Analysis.Logarithm.PositiveAxis.GaussianPositiveRationalLogarithmProperness

/-! The nonnegative log coordinate of the dyadic prime-remainder
quadrature is the same finite harmonic sum used in its signed density. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderDyadicLaplaceLogNode

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicChebyshev (S_mono)
open LeanProofs.IPRA.Analysis.Products (fact)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator radius_represents)
open GaussianPositiveExponentialTermBound (actual_positive_fraction)
open GaussianPositiveRealArithmetic (positive)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric)
open GaussianRationalHorner (canonical_unique ofGaussian_canonical scalar_congr)
open GaussianRationalMetric (distanceBounded)
open PrimeRemainderDyadicCutoffBound (meshFactor)
open PrimeRemainderFractionalHarmonicLog (fractionalLog)
open RationalGaussianEmbedding (embed embed_canonical embed_from_representation)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def logPoint (a b m H : PTm n) : PTm n :=
  radiusPoint (fractionalLog a b m (fact H)) (fact H)

theorem log_positive (a b m H : PTm n) : Γ ⊢[PRAAx] positive (logPoint a b m H) :=
  actual_positive_fraction _ _ (GammaEulerMesh.factorial_positive H)

/-- Match the native positive log coordinate to the canonical
harmonic interval on the same prescribed factorial denominator. -/
theorem common_log_readback (a b m H : PTm n) (ha : Γ ⊢[PRAAx] le b a) :
    Γ ⊢[PRAAx] logPoint a b m H ≐ embed (RationalHarmonicInterval.common a b m H) := by
  let F := fact H
  let G := fractionalLog a b m F
  let L := S (m*a) F
  let K := S (m*b) F
  let z := RationalHarmonicInterval.common a b m H
  have left : Γ ⊢[PRAAx] S (a*m) F ≐ L := congrAp2 (sumF LeanProofs.IPRA.AnalyticNumberTheory.Harmonic.hB) (mul_comm _ _) (.eqRefl _)
  have right : Γ ⊢[PRAAx] S (b*m) F ≐ K := congrAp2 (sumF LeanProofs.IPRA.AnalyticNumberTheory.Harmonic.hB) (mul_comm _ _) (.eqRefl _)
  have ord : Γ ⊢[PRAAx] le K L := S_mono F (mul_le_mul_left m ha)
  have e : Γ ⊢[PRAAx] L ≐ K+G := (eq_add_of_le ord).eqTrans
    (congrAdd (.eqRefl _) (congrMonus left right).eqSymm)
  have native : Γ ⊢[PRAAx] ZT.eq (RationalHarmonicInterval.numerator a b m H) (ZT.ofNat G) := by
    have t := natEq e
    apply ZT.derive
    simp only [ZT.toZ_ofNat]
    simp only [RationalHarmonicInterval.numerator,ZT.toZ]
    change Groth.ι (Q.mk Γ L)-Groth.ι (Q.mk Γ K) = Groth.ι (Q.mk Γ G)
    simp only [Q.mk_add,map_add] at t
    linear_combination t
  have hF := GammaEulerMesh.factorial_positive (Γ := Γ) H
  have rep := scalar_congr (.eqRefl _) native (.eqRefl _) (RationalHarmonicInterval.common_value (Γ := Γ) a b m H)
  exact canonical_unique _ _ _ F (ofGaussian_canonical _ _ hF) (embed_canonical z) hF
    (radius_represents G F hF) (embed_from_representation z (ZT.ofNat G) F rep)

/-- The exact stored log node approaches the original named log with the
mesh clock spent on the dyadic denominator accounted for explicitly. -/
theorem log_against_name (a v p H : PTm n) (ha : Γ ⊢[PRAAx] le (unit v) a)
    (hH : Γ ⊢[PRAAx] le (RationalHarmonicInterval.horizon a (unit v) (meshFactor p v)) H) :
    Γ ⊢[PRAAx] distanceBounded (logPoint a (unit v) (meshFactor p v) H)
      (GaussianPositiveRationalLogarithm.sample (monus p v) a (unit v)) (num 8) (unit (monus p v)) := by
  let b := unit v
  let t := monus p v
  let m := meshFactor p v
  let z := logPoint a b m H
  let y := GaussianPositiveRationalLogarithm.sample t a b
  let S := embed (RationalHarmonicInterval.interval a b m)
  have read : Γ ⊢[PRAAx] z ≐ S := (common_log_readback a b m H ha).eqTrans
    (RationalGaussianEmbedding.embed_congr (RationalHarmonicInterval.at_common a b m H hH))
  have hb := unit_positive (Γ := Γ) v
  have error : Γ ⊢[PRAAx] distanceBounded y S (num 8) (unit t) :=
    GaussianPositiveRationalLogarithmProperness.sample_interval_error t a b (.andI (le_trans hb ha) hb)
  exact distance_symmetric _ _ _ _ (unit_positive t)
    (distance_congr (.eqRefl _) read.eqSymm (.eqRefl _) (.eqRefl _) error)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderDyadicLaplaceLogNode
