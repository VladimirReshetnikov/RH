import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderFiniteEulerMean
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderEulerMeanRows

/-! Read the quantitative comparison of the switched finite Euler mean
with the complete named mean, preserving the exact normalizers. -/

set_option autoImplicit false
set_option maxHeartbeats 760000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderFiniteEulerMeanCompare

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open GaussianCoefficientNameBounds (bounded_radius_mono_den)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator radius_bounded radius_multiply radius_numerator_norm radius_represents)
open GaussianNameArithmetic (sum_distance)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (sum_canonical)
open GaussianRationalFubini (column columnSumBody columnFirst column_first_succ column_first_canonical)
open GaussianRationalHorner (qmul qadd ofGaussian_canonical)
open GaussianRationalInvertibleNorm (qmul_roundtrip)
open GaussianRationalLowerBounds (lower lower_from_representation reciprocal_identity_of_lower)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (qone reciprocal)
open GaussianRationalRiemannRefinement (termsDistance)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr)
open GaussianRationalTravelScaling (inverse_radius)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open GeneratedExponentTables (count)
open PrimeRemainderDirectTwistedFubini (matrix normalized_character_first observedBody parameters)
open PrimeRemainderDirectTwistedPrefix (activeCutoff directProjection)
open PrimeRemainderEulerMeanRows (retainedRows finalTwist strictRightEulerMean)
open PrimeRemainderHarmonicBound (SmoothingData)
open PrimeRemainderObservedEntryFold (Observation)
open SignedGammaWindowSelection.Grid (scalarAt)
open StandardGaussianFiniteFolds (naturalPoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The original normalized finite projection uses the augmented table
length. Rescale it to the ordinary totient used by the analytic mean. -/
def totientProjection (data : Observation) (smoothing : SmoothingData) (x p : PTm n) : PTm n :=
  let q := scalarAt smoothing.modulus x
  qmul (radiusPoint (succ (count q)) (phi q)) (directProjection data smoothing x p)

private theorem rescale (C P Z : PTm n) (hC : Γ ⊢[PRAAx] le one C) (hP : Γ ⊢[PRAAx] le one P)
    (hZ : Γ ⊢[PRAAx] GaussianRationalHorner.canonical Z) :
    Γ ⊢[PRAAx] qmul (radiusPoint C P) (qmul (radiusPoint one C) Z) ≐ qmul (radiusPoint one P) Z := by
  let F := radiusPoint one P
  let A := radiusPoint C one
  let B := radiusPoint one C
  have factors : Γ ⊢[PRAAx] qmul F A ≐ radiusPoint C P :=
    (radius_multiply one P C one hP (le_refl one)).eqTrans
      (GaussianDominantPairAlgebra.radius_congr (one_mul _) (Common.mul_one_right _))
  have inv : Γ ⊢[PRAAx] qmul A B ≐ qone :=
    (qmul_commutative A B).eqTrans (inverse_radius C one hC (le_refl one))
  exact (qmul_congr factors.eqSymm (.eqRefl _)).eqTrans
    ((qmul_associative F A (qmul B Z)).eqTrans (qmul_congr (.eqRefl _) (qmul_roundtrip A B Z inv hZ)))

private theorem reciprocal_at (P : PTm n) (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] radiusPoint one P ≐ reciprocal (naturalPoint P) := by
  let V := naturalPoint P
  let F := radiusPoint one P
  have floor : Γ ⊢[PRAAx] lower V one one :=
    lower_from_representation V (radiusNumerator P) one one one (le_refl _) (le_refl _)
      (radius_represents P one (le_refl _))
      (le_congr (by ipra_ring) ((radius_numerator_norm P).eqSymm.eqTrans (by ipra_ring)) (Common.mul_le_mul hP hP))
  have inv : Γ ⊢[PRAAx] qmul V (reciprocal V) ≐ qone :=
    reciprocal_identity_of_lower V one one (le_refl _) (le_refl _) floor
  have unitF : Γ ⊢[PRAAx] qmul F V ≐ qone := inverse_radius P one hP (le_refl one)
  exact (((qmul_one_right F (ofGaussian_canonical _ _ hP)).eqSymm.eqTrans
    (qmul_congr (.eqRefl _) inv.eqSymm)).eqTrans (qmul_roundtrip F V (reciprocal V) unitF
      (GaussianRationalReciprocal.reciprocal_canonical V)))

/-- Fold the original retained columns and the final principal column
into the same totient-normalized mean as the named analytic expression. -/
theorem projection_against_named_mean (data : Observation) (smoothing : SmoothingData)
    (x p s b E A D : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    let q := scalarAt smoothing.modulus x
    let d := scalarAt smoothing.twist x
    let X := activeCutoff data x
    let m := matrix (observedBody data)
    let v := parameters q d p x
    (Γ ⊢[PRAAx] le one q) →
    (Γ ⊢[PRAAx] termsDistance (columnSumBody m) PrimeRemainderRealMeanRows.rowBody (count q) (pairT X v)
      (PrimeRemainderRealMeanRows.parameters s zero q d zero b one) A D) →
    (Γ ⊢[PRAAx] distanceBounded (column m (count q) X v) (qsub E (finalTwist s q d b one)) A D) →
    (Γ ⊢[PRAAx] distanceBounded (totientProjection data smoothing x p) (strictRightEulerMean s q d b one E)
      (succ (count q)*A) D) := by
  intro q d X m v hq first last
  let C := succ (count q)
  let P := phi q
  let Z := columnFirst m X C v
  let N := qadd (retainedRows s q d b one) (qsub E (finalTwist s q d b one))
  have hC : Γ ⊢[PRAAx] le one C := Common.one_le_succ _
  have hP : Γ ⊢[PRAAx] le one P := Common.one_le_of_pos
    (LeanProofs.IPRA.AnalyticNumberTheory.Order.phi_pos (Common.pos_of_one_le hq))
  have main := GaussianRationalRiemannRefinement.sum_distance _ _ (count q) _ _ A D hD first
  have joined : Γ ⊢[PRAAx] distanceBounded (qadd (columnFirst m X (count q) v) (column m (count q) X v)) N
      (count q*A+A) D := sum_distance _ _ _ _ _ _ _ hD main last
  have final : Γ ⊢[PRAAx] distanceBounded Z N (C*A) D :=
    distance_congr (column_first_succ m X (count q) v).eqSymm (.eqRefl _) (succ_mul (count q) A).eqSymm (.eqRefl _) joined
  have cap : Γ ⊢[PRAAx] bounded (radiusPoint one P) one one :=
    bounded_radius_mono_den (le_refl one) hP (radius_bounded one P hP)
  have scaled := distance_mul_left_one hD cap final
  have left : Γ ⊢[PRAAx] totientProjection data smoothing x p ≐ qmul (radiusPoint one P) Z :=
    (qmul_congr (.eqRefl _) (normalized_character_first data smoothing x p)).eqTrans
      (rescale C P Z hC hP (column_first_canonical m X C v))
  have right : Γ ⊢[PRAAx] qmul (radiusPoint one P) N ≐ strictRightEulerMean s q d b one E :=
    (qmul_commutative _ _).eqTrans (qmul_congr (.eqRefl _) (reciprocal_at P hP))
  exact distance_congr left.eqSymm right (one_mul _) (.eqRefl _) scaled

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderFiniteEulerMeanCompare
