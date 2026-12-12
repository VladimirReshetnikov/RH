import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourMellinGrid
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourMellinLowerEndpoint

/-! The Lipschitz loss of the Mellin power is linear in the
logarithm of the cutoff. Apply the exponential estimate only to
the change in the exponent, at radius one. The original factor
stays bounded by two in the left half-plane. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourInitialPower

open_ipra
open LeanProofs.IPRA.Analysis
open ClosedFormsPowerNames (power_product)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianEulerIntegrandName (coefficient powerF powerData power_regular)
open GaussianEulerPowerIncrement (point)
open GaussianExponentialReference (unit_monotone recode_fixed)
open GaussianGammaCanonicalTailExponential (scalar_zero_point)
open GaussianGammaEulerHeadShift (shifted)
open GaussianNameArithmetic (multiply_at multiplyModulus)
open GaussianNameEquivalence (point_at_later cross_diagonal_at)
open GaussianRationalDistanceOrder
  (distance_congr distance_radius_mono distance_radius_mono_den distance_symmetric)
open GaussianRationalHorner (qmul qzero qmul_canonical)
open GaussianRationalL1 (rawDen rawGaussian raw_den_positive)
open GaussianRationalLinearProduct (add_sub_right)
open GaussianRationalMetric (bounded distanceBounded qsub qsub_canonical)
open GaussianRationalPolynomialExponential (scalarSum)
open GaussianRationalReciprocal (qone bounded_product_one_right)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticBounds (natCode)
open GaussianRationalUniformExponentialLipschitz (scalar_sum_lipschitz)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianReconstructionRoots (distance_zero_iff)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeNum nodeDen)
open RHContourMellinFactor (bounded_power exponent_read)
open RHContourMellinGrid (ready point_distance log_bound)
open RHContourMellinWindow (logNode)
open RationalArgmin (rationalLE)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def resolution (L m : PTm n) := num 6*(L+one)*unit m
ipra_subst resolution

theorem small_exponential (δ v R L m d : PTm n) (hR : Γ ⊢[PRAAx] le one R)
    (hd : Γ ⊢[PRAAx] le (resolution L m) R)
    (hδ : Γ ⊢[PRAAx] bounded δ two R) (hv : Γ ⊢[PRAAx] bounded v L one) :
    Γ ⊢[PRAAx] distanceBounded (scalarSum (qmul δ v) d) qone one (unit m) := by
  have hu := unit_positive (Γ := Γ) m
  have small := bounded_product_one_right hR hδ hv
  have near := (distance_zero_iff _ _ _ hR).iffMpr small
  have tiny : Γ ⊢[PRAAx] bounded (qmul δ v) one one :=
    bounded_radius_mono _ _ _ _ _ hR (le_refl _)
      (by ipra_le! with [hd,mul_le_mul_left (num 6*(L+one)) hu] using [resolution]) small
  have zero : Γ ⊢[PRAAx] bounded qzero one one := by ipra_bound_arith
  have e := scalar_sum_lipschitz _ _ _ _ _ d hR tiny zero near
  exact distance_congr (.eqRefl _) (scalar_zero_point d) (.eqRefl _) (.eqRefl _)
    (distance_radius_mono _ _ _ _ _ _ hR hu
      (by ipra_le! with [hd,Common.pw_one (Γ := Γ) (num 3)] using [resolution]) e)

variable (g : Grid)

theorem small_power (N i x d L m z B p δ R : PTm n)
    (grid : Γ ⊢[PRAAx] ready g N x d one L m) (hi : Γ ⊢[PRAAx] lt i N)
    (hB : Γ ⊢[PRAAx] le one B) (hp : Γ ⊢[PRAAx] le m p)
    (hR : Γ ⊢[PRAAx] le one R) (hd : Γ ⊢[PRAAx] le (resolution L m) R)
    (hδ : Γ ⊢[PRAAx] bounded δ two R) (he : Γ ⊢[PRAAx] coefficient z B ≐ δ) :
    Γ ⊢[PRAAx] distanceBounded (point p z B (nodeNum g i x) (nodeDen g x)) qone (num 6) (unit m) := by
  have hu := unit_positive (Γ := Γ) m
  have tiny : Γ ⊢[PRAAx] bounded δ one one :=
    bounded_radius_mono _ _ _ _ _ hR (le_refl _)
      (by ipra_le! with [hd,hu] using [resolution]) hδ
  have a := point_distance g N i x d one L m z B p δ grid hi hB hp tiny he
  have h := log_bound g i x L (le_trans
    (add_le_add_left _ (add_le_add_left _ (le_of_lt hi))) grid.andE₁)
  ipra_metric_chain [distance_symmetric _ _ _ _ hu a,small_exponential δ _ R L m d hR hd hδ h]

theorem compare (N i x d L m z B z' B' p R : PTm n)
    (grid : Γ ⊢[PRAAx] ready g N x d one L m) (hi : Γ ⊢[PRAAx] lt i N)
    (hB : Γ ⊢[PRAAx] le one B) (hp : Γ ⊢[PRAAx] le m p)
    (hR : Γ ⊢[PRAAx] le one R) (hd : Γ ⊢[PRAAx] le (resolution L m) R)
    (left : Γ ⊢[PRAAx] rationalLE (fstT (coefficient z B)) (natCode zero))
    (near : Γ ⊢[PRAAx] distanceBounded (coefficient z' B') (coefficient z B) two R) :
    Γ ⊢[PRAAx] distanceBounded (point p z B (nodeNum g i x) (nodeDen g x))
      (point p z' B' (nodeNum g i x) (nodeDen g x)) (num 16) (unit m) := by
  let a := nodeNum g i x
  let b := nodeDen g x
  let δ := qsub (coefficient z' B') (coefficient z B)
  let Z := shifted (rawGaussian δ) (rawDen δ)
  let c := coefficient Z (rawDen δ)
  let u := powerData z B a b
  let v := powerData Z (rawDen δ) a b
  let k := GaussianFastValueCut.exponent (multiplyModulus powerF powerF u v) p
  have hb : Γ ⊢[PRAAx] le one b := unit_positive _
  have hab : Γ ⊢[PRAAx] le b a := le_add_right _ _
  have hs : Γ ⊢[PRAAx] GaussianPositiveRationalLogarithm.source a b := .andI (le_trans hb hab) hb
  have he : Γ ⊢[PRAAx] c ≐ δ := exponent_read δ (qsub_canonical _ _)
  have add := (add_sub_right (Γ := Γ) (coefficient z B) (coefficient z' B') (qsub_canonical _ _)).eqSymm.eqTrans
    (GaussianRationalSyntheticDivision.qadd_congr (.eqRefl _) he.eqSymm)
  have h := cross_diagonal_at p (power_product _ _ _ a b hs add)
  have sampled := (multiply_at (Γ := Γ) powerF powerF u v p).eqTrans (recode_fixed _ (qmul_canonical _ _))
  have hpk : Γ ⊢[PRAAx] le p k := le_add_right _ _
  have hu := unit_positive (Γ := Γ) m
  have later := point_at_later powerF u p k (power_regular z B a b (.andI hB hs)) hpk
  have first := distance_radius_mono_den hu (unit_monotone hp)
    (distance_symmetric _ _ _ _ (unit_positive p) later)
  have close := small_power g N i x d L m Z (rawDen δ) k δ R grid hi (raw_den_positive _) (le_trans hp hpk)
    hR hd near he
  have mid := distance_congr (.eqRefl _) (qmul_one_right _ (GaussianRadiusExponentialName.sample_canonical _ _ _ _))
    (.eqRefl _) (.eqRefl _) (distance_mul_left_one hu (bounded_power k z B a b hB hb hab left) close)
  have last := distance_radius_mono_den hu (unit_monotone hp)
    (distance_congr sampled (.eqRefl _) (.eqRefl _) (.eqRefl _) h)
  ipra_metric_chain [first,distance_symmetric _ _ _ _ hu mid,last]

#print axioms small_exponential
#print axioms compare

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourInitialPower
