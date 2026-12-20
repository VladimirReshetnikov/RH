import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianNaturalFraction
import IPRADerivations.Analysis.Geometry.GeometricBounds.GaussianRationalGeometricGap
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderZerothChargeBounds

/-! The harmonic linear charge of the literal model contains the
proper rational node's inverse gap, with its exact endpoint correction. -/

set_option autoImplicit false
set_option maxHeartbeats 830000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalHarmonicCharge

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalGeometricGap (gap_inverse_bound inverse_times_ratio radius_chain)
open LeanProofs.IPRA.Analysis.Products (fact)
open CenteredGeometricPrimeMoment (harmonicSlope)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded radius_congr)
open GaussianNaturalFraction (radius_scale_left radius_add_same radius_reciprocal)
open GaussianNameArithmetic (sum_distance)
open GaussianNamedDifference (difference_distance)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_radius_mono_den)
open GaussianRationalHorner (ofGaussian_canonical positive_product qadd qmul qmul_canonical qzero)
open GaussianRationalInvertibleNorm (qmul_roundtrip)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (qone)
open GaussianRationalReconstruction (qsub_zero_right)
open GaussianRationalRoundedPower (distance_mul_left distance_mul_left_one multiplication_difference)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr)
open GaussianReciprocalHorner (qadd_zero_right qmul_one_right)
open GaussianReconstructionRoots (distance_zero_iff)
open PrimeRemainderZerothChargeBounds (harmonic_slope_payment)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem slope_against_mesh_gap (a S M L : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hM : Γ ⊢[PRAAx] le one M) (hL : Γ ⊢[PRAAx] le (M*succ S) L) :
    let A := pw a (num 3)
    let H := radiusPoint (harmonicSlope a S M L) (fact L)
    Γ ⊢[PRAAx] distanceBounded H (radiusPoint A (succ S)) (two*A) (S*succ S) := by
  intro A H
  let F := fact L
  let Z := harmonicSlope a S M L
  let B := succ S
  let P := radiusPoint (S*Z) F
  let Q := radiusPoint A one
  let C := radiusPoint B one
  let R := radiusPoint one B
  have hB : Γ ⊢[PRAAx] le one B := Common.one_le_succ S
  have hF : Γ ⊢[PRAAx] le one F := GammaEulerMesh.factorial_positive L
  have old := harmonic_slope_payment a S M L hS hM hL
  have pNear : Γ ⊢[PRAAx] distanceBounded P Q A S :=
    distance_radius_mono_den hS (le_succ_self S) old.andE₂
  have hNear : Γ ⊢[PRAAx] distanceBounded H qzero A S := (distance_zero_iff H A S hS).iffMpr old.andE₁
  have head := sum_distance P Q H qzero A A S hS pNear hNear
  have lhs : Γ ⊢[PRAAx] qadd P H ≐ qmul C H :=
    ((radius_add_same (S*Z) Z F hF).eqTrans (radius_congr (succ_mul S Z).eqSymm (.eqRefl F))).eqTrans
      (radius_scale_left B Z F hF).eqSymm
  have slope := distance_congr lhs (qadd_zero_right Q (ofGaussian_canonical _ _ (le_refl one)))
    (by ipra_ring : Γ ⊢[PRAAx] A+A ≐ two*A) (.eqRefl S) head
  have scaled := distance_mul_left hB hS (radius_bounded one B hB) slope
  have left : Γ ⊢[PRAAx] qmul R (qmul C H) ≐ H :=
    qmul_roundtrip R C H (radius_reciprocal B one hB (le_refl one)) (ofGaussian_canonical _ _ hF)
  have right : Γ ⊢[PRAAx] qmul R Q ≐ radiusPoint A B :=
    (qmul_commutative R Q).eqTrans (radius_chain A one B (le_refl one) hB)
  exact distance_congr left right (one_mul _) (mul_comm B S) scaled

/-- At a literal proper node, the asymptotic first geometric moment
multiplied by the original slope approaches the corresponding inverse mass. -/
theorem harmonic_infinite_against_inverse (a S M L U V : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hM : Γ ⊢[PRAAx] le one M) (hL : Γ ⊢[PRAAx] le (M*succ S) L)
    (hV : Γ ⊢[PRAAx] le one V) (huv : Γ ⊢[PRAAx] lt U V)
    (gap : Γ ⊢[PRAAx] le V (succ S*monus V U)) :
    let A := pw a (num 3)
    let z := radiusPoint U V
    let W := radiusPoint V (monus V U)
    let H := radiusPoint (harmonicSlope a S M L) (fact L)
    Γ ⊢[PRAAx] distanceBounded (qmul H (qmul z W)) (qmul (radiusPoint A (succ S)) W) (num 3*A) S := by
  intro A z W H
  let B := succ S
  let C := radiusPoint A B
  let P := qmul H W
  let Q := qmul C W
  have hB : Γ ⊢[PRAAx] le one B := Common.one_le_succ S
  have hF : Γ ⊢[PRAAx] le one (fact L) := GammaEulerMesh.factorial_positive L
  have WBound := gap_inverse_bound U V B huv gap
  have near := distance_mul_left_one (positive_product _ _ hS hB) WBound (slope_against_mesh_gap a S M L hS hM hL)
  have first : Γ ⊢[PRAAx] distanceBounded P Q (two*A) S :=
    distance_radius_mono _ _ _ _ _ _ (positive_product _ _ hS hB) hS
      (le_of_eq_add (d := zero) (by ipra_ring))
      (distance_congr (qmul_commutative W H) (qmul_commutative W C) (.eqRefl _) (.eqRefl _) near)
  have hn : Γ ⊢[PRAAx] distanceBounded H qzero A S := (distance_zero_iff H A S hS).iffMpr
    (harmonic_slope_payment a S M L hS hM hL).andE₁
  have obs := difference_distance P Q H qzero (two*A) A S hS first hn
  have lhs : Γ ⊢[PRAAx] qmul H (qmul z W) ≐ qsub P H :=
    (qmul_congr (.eqRefl H) (inverse_times_ratio U V hV huv)).eqTrans
      ((multiplication_difference H W qone).eqSymm.eqTrans
        (qsub_congr (.eqRefl P) (qmul_one_right H (ofGaussian_canonical _ _ hF))))
  exact distance_congr lhs.eqSymm (qsub_zero_right Q (qmul_canonical _ _)) (by ipra_ring) (.eqRefl S) obs

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalHarmonicCharge
