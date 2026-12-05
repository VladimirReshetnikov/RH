import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.SignedGammaRationalMeshBase
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.SignedGammaGeometricNormalization
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderZerothPoleComparison
import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianDeterminantSignTransport

/-! Compare the actual reciprocal exponential gap to the cubic rate
with an error controlled by the original coarse denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 980000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalRateGap

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open CenteredGeometricPrimeMoment (harmonicSlope harmonic_slope_bounds)
open GaussianDeterminantSignTransport (negative_involution)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded radius_congr radius_multiply)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianEulerIncompleteFactorialDenominator (radius_add_same radius_rescale)
open GaussianNameArithmetic (product_distance sum_distance)
open GaussianInverseBinomialRows (negative_product)
open GaussianNamedDifference (negative_distance)
open GaussianNameReciprocal (reciprocal_congr)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_radius_mono_den distance_triangle_same norm_from_distance_same)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianRationalFiniteGeometric (finite geometricSum)
open GaussianRationalHorner (ofGaussian_canonical positive_product qadd qmul)
open GaussianRationalMetric (bounded distanceBounded qnegative qsub)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalPolynomialExponential (scalarSum)
open GaussianRationalReciprocal (bound_congr power qone reciprocal)
open GaussianRationalRoundedPower (distance_mul_left_one multiplication_difference)
open GaussianRationalQuotientPerturbation (quotient)
open GaussianRationalSyntheticDivision (qadd_congr qadd_sub_cancel qmul_congr reverse_difference qsub_congr)
open GaussianRationalTravelScaling (diagonal_point inverse_radius)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open GaussianReconstructionRoots (difference_chain)
open PrimeRemainderZerothChargeBounds (harmonic_slope_payment)
open PrimeRemainderZerothPoleComparison (radius_reciprocal)
open SignedGammaExponentialRateStep (input multiplier multiplier_step)
open SignedGammaGeometricNormalization (geometric_sum_near_index)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Multiplying the numerator and fine denominator by the same
positive coarse scale preserves the literal multiplier. -/
theorem scaled_multiplier (Z F S Q K : PTm n) (hF : Γ ⊢[PRAAx] le one F)
    (hS : Γ ⊢[PRAAx] le one S) (hQ : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] multiplier (S*Z) F (S*Q) K ≐ multiplier Z F Q K := by
  have hInput : Γ ⊢[PRAAx] input (S*Z) F (S*Q) ≐ input Z F Q :=
    (radius_congr (mul_comm S Z) (by ipra_ring : Γ ⊢[PRAAx] F*(S*Q) ≐ F*Q*S)).eqTrans
      (radius_rescale Z (F*Q) S (positive_product _ _ hF hQ) hS)
  have row : Γ ⊢[PRAAx] scalarSum (input (S*Z) F (S*Q)) K ≐ scalarSum (input Z F Q) K := by
    ipra_congr (scalarSum (var 0) (var 1) : PTm 2) with [hInput,.eqRefl K]
      using [GaussianRationalPolynomialExponential.subst_scalarSum]
  exact reciprocal_congr row

/-- After scaling by both actual mesh denominators, the original rate
multiplier has first-order gap a³, with a single coarse error denominator. -/
theorem multiplier_gap_against_cube (a S Q M L K : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hQ : Γ ⊢[PRAAx] le one Q)
    (hM : Γ ⊢[PRAAx] le one M) (hL : Γ ⊢[PRAAx] le (M*succ S) L)
    (hK : Γ ⊢[PRAAx] le one K) (small : Γ ⊢[PRAAx] le (pw a (num 3)) (S*Q)) :
    let A := pw a (num 3)
    let u := multiplier (harmonicSlope a S M L) (fact L) Q K
    Γ ⊢[PRAAx] bounded u one one ⋏ distanceBounded u qone (two*A) (S*Q) ⋏
      distanceBounded (qmul (radiusPoint (S*Q) one) (qsub qone u)) (radiusPoint A one)
        (num 3*A*A+A) S := by
  intro A u
  let Z := harmonicSlope a S M L
  let F := fact L
  let D := S*Q
  let v := multiplier (S*Z) F D K
  let T := radiusPoint (S*Z) F
  let W := radiusPoint D one
  have hF : Γ ⊢[PRAAx] le one F := GammaEulerMesh.factorial_positive L
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ hS hQ
  have slope := (harmonic_slope_bounds a S M L hM hL).andE₂
  have obs : Γ ⊢[PRAAx] bounded v one one ⋏ distanceBounded v qone (two*A) D ⋏
      distanceBounded (quotient (qsub v qone) (radiusPoint one D)) (qnegative T) (num 3*A*A) D :=
    multiplier_step (S*Z) F D A K hF hD slope small hK
  have eq : Γ ⊢[PRAAx] v ≐ u := scaled_multiplier Z F S Q K hF hS hQ
  have inverse : Γ ⊢[PRAAx] reciprocal (radiusPoint one D) ≐ W :=
    radius_reciprocal one D (le_refl one) hD
  have left : Γ ⊢[PRAAx] qnegative (quotient (qsub v qone) (radiusPoint one D)) ≐ qmul W (qsub qone u) :=
    (negative_product (qsub v qone) (reciprocal (radiusPoint one D))).eqTrans
      ((qmul_congr (reverse_difference v qone).eqSymm inverse).eqTrans
        ((GaussianRationalPowerAlgebra.qmul_commutative _ _).eqTrans
          (qmul_congr (.eqRefl W) (GaussianRationalSyntheticDivision.qsub_congr (.eqRefl qone) eq))))
  have rate : Γ ⊢[PRAAx] distanceBounded (qmul W (qsub qone u)) T (num 3*A*A) D :=
    distance_congr left (negative_involution T (ofGaussian_canonical _ _ hF)) (.eqRefl _) (.eqRefl _)
      (negative_distance _ _ _ _ hD obs.andE₂.andE₂)
  have hSD : Γ ⊢[PRAAx] le S D :=
    le_congr (Common.mul_one_right S) (.eqRefl _) (mul_le_mul_left S hQ)
  have rate' : Γ ⊢[PRAAx] distanceBounded (qmul W (qsub qone u)) T (num 3*A*A) S :=
    distance_radius_mono _ _ _ _ _ _ hD hS (mul_le_mul_left _ hSD) rate
  have slopeNear : Γ ⊢[PRAAx] distanceBounded T (radiusPoint A one) A S :=
    distance_radius_mono _ _ _ _ _ _ (Common.one_le_succ S) hS (mul_le_mul_left _ (le_succ_self S))
      (harmonic_slope_payment a S M L hS hM hL).andE₂
  exact .andI (GaussianRationalReciprocal.bound_congr eq (.eqRefl _) (.eqRefl _) obs.andE₁)
    (.andI (distance_congr eq (.eqRefl _) (.eqRefl _) (.eqRefl _) obs.andE₂.andE₁)
      (distance_triangle_same _ _ _ _ _ _ hS rate' slopeNear))

def coarseGap (S z : PTm n) : PTm n := qmul (radiusPoint (succ S) one) (qsub qone z)

/-- Exact reduction of the scaled gap of the actual product base to
the centered rate multiplier. -/
theorem coarse_gap_factor (S u i : PTm n) :
    let v := radiusPoint S (succ S)
    let z := qmul v (power u i)
    Γ ⊢[PRAAx] coarseGap S z ≐ qadd qone
      (qmul (radiusPoint S one) (qmul (qsub qone u) (geometricSum u i))) := by
  intro v z
  let C := radiusPoint (succ S) one
  let w := power u i
  let B := qsub qone v
  let X := qsub qone w
  have hA : Γ ⊢[PRAAx] le one (succ S) := Common.one_le_succ S
  have sum : Γ ⊢[PRAAx] qadd v (radiusPoint one (succ S)) ≐ qone :=
    (radius_add_same S one (succ S) hA).eqTrans
      ((radius_congr (succ_eq_add_one S).eqSymm (.eqRefl _)).eqTrans (diagonal_point _ hA))
  have coarse : Γ ⊢[PRAAx] B ≐ radiusPoint one (succ S) :=
    (qsub_congr sum.eqSymm (.eqRefl v)).eqTrans (qadd_sub_cancel _ _ (ofGaussian_canonical _ _ hA))
  have split : Γ ⊢[PRAAx] qadd B (qmul v X) ≐ qsub qone z :=
    (qadd_congr (.eqRefl B) ((multiplication_difference v qone w).eqSymm.eqTrans
      (qsub_congr (qmul_one_right v (ofGaussian_canonical _ _ hA)) (.eqRefl z)))).eqTrans
        (difference_chain qone v z)
  have p : Γ ⊢[PRAAx] qmul C B ≐ qone :=
    (qmul_congr (.eqRefl C) coarse).eqTrans (inverse_radius one (succ S) (le_refl one) hA)
  have c : Γ ⊢[PRAAx] qmul C v ≐ radiusPoint S one :=
    ((radius_multiply (succ S) one S (succ S) (le_refl one) hA).eqTrans
      (radius_congr (mul_comm (succ S) S) (.eqRefl _))).eqTrans
        (radius_rescale S one (succ S) (le_refl one) hA)
  exact (qmul_congr (.eqRefl C) split.eqSymm).eqTrans ((qmul_add _ _ _).eqTrans
    (qadd_congr p ((qmul_associative C v X).eqSymm.eqTrans
      (qmul_congr c (finite u i).eqSymm))))

private def stepCost (A : PTm n) : PTm n := num 3*A*A+A

def nodeGapCost (A i : PTm n) : PTm n :=
  (i*(i*(two*A)))*(stepCost A+A)+i*stepCost A

/-- The exact literal node gap, divided by the coarse gap 1/(S+1),
approximates a³ times the actual displacement 1/a³+i/Q. -/
theorem node_gap_against_physical (a S Q M L K i : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hQ : Γ ⊢[PRAAx] le one Q)
    (hM : Γ ⊢[PRAAx] le one M) (hL : Γ ⊢[PRAAx] le (M*succ S) L)
    (hK : Γ ⊢[PRAAx] le one K) (small : Γ ⊢[PRAAx] le (pw a (num 3)) (S*Q)) :
    let A := pw a (num 3)
    let u := multiplier (harmonicSlope a S M L) (fact L) Q K
    let z := qmul (radiusPoint S (succ S)) (power u i)
    Γ ⊢[PRAAx] distanceBounded (coarseGap S z) (radiusPoint (Q+A*i) Q) (nodeGapCost A i) S := by
  intro A u z
  let D := S*Q
  let C := stepCost A
  let X := qmul (radiusPoint D one) (qsub qone u)
  let Y := radiusPoint A one
  let W := geometricSum u i
  let I := radiusPoint i one
  let R := radiusPoint one Q
  let B := i*(i*(two*A))
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ hS hQ
  have hSD : Γ ⊢[PRAAx] le S D :=
    le_congr (Common.mul_one_right S) (.eqRefl _) (mul_le_mul_left S hQ)
  have rates := multiplier_gap_against_cube a S Q M L K hS hQ hM hL hK small
  have step : Γ ⊢[PRAAx] distanceBounded X Y C S := rates.andE₂.andE₂
  have sum : Γ ⊢[PRAAx] distanceBounded W I B S :=
    distance_radius_mono_den hS hSD
      (geometric_sum_near_index u i (two*A) D hD rates.andE₁ rates.andE₂.andE₁)
  have stepUnit := distance_radius_mono_den (le_refl one) hS step
  have hX : Γ ⊢[PRAAx] bounded X (C+A) one :=
    norm_from_distance_same (le_refl one) stepUnit (radius_bounded A one (le_refl one))
  have hI : Γ ⊢[PRAAx] bounded I i one := radius_bounded i one (le_refl one)
  have hR : Γ ⊢[PRAAx] bounded R one one :=
    bounded_radius_mono _ _ _ _ _ hQ (le_refl one)
      (le_congr (one_mul one).eqSymm (one_mul Q).eqSymm hQ) (radius_bounded one Q hQ)
  have product := product_distance W I X Y B C S (C+A) i hS sum step hX hI
  have gain := distance_mul_left_one hS hR product
  have left : Γ ⊢[PRAAx] qmul R (qmul W X) ≐ qmul (radiusPoint S one) (qmul (qsub qone u) W) := by
    let T := radiusPoint D one
    let Z := qsub qone u
    have factor : Γ ⊢[PRAAx] qmul R T ≐ radiusPoint S one :=
      ((radius_multiply one Q D one hQ (le_refl one)).eqTrans
        (radius_congr (one_mul D) (mul_comm Q one))).eqTrans
          (radius_rescale S one Q (le_refl one) hQ)
    exact ((qmul_congr (.eqRefl R) ((qmul_commutative W X).eqTrans
      (qmul_associative T Z W))).eqTrans (qmul_associative R T (qmul Z W)).eqSymm).eqTrans
        (qmul_congr factor (.eqRefl _))
  have right : Γ ⊢[PRAAx] qmul R (qmul I Y) ≐ radiusPoint (A*i) Q :=
    (qmul_congr (.eqRefl R) ((radius_multiply i one A one (le_refl one) (le_refl one)).eqTrans
      (radius_congr (mul_comm i A) (one_mul one)))).eqTrans
        ((radius_multiply one Q (A*i) one hQ (le_refl one)).eqTrans
          (radius_congr (one_mul (A*i)) (Common.mul_one_right Q)))
  have near := distance_congr left right (one_mul (nodeGapCost A i)) (.eqRefl S) gain
  have total := sum_distance qone qone _ _ zero (nodeGapCost A i) S hS
    (distance_refl_zero qone S hS) near
  have target : Γ ⊢[PRAAx] qadd qone (radiusPoint (A*i) Q) ≐ radiusPoint (Q+A*i) Q :=
    (qadd_congr (diagonal_point Q hQ).eqSymm (.eqRefl _)).eqTrans (radius_add_same Q (A*i) Q hQ)
  exact distance_congr (coarse_gap_factor S u i).eqSymm target (zero_add _) (.eqRefl S) total

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalRateGap
