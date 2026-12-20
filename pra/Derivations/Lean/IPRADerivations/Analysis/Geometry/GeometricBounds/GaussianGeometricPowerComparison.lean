import IPRADerivations.Analysis.Geometry.GeometricBounds.GaussianGeometricSlope
import IPRADerivations.Analysis.Geometry.GeometricBounds.GaussianRationalGeometricGap

/-! Compare powers of two rational bases by linearizing their scaled gaps. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.Analysis.GaussianGeometricPowerComparison

open_ipra
open GaussianDominantPairAlgebra (radiusPoint radius_bounded radius_power)
open GaussianRationalDistanceOrder
  (distance_congr distance_radius_mono_den distance_symmetric distance_triangle_same norm_from_distance_same)
open GaussianRationalFiniteGeometric (finite geometricSum)
open GaussianRationalFiniteSum (sum_canonical)
open GaussianRationalInvertibleNorm (qmul_roundtrip)
open GaussianRationalHorner (positive_product qmul)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (bound_congr power qone)
open GaussianRationalRoundedPower (distance_mul_left)
open GaussianRationalSyntheticDivision (qadd_sub_cancel qmul_congr qsub_congr)
open GaussianReciprocalHorner (qmul_associative)
open GaussianReconstructionRoots (difference_chain)
open GaussianRadiusBounds (unit_radius)
open GaussianRationalGeometricGap
  (coarseGap coarse_gap_distance radius_chain successor_coarse_gap successor_gap successor_near_one)
open GaussianGeometricSlope (geometric_sum_near_index)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The scaled gap of a power of the reference ratio approximates its exponent. -/
theorem growth_gap_against_exponent (S A : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] distanceBounded (coarseGap S (radiusPoint (pw S A) (pw (succ S) A)))
      (radiusPoint A one) (A*A) S := by
  let B := succ S
  let v := radiusPoint S B
  let C := radiusPoint B one
  have hB : Γ ⊢[PRAAx] le one B := Common.one_le_succ S
  have near := geometric_sum_near_index v A one B hB
    (unit_radius S B hB (le_succ_self S)) (successor_near_one S)
  have scaled : Γ ⊢[PRAAx] coarseGap S (power v A) ≐ geometricSum v A :=
    (qmul_congr (.eqRefl C) (finite v A).eqSymm).eqTrans
      (qmul_roundtrip C (qsub qone v) (geometricSum v A) (successor_coarse_gap S)
        (sum_canonical GaussianRationalFiniteGeometric.body A v))
  have atRatio : Γ ⊢[PRAAx] coarseGap S (power v A) ≐ coarseGap S (radiusPoint (pw S A) (pw B A)) :=
    qmul_congr (.eqRefl C) (qsub_congr (.eqRefl qone) (radius_power S B A hB))
  exact distance_congr (scaled.eqSymm.eqTrans atRatio) (.eqRefl _) (congrMul (.eqRefl A) (Common.mul_one_right A))
    (.eqRefl S) (distance_radius_mono_den hS (le_succ_self S) near)

/-- Linearize the gap of a finite power using the unit-disk input bound. -/
theorem power_gap_linear (z k E D : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hz : Γ ⊢[PRAAx] bounded z one one)
    (near : Γ ⊢[PRAAx] distanceBounded z qone E D) :
    Γ ⊢[PRAAx] distanceBounded (qsub qone (power z k))
      (qmul (qsub qone z) (radiusPoint k one)) (E*(k*(k*E))) (D*D) := by
  have hg := distance_symmetric z qone E D hD near
  have sum := geometric_sum_near_index z k E D hD hz near
  exact distance_congr (finite z k) (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (distance_mul_left hD hD hg sum)

/-- A first-order comparison of scaled gaps gives a second-order error for the powers. -/
theorem powered_node_against_coarse_power (S Q m U V E : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hQ : Γ ⊢[PRAAx] le one Q) (hV : Γ ⊢[PRAAx] le one V)
    (huv : Γ ⊢[PRAAx] le U V)
    (near : Γ ⊢[PRAAx] distanceBounded (coarseGap S (radiusPoint U V)) (radiusPoint m Q) E S) :
    let z := radiusPoint U V
    let w := radiusPoint S (succ S)
    let R := m+E
    Γ ⊢[PRAAx] distanceBounded (power z Q) (power w m)
      (R*(Q*(Q*R))+Q*E+m*m) (S*succ S) := by
  intro z w R
  let B := succ S
  let H := S*B
  let G := qsub qone z
  let C := radiusPoint B one
  let X := coarseGap S z
  let Y := radiusPoint m Q
  let A := radiusPoint Q B
  let T := radiusPoint m B
  let P := power z Q
  let W := power w m
  have hB : Γ ⊢[PRAAx] le one B := Common.one_le_succ S
  have hH : Γ ⊢[PRAAx] le one H := positive_product _ _ hS hB
  have hHB : Γ ⊢[PRAAx] le H (B*B) := mul_le_mul_right B (le_succ_self S)
  have hz := unit_radius U V hV huv
  have hw := unit_radius S B hB (le_succ_self S)
  have hY : Γ ⊢[PRAAx] bounded Y m one := GaussianCoefficientNameBounds.bounded_radius_mono_den
    (le_refl one) hQ (radius_bounded m Q hQ)
  have hX : Γ ⊢[PRAAx] bounded X R one :=
    bound_congr (.eqRefl _) (add_comm E m) (.eqRefl one)
      (norm_from_distance_same (le_refl one) (distance_radius_mono_den (le_refl one) hS near) hY)
  have first := distance_radius_mono_den hH hHB
    (power_gap_linear z Q R B hB hz (coarse_gap_distance S z R hX))
  have linear := distance_mul_left hB hS (radius_bounded Q B hB) near
  have linearLeft : Γ ⊢[PRAAx] qmul A X ≐ qmul G (radiusPoint Q one) := by
    have factor : Γ ⊢[PRAAx] qmul A C ≐ radiusPoint Q one :=
      radius_chain Q B one hB (le_refl one)
    exact (qmul_associative A C G).eqSymm.eqTrans ((qmul_congr factor (.eqRefl G)).eqTrans (qmul_commutative _ _))
  have linearRight : Γ ⊢[PRAAx] qmul A Y ≐ T :=
    (qmul_commutative A Y).eqTrans (radius_chain m Q B hQ hB)
  have second := distance_congr linearLeft linearRight (.eqRefl _) (mul_comm B S) linear
  have third := distance_radius_mono_den hH hHB
    (power_gap_linear w m one B hB hw (successor_near_one S))
  have last : Γ ⊢[PRAAx] qmul (qsub qone w) (radiusPoint m one) ≐ T :=
    (qmul_congr (successor_gap S) (.eqRefl _)).eqTrans
      ((qmul_commutative _ _).eqTrans (radius_chain m one B (le_refl one) hB))
  have third' := distance_congr (.eqRefl _) last (by ipra_ring : Γ ⊢[PRAAx] one*(m*(m*one)) ≐ m*m)
    (.eqRefl H) third
  have both := distance_triangle_same _ _ _ _ _ _ hH (distance_triangle_same _ _ _ _ _ _ hH first second)
    (distance_symmetric _ _ _ _ hH third')
  have cancel : Γ ⊢[PRAAx] qsub (qsub qone P) (qsub qone W) ≐ qsub W P :=
    (qsub_congr (difference_chain qone W P).eqSymm (.eqRefl _)).eqTrans
      (qadd_sub_cancel _ _ (GaussianRationalMetric.qsub_canonical _ _))
  exact distance_symmetric W P _ H hH (bound_congr cancel (.eqRefl _) (.eqRefl _) both)

end LeanProofs.IPRA.Analysis.GaussianGeometricPowerComparison
