import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRationalChargeAlignment

/-! Compare integer powers of the literal variable base with the exact
coarse rational powers used by the original clipping search. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalEntryPowers

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded radius_congr radius_multiply)
open GaussianEulerIncompleteFactorialDenominator (radius_rescale)
open GaussianNamedDifference (difference_distance)
open GaussianRationalDistanceOrder
  (distance_congr distance_radius_mono_den distance_symmetric distance_triangle_same norm_from_distance_same)
open GaussianRationalFiniteGeometric (finite geometricSum)
open GaussianRationalHorner (canonical ofGaussian_canonical positive_product qadd qmul qzero)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalReciprocal (bounded_product bound_congr power power_canonical qone)
open GaussianRationalReconstruction (qsub_zero_right)
open GaussianRationalRoundedPower (distance_mul_left)
open GaussianRationalSyntheticDivision (qadd_congr qadd_sub_cancel qmul_congr qsub_congr qzero_canonical)
open GaussianRationalTravelScaling (inverse_radius)
open GaussianReciprocalHorner (qmul_associative)
open GaussianReconstructionRoots (difference_chain)
open PrimeRemainderRationalChargeMass (gap_readback)
open PrimeRemainderRationalRateGap (coarseGap)
open SignedGammaGeometricNormalization (geometric_sum_near_index)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem complement (x : PTm n) (hx : Γ ⊢[PRAAx] canonical x) : Γ ⊢[PRAAx] qsub qone (qsub qone x) ≐ x := by
  let g := qsub qone x
  have sum : Γ ⊢[PRAAx] qadd g x ≐ qone :=
    (qadd_congr (.eqRefl g) (qsub_zero_right x hx).eqSymm).eqTrans
      ((difference_chain qone x qzero).eqTrans
        (qsub_zero_right qone GaussianRationalSyntheticDivision.qone_canonical))
  exact (qsub_congr sum.eqSymm (.eqRefl g)).eqTrans (qadd_sub_cancel g x hx)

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

/-- Raising the variable literal node to the fine denominator only
changes the corresponding rational coarse power by a second-order coarse error. -/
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
  have hz : Γ ⊢[PRAAx] bounded z one one := bounded_radius_mono _ _ _ _ _ hV (le_refl one)
    (le_congr (Common.mul_one_right U).eqSymm (one_mul V).eqSymm huv) (radius_bounded U V hV)
  have hw : Γ ⊢[PRAAx] bounded w one one := bounded_radius_mono _ _ _ _ _ hB (le_refl one)
    (le_congr (Common.mul_one_right S).eqSymm (one_mul B).eqSymm (le_succ_self S)) (radius_bounded S B hB)
  have hY : Γ ⊢[PRAAx] bounded Y m one := GaussianCoefficientNameBounds.bounded_radius_mono_den
    (le_refl one) hQ (radius_bounded m Q hQ)
  have hX : Γ ⊢[PRAAx] bounded X R one :=
    bound_congr (.eqRefl _) (add_comm E m) (.eqRefl one)
      (norm_from_distance_same (le_refl one) (distance_radius_mono_den (le_refl one) hS near) hY)
  have cancel : Γ ⊢[PRAAx] qmul (radiusPoint one B) X ≐ G :=
    GaussianRationalInvertibleNorm.qmul_roundtrip _ _ G (inverse_radius B one hB (le_refl one))
      (GaussianRationalMetric.qsub_canonical _ _)
  have hG : Γ ⊢[PRAAx] distanceBounded qone z R B :=
    bound_congr cancel (one_mul R) (Common.mul_one_right B)
      (bounded_product _ _ _ _ _ _ hB (le_refl one) (radius_bounded one B hB) hX)
  have vgap : Γ ⊢[PRAAx] qsub qone w ≐ radiusPoint one B :=
    (gap_readback S B hB (le_succ_self S)).eqTrans
      (radius_congr (Common.monus_of_eq (succ_eq_add_one S)) (.eqRefl B))
  have hW : Γ ⊢[PRAAx] distanceBounded qone w one B :=
    bound_congr vgap.eqSymm (.eqRefl _) (.eqRefl _) (radius_bounded one B hB)
  have first := distance_radius_mono_den hH hHB
    (power_gap_linear z Q R B hB hz (distance_symmetric qone z R B hB hG))
  have linear := distance_mul_left hB hS (radius_bounded Q B hB) near
  have linearLeft : Γ ⊢[PRAAx] qmul A X ≐ qmul G (radiusPoint Q one) := by
    have factor : Γ ⊢[PRAAx] qmul A C ≐ radiusPoint Q one :=
      ((radius_multiply Q B B one hB (le_refl one)).eqTrans
        (radius_congr (.eqRefl _) ((Common.mul_one_right B).eqTrans (one_mul B).eqSymm))).eqTrans
          (radius_rescale Q one B (le_refl one) hB)
    exact (qmul_associative A C G).eqSymm.eqTrans ((qmul_congr factor (.eqRefl G)).eqTrans (qmul_commutative _ _))
  have linearRight : Γ ⊢[PRAAx] qmul A Y ≐ T :=
    ((radius_multiply Q B m Q hB hQ).eqTrans (radius_congr (mul_comm Q m) (.eqRefl _))).eqTrans
      (radius_rescale m B Q hB hQ)
  have second := distance_congr linearLeft linearRight (.eqRefl _) (mul_comm B S) linear
  have third := distance_radius_mono_den hH hHB
    (power_gap_linear w m one B hB hw (distance_symmetric qone w one B hB hW))
  have last : Γ ⊢[PRAAx] qmul (qsub qone w) (radiusPoint m one) ≐ T :=
    (qmul_congr vgap (.eqRefl _)).eqTrans ((radius_multiply one B m one hB (le_refl one)).eqTrans
      (radius_congr (one_mul m) (Common.mul_one_right B)))
  have third' := distance_congr (.eqRefl _) last (by ipra_ring : Γ ⊢[PRAAx] one*(m*(m*one)) ≐ m*m)
    (.eqRefl H) third
  have both := distance_triangle_same _ _ _ _ _ _ hH (distance_triangle_same _ _ _ _ _ _ hH first second)
    (distance_symmetric _ _ _ _ hH third')
  have transport := difference_distance qone qone (qsub qone P) (qsub qone W) zero
    (R*(Q*(Q*R))+Q*E+m*m) H hH (distance_refl_zero qone H hH) both
  exact distance_congr (complement P (power_canonical z Q)) (complement W (power_canonical w m))
    (zero_add _) (.eqRefl H) transport

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalEntryPowers
