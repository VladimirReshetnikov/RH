import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRadiusBounds
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianNaturalFraction
import IPRADerivations.Analysis.Geometry.GeometricBounds.GaussianRationalFiniteGeometric
import IPRADerivations.Analysis.Names.Arithmetic.GaussianNameReciprocal
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRadiusLowerBounds

/-! Complements of rational ratios and their scaled inverse gaps. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.Analysis.GaussianRationalGeometricGap

open_ipra
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded radius_congr radius_multiply)
open GaussianNameReciprocal (inverse_distance reciprocal_congr)
open GaussianNaturalFraction (radius_scale_left diagonal_point radius_rescale radius_reciprocal)
open GaussianRadiusBounds (one_minus_ratio radius_cross radius_sub_of_le)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric)
open GaussianRationalFiniteGeometric (finite geometricSum)
open GaussianRationalHorner (ofGaussian_canonical qadd qmul positive_product)
open GaussianRationalLowerBounds (lower lower_congr radius_lower_one reciprocal_radius)
open GaussianRationalInvertibleNorm (qmul_roundtrip)
open GaussianRationalMetric (bounded distanceBounded qsub qsub_canonical)
open GaussianRationalPowerAlgebra (commute_nested qmul_commutative)
open GaussianRationalReciprocal (bound_congr bounded_product_one_right power qone qone_bounded reciprocal)
open GaussianRationalRoundedPower (multiplication_difference distance_mul_left_one)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qsub_congr)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open GaussianReconstructionRoots (difference_chain)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Cancel the common factor in two consecutive ratios. -/
theorem radius_chain (A B C : PTm n) (hB : Γ ⊢[PRAAx] le one B) (hC : Γ ⊢[PRAAx] le one C) :
    Γ ⊢[PRAAx] qmul (radiusPoint A B) (radiusPoint B C) ≐ radiusPoint A C :=
  (radius_multiply A B B C hB hC).eqTrans
    ((radius_congr (.eqRefl _) (mul_comm B C)).eqTrans (radius_rescale A C B hC hB))

theorem successor_gap (S : PTm n) :
    Γ ⊢[PRAAx] qsub qone (radiusPoint S (succ S)) ≐ radiusPoint one (succ S) :=
  (one_minus_ratio S _ (Common.one_le_succ S) (le_succ_self S)).eqTrans
    (radius_congr (Common.monus_of_eq (succ_eq_add_one S)) (.eqRefl _))

theorem gap_inverse_bound (U V B : PTm n) (huv : Γ ⊢[PRAAx] lt U V)
    (gap : Γ ⊢[PRAAx] le V (B*monus V U)) :
    Γ ⊢[PRAAx] bounded (radiusPoint V (monus V U)) B one := by
  have hg := Common.one_le_monus_of_lt U V huv
  exact bounded_radius_mono _ _ _ _ _ hg (le_refl one)
    (le_congr (Common.mul_one_right V).eqSymm (.eqRefl _) gap) (radius_bounded V _ hg)

theorem gap_inverse_product (U V : PTm n) (hV : Γ ⊢[PRAAx] le one V) (huv : Γ ⊢[PRAAx] lt U V) :
    Γ ⊢[PRAAx] qmul (radiusPoint V (monus V U)) (qsub qone (radiusPoint U V)) ≐ qone :=
  (qmul_congr (.eqRefl _) (one_minus_ratio U V hV (le_of_lt huv))).eqTrans
    (radius_reciprocal _ V (Common.one_le_monus_of_lt U V huv) hV)

theorem inverse_times_ratio (U V : PTm n)
    (hV : Γ ⊢[PRAAx] le one V) (huv : Γ ⊢[PRAAx] lt U V) :
    let z := radiusPoint U V
    let W := radiusPoint V (monus V U)
    Γ ⊢[PRAAx] qmul z W ≐ qsub W qone := by
  intro z W
  let G := monus V U
  have hG := Common.one_le_monus_of_lt U V huv
  have diff : Γ ⊢[PRAAx] qsub W qone ≐ radiusPoint U G :=
    (qsub_congr (.eqRefl W) (diagonal_point G hG).eqSymm).eqTrans
      ((radius_sub_of_le V G G (Common.monus_le_self V U) hG).eqTrans
        (radius_congr (Common.monus_monus_of_le (le_of_lt huv)) (.eqRefl G)))
  exact (radius_chain U V G hV hG).eqTrans diff.eqSymm

def coarseGap (S z : PTm n) : PTm n := qmul (radiusPoint (succ S) one) (qsub qone z)

/-- The reference ratio has unit gap on its own scale. -/
theorem successor_coarse_gap (S : PTm n) :
    Γ ⊢[PRAAx] coarseGap S (radiusPoint S (succ S)) ≐ qone :=
  (qmul_congr (.eqRefl _) (successor_gap S)).eqTrans
    (radius_reciprocal one (succ S) (le_refl one) (Common.one_le_succ S))

/-- Undo the gap scaling while retaining the full successor denominator. -/
theorem coarse_gap_distance (S z R : PTm n)
    (hgap : Γ ⊢[PRAAx] bounded (coarseGap S z) R one) :
    Γ ⊢[PRAAx] distanceBounded z qone R (succ S) := by
  let B := succ S
  have hB : Γ ⊢[PRAAx] le one B := Common.one_le_succ S
  have cancel := qmul_roundtrip (radiusPoint one B) (radiusPoint B one) (qsub qone z)
    (radius_reciprocal B one hB (le_refl one)) (qsub_canonical _ _)
  exact distance_symmetric qone z R B hB
    (bound_congr cancel (one_mul R) (.eqRefl B)
      (bounded_product_one_right hB (radius_bounded one B hB) hgap))

theorem successor_near_one (S : PTm n) :
    Γ ⊢[PRAAx] distanceBounded (radiusPoint S (succ S)) qone one (succ S) :=
  coarse_gap_distance S _ one
    (bound_congr (successor_coarse_gap S).eqSymm (.eqRefl one) (.eqRefl one) qone_bounded)

theorem coarse_gap_radius (S U V : PTm n) (hV : Γ ⊢[PRAAx] le one V) (huv : Γ ⊢[PRAAx] le U V) :
    Γ ⊢[PRAAx] coarseGap S (radiusPoint U V) ≐ radiusPoint (succ S*monus V U) V :=
  (qmul_congr (.eqRefl _) (one_minus_ratio U V hV huv)).eqTrans
    (radius_scale_left (succ S) (monus V U) V hV)

theorem coarse_gap_product (S z g : PTm n) (hz : Γ ⊢[PRAAx] GaussianRationalHorner.canonical z) :
    Γ ⊢[PRAAx] coarseGap S (qmul z g) ≐ qadd (coarseGap S z) (qmul z (coarseGap S g)) := by
  let C := radiusPoint (succ S) one
  let gap := qsub qone g
  have diff : Γ ⊢[PRAAx] qsub z (qmul z g) ≐ qmul z gap :=
    (qsub_congr (qmul_one_right z hz).eqSymm (.eqRefl _)).eqTrans (multiplication_difference z qone g)
  have split : Γ ⊢[PRAAx] qsub qone (qmul z g) ≐ qadd (qsub qone z) (qmul z gap) :=
    (difference_chain qone z (qmul z g)).eqSymm.eqTrans (qadd_congr (.eqRefl _) diff)
  exact (qmul_congr (.eqRefl C) split).eqTrans ((qmul_add _ _ _).eqTrans
    (qadd_congr (.eqRefl _) (commute_nested C z gap)))

/-- Decompose the scaled gap of a power times the reference ratio. -/
theorem coarse_gap_factor (S u i : PTm n) :
    let v := radiusPoint S (succ S)
    let z := qmul v (power u i)
    Γ ⊢[PRAAx] coarseGap S z ≐ qadd qone
      (qmul (radiusPoint S one) (qmul (qsub qone u) (geometricSum u i))) := by
  intro v z
  let C := radiusPoint (succ S) one
  let w := power u i
  let X := qsub qone w
  have hA : Γ ⊢[PRAAx] le one (succ S) := Common.one_le_succ S
  have c : Γ ⊢[PRAAx] qmul C v ≐ radiusPoint S one :=
    (qmul_commutative C v).eqTrans (radius_chain S (succ S) one hA (le_refl one))
  exact (coarse_gap_product S v w (ofGaussian_canonical _ _ hA)).eqTrans
    (qadd_congr (successor_coarse_gap S) ((commute_nested v C X).eqTrans
      ((qmul_associative C v X).eqSymm.eqTrans (qmul_congr c (finite u i).eqSymm))))

/-- Approximating a scaled gap also controls its reciprocal after multiplication by A. -/
theorem inverse_mass_against_rate (A S U V b m E : PTm n)
    (hA : Γ ⊢[PRAAx] le one A) (hS : Γ ⊢[PRAAx] le one S)
    (hV : Γ ⊢[PRAAx] le one V) (hb : Γ ⊢[PRAAx] le one b) (hm : Γ ⊢[PRAAx] le one m)
    (huv : Γ ⊢[PRAAx] lt U V) (hGap : Γ ⊢[PRAAx] le V (succ S*monus V U))
    (hRate : Γ ⊢[PRAAx] le b (A*m))
    (near : Γ ⊢[PRAAx] distanceBounded (coarseGap S (radiusPoint U V)) (radiusPoint (A*m) b) E S) :
    Γ ⊢[PRAAx] distanceBounded (qmul (radiusPoint A (succ S)) (radiusPoint V (monus V U)))
      (radiusPoint b m) (A*E) S := by
  let G := monus V U
  let W := succ S*G
  let X := coarseGap S (radiusPoint U V)
  let Y := radiusPoint (A*m) b
  let Z := radiusPoint A one
  have hG : Γ ⊢[PRAAx] le one G := Common.one_le_monus_of_lt U V huv
  have hB : Γ ⊢[PRAAx] le one (succ S) := Common.one_le_succ S
  have hW : Γ ⊢[PRAAx] le one W := positive_product _ _ hB hG
  have hAM : Γ ⊢[PRAAx] le one (A*m) := positive_product _ _ hA hm
  have x : Γ ⊢[PRAAx] X ≐ radiusPoint W V := coarse_gap_radius S U V hV (le_of_lt huv)
  have loX : Γ ⊢[PRAAx] lower X one one :=
    lower_congr x.eqSymm (.eqRefl _) (.eqRefl _) (radius_lower_one hV hGap)
  have loY : Γ ⊢[PRAAx] lower Y one one := radius_lower_one hb hRate
  have reciprocalNear := inverse_distance X Y one E S (le_refl one) hS loX loY near
  have scaled := distance_mul_left_one hS (radius_bounded A one (le_refl one)) reciprocalNear
  have left : Γ ⊢[PRAAx] qmul Z (reciprocal X) ≐ qmul (radiusPoint A (succ S)) (radiusPoint V G) :=
    (qmul_congr (.eqRefl Z) ((reciprocal_congr x).eqTrans (reciprocal_radius hW hV))).eqTrans
      ((radius_scale_left A V W hW).eqTrans (radius_multiply A (succ S) V G hB hG).eqSymm)
  have right : Γ ⊢[PRAAx] qmul Z (reciprocal Y) ≐ radiusPoint b m :=
    (qmul_congr (.eqRefl Z) (reciprocal_radius hAM hb)).eqTrans
      ((radius_scale_left A b (A*m) hAM).eqTrans
        (radius_cross hAM hm (by ipra_ring)))
  exact distance_congr left right (by ipra_ring) (.eqRefl S) scaled

end LeanProofs.IPRA.Analysis.GaussianRationalGeometricGap
