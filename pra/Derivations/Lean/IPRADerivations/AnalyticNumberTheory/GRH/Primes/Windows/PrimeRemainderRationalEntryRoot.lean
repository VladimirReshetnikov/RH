import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRationalEntryPowers
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderNegativeEntry
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawWeightPowerError

/-! Read actual variable-base powers at the original clipped prime
entry by comparison with the exact reciprocal-power sample. -/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalEntryRoot

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (bounded_radius_mono unit unit_positive)
open GaussianDominantPairAlgebra
  (radiusPoint radius_bounded radius_congr radius_multiply radius_power radiusNumerator)
open GaussianEulerIncompleteFactorialDenominator (radius_rescale)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric distance_triangle_same)
open GaussianPositiveRealArithmetic (positive positive_from_representation positive_multiply positive_power)
open GaussianNonnegativePowerDistance (inverse_unit_power_distance)
open GaussianRootAlgebra (equal_of_values re_scale im_scale re_one im_one)
open ComplexLogarithmRemainder (scale oneCode eval_re_code eval_im_code)
open ComplexQuarticVariation (weight)
open RawWeightPowerError (weight_power_error)
open GaussianRationalHorner (canonical_unique ofGaussian_canonical ofGaussian_represents positive_product qmul qmul_canonical represents_congr)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPowerAlgebra (power_composition power_product qmul_commutative)
open GaussianRationalPowerDifference (bounded_power_integer unit_disk_power_difference)
open GaussianRationalReciprocal (power powerF qone)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalTravelScaling (inverse_radius)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open PrimeRemainderGeometricHinge (crossing primeHinge)
open PrimeRemainderNegativeEntry (negativeFactor negative_factor_error)
open PrimeRemainderRationalEntryPowers (powered_node_against_coarse_power)
open PrimeRemainderRationalRateGap (coarseGap)
open SignedGammaWindowSelection (Grid)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem radius_unit (U V : PTm n) (hV : Γ ⊢[PRAAx] le one V) (huv : Γ ⊢[PRAAx] le U V) :
    Γ ⊢[PRAAx] bounded (radiusPoint U V) one one :=
  bounded_radius_mono _ _ _ _ _ hV (le_refl one)
    (le_congr (Common.mul_one_right U).eqSymm (one_mul V).eqSymm huv) (radius_bounded U V hV)

/-- At the original first occupied row, the coarse geometric cutoff
recovers the reciprocal of its integer prime-power argument. -/
theorem coarse_crossing_against_inverse (grid : Grid) (horizon p : PTm 1) (x : PTm n)
    (ha : Γ ⊢[PRAAx] le one (scalarAt grid.scale x))
    (hS : Γ ⊢[PRAAx] le one (scalarAt grid.denominator x)) (ht : Γ ⊢[PRAAx] le one (scalarAt p x))
    (active : Γ ⊢[PRAAx] lt (crossing (primeHinge grid horizon p) x) (scalarAt horizon x)) :
    let S := scalarAt grid.denominator x
    let A := pw (scalarAt grid.scale x) (num 3)
    let j := crossing (primeHinge grid horizon p) x
    let t := scalarAt p x
    Γ ⊢[PRAAx] distanceBounded (power (radiusPoint S (succ S)) (A*j)) (radiusPoint one t) A (succ S) := by
  intro S A j t
  let B := succ S
  let w := radiusPoint S B
  let U := pw (pw S A) j
  let V := pw (pw B A) j
  let T := radiusPoint t one
  let H := radiusPoint one t
  let J := power w (A*j)
  have hB : Γ ⊢[PRAAx] le one B := Common.one_le_succ S
  have hV : Γ ⊢[PRAAx] le one V := pw_one_le (pw_one_le hB A) j
  have hH : Γ ⊢[PRAAx] bounded H one one := radius_unit one t ht ht
  have read : Γ ⊢[PRAAx] J ≐ radiusPoint U V :=
    (radius_power S B (A*j) hB).eqTrans (radius_congr (pw_pow S A j).eqSymm (pw_pow B A j).eqSymm)
  have fractionRead : Γ ⊢[PRAAx] negativeFactor j S A t ≐ radiusPoint (t*U) V :=
    canonical_unique _ _ _ V (RationalGaussianEmbedding.embed_canonical _) (ofGaussian_canonical _ _ hV) hV
      (RationalGaussianEmbedding.embed_from_representation _ _ _
        (GaussianEuclideanDistanceName.fraction_represents (t*U) V hV))
      (GaussianDominantPairAlgebra.radius_represents (t*U) V hV)
  have readFactor : Γ ⊢[PRAAx] negativeFactor j S A t ≐ qmul T J :=
    fractionRead.eqTrans
      (((qmul_congr (.eqRefl T) read).eqTrans ((radius_multiply t one U V (le_refl one) hV).eqTrans
        (radius_congr (.eqRefl _) (one_mul V)))).eqSymm)
  have near : Γ ⊢[PRAAx] distanceBounded qone (qmul T J) A B :=
    distance_congr (.eqRefl _) readFactor (.eqRefl _) (.eqRefl _)
      (negative_factor_error grid horizon p x hS ha ht active)
  have scaled := distance_mul_left_one hB hH (distance_symmetric qone (qmul T J) A B hB near)
  have exactScale : Γ ⊢[PRAAx] qmul H (qmul T J) ≐ J :=
    GaussianRationalInvertibleNorm.qmul_roundtrip H T J (inverse_radius t one ht (le_refl one))
      (GaussianRationalReciprocal.power_canonical w (A*j))
  exact distance_congr exactScale (qmul_one_right H (ofGaussian_canonical _ _ ht)) (one_mul A) (.eqRefl B) scaled

/-- The powered literal entry agrees with the reciprocal power of the
actual integer argument. The coarse error is uniform on a horizon at most S*H. -/
theorem powered_entry_against_reciprocal (grid : Grid) (horizon p : PTm 1) (x Q m U V E H : PTm n)
    (ha : Γ ⊢[PRAAx] le one (scalarAt grid.scale x))
    (hS : Γ ⊢[PRAAx] le one (scalarAt grid.denominator x)) (ht : Γ ⊢[PRAAx] le one (scalarAt p x))
    (active : Γ ⊢[PRAAx] lt (crossing (primeHinge grid horizon p) x) (scalarAt horizon x))
    (hQ : Γ ⊢[PRAAx] le one Q) (hV : Γ ⊢[PRAAx] le one V) (huv : Γ ⊢[PRAAx] le U V)
    (hH : Γ ⊢[PRAAx] le (scalarAt horizon x) (scalarAt grid.denominator x*H))
    (near : Γ ⊢[PRAAx] distanceBounded (coarseGap (scalarAt grid.denominator x) (radiusPoint U V))
      (radiusPoint m Q) E (scalarAt grid.denominator x)) :
    let S := scalarAt grid.denominator x
    let A := pw (scalarAt grid.scale x) (num 3)
    let j := crossing (primeHinge grid horizon p) x
    let t := scalarAt p x
    let R := m+E
    let C := R*(Q*(Q*R))+Q*E+m*m
    Γ ⊢[PRAAx] distanceBounded (power (power (radiusPoint U V) j) (A*Q))
      (power (radiusPoint one t) m) (A*H*C+m*A) (succ S) := by
  intro S A j t R C
  let z := radiusPoint U V
  let w := radiusPoint S (succ S)
  let T := radiusPoint one t
  let B := succ S
  let D := S*B
  have hB : Γ ⊢[PRAAx] le one B := Common.one_le_succ S
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ hS hB
  have hz := radius_unit U V hV huv
  have hw := radius_unit S B hB (le_succ_self S)
  have hT := radius_unit one t ht ht
  have hPow (u k : PTm n) (hu : Γ ⊢[PRAAx] bounded u one one) :
      Γ ⊢[PRAAx] bounded (power u k) one one := by
    have e : Γ ⊢[PRAAx] pw one k ≐ one := LeanProofs.IPRA.AnalyticNumberTheory.Order.pw_one_base k
    exact GaussianRationalReciprocal.bound_congr (.eqRefl _) e (.eqRefl _)
      (bounded_power_integer u one k hu)
  have proxy := powered_node_against_coarse_power S Q m U V E hS hQ hV huv near
  have first := unit_disk_power_difference (power z Q) (power w m) C D (A*j) hD
    (hPow z Q hz) (hPow w m hw) proxy
  have x₀ : Γ ⊢[PRAAx] power (power z Q) (A*j) ≐ power (power z j) (A*Q) :=
    (power_composition z Q (A*j)).eqTrans ((congrAp2 powerF (by ipra_ring) (.eqRefl z)).eqTrans
      (power_composition z j (A*Q)).eqSymm)
  have y₀ : Γ ⊢[PRAAx] power (power w m) (A*j) ≐ power (power w (A*j)) m :=
    (power_composition w m (A*j)).eqTrans ((congrAp2 powerF (mul_comm _ _) (.eqRefl w)).eqTrans
      (power_composition w (A*j) m).eqSymm)
  have jBound : Γ ⊢[PRAAx] le j (S*H) := le_trans (le_of_lt active) hH
  have paid : Γ ⊢[PRAAx] le ((A*j*C)*B) ((A*H*C)*D) :=
    le_congr (by ipra_ring) (by dsimp only [D]; ipra_ring) (mul_le_mul_left (A*C*B) jBound)
  have fixed := distance_radius_mono _ _ _ _ _ _ hD hB paid
    (distance_congr x₀ y₀ (.eqRefl _) (.eqRefl _) first)
  have recip := coarse_crossing_against_inverse grid horizon p x ha hS ht active
  have second := unit_disk_power_difference (power w (A*j)) T A B m hB (hPow w (A*j) hw) hT recip
  exact distance_triangle_same _ _ _ _ _ _ hB fixed second

def sampledEntry (K b m t : PTm n) : PTm n := qmul (radiusPoint t one) (weight K (b+m) b t)

private theorem radius_nonnegative (U V : PTm n) (hV : Γ ⊢[PRAAx] le one V) :
    Γ ⊢[PRAAx] positive (radiusPoint U V) :=
  positive_from_representation _ U V (ofGaussian_canonical _ _ hV) hV
    (GaussianDominantPairAlgebra.radius_represents U V hV)

private theorem sampled_entry_nonnegative (K b m t : PTm n) : Γ ⊢[PRAAx] positive (sampledEntry K b m t) := by
  let A := b+m
  let D := unit K
  let W := rootWeight K A b t
  let U := weight K A b t
  have hD : Γ ⊢[PRAAx] le one D := unit_positive K
  have eq : Γ ⊢[PRAAx] GaussianRootAlgebra.equal (scale W oneCode) (radiusNumerator W) := by
    apply equal_of_values
    all_goals
      simp only [radiusNumerator,re_scale,im_scale,re_one,im_one,eval_re_code,eval_im_code,ZT.toZ_ofNat]
      try ipra_simps
      ring
  have hU : Γ ⊢[PRAAx] positive U :=
    positive_from_representation U W D (ofGaussian_canonical _ _ hD) hD
      (represents_congr (.eqRefl _) eq (.eqRefl _) (ofGaussian_represents _ _ hD))
  exact positive_multiply _ _ (radius_nonnegative t one (le_refl one)) hU

private theorem sampled_entry_power (K b m t : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (ht : Γ ⊢[PRAAx] le one t) :
    Γ ⊢[PRAAx] distanceBounded (power (sampledEntry K b m t) b)
      (power (radiusPoint one t) m) (pw t b*b) (unit K) := by
  let U := power (weight K (b+m) b t) b
  let Z := radiusPoint (pw t b) one
  let V := radiusPoint one (pw t (b+m))
  have hD : Γ ⊢[PRAAx] le one (unit K) := unit_positive K
  have hB : Γ ⊢[PRAAx] le one (pw t b) := pw_one_le ht b
  have hM : Γ ⊢[PRAAx] le one (pw t m) := pw_one_le ht m
  have hA : Γ ⊢[PRAAx] le one (pw t (b+m)) := pw_one_le ht (b+m)
  have near : Γ ⊢[PRAAx] distanceBounded U V b (unit K) := weight_power_error K (b+m) b t hb ht
  have scaled := distance_mul_left_one hD (radius_bounded (pw t b) one (le_refl one)) near
  have left : Γ ⊢[PRAAx] power (sampledEntry K b m t) b ≐ qmul Z U :=
    (power_product (radiusPoint t one) (weight K (b+m) b t) b).eqTrans
      (qmul_congr ((radius_power t one b (le_refl one)).eqTrans
        (radius_congr (.eqRefl _) (LeanProofs.IPRA.AnalyticNumberTheory.Order.pw_one_base b))) (.eqRefl U))
  have right : Γ ⊢[PRAAx] qmul Z V ≐ power (radiusPoint one t) m :=
    (radius_multiply (pw t b) one one (pw t (b+m)) (le_refl one) hA).eqTrans
      ((radius_congr ((Common.mul_one_right _).eqTrans (one_mul _).eqSymm)
        ((one_mul _).eqTrans ((pw_add t b m).eqTrans (mul_comm _ _)))).eqTrans
          ((radius_rescale one (pw t m) (pw t b) hM hB).eqTrans
            ((radius_power one t m ht).eqTrans (radius_congr
              (LeanProofs.IPRA.AnalyticNumberTheory.Order.pw_one_base m) (.eqRefl _))).eqSymm))
  exact distance_congr left.eqSymm right (.eqRefl _) (.eqRefl _) scaled

/-- The exact first occupied variable-base entry approaches its literal
scaled root weight at a requested dyadic precision, with independent mesh and root payments. -/
theorem entry_against_sampled_weight (grid : Grid) (horizon p : PTm 1) (x Q m U V E H K r : PTm n)
    (ha : Γ ⊢[PRAAx] le one (scalarAt grid.scale x))
    (hS : Γ ⊢[PRAAx] le one (scalarAt grid.denominator x)) (ht : Γ ⊢[PRAAx] le one (scalarAt p x))
    (active : Γ ⊢[PRAAx] lt (crossing (primeHinge grid horizon p) x) (scalarAt horizon x))
    (hQ : Γ ⊢[PRAAx] le one Q) (hV : Γ ⊢[PRAAx] le one V) (huv : Γ ⊢[PRAAx] le U V)
    (hH : Γ ⊢[PRAAx] le (scalarAt horizon x) (scalarAt grid.denominator x*H))
    (near : Γ ⊢[PRAAx] distanceBounded (coarseGap (scalarAt grid.denominator x) (radiusPoint U V))
      (radiusPoint m Q) E (scalarAt grid.denominator x)) :
    let S := scalarAt grid.denominator x
    let A := pw (scalarAt grid.scale x) (num 3)
    let j := crossing (primeHinge grid horizon p) x
    let t := scalarAt p x
    let R := m+E
    let C := R*(Q*(Q*R))+Q*E+m*m
    let b := A*Q
    let D := two*pw (unit r) b
    (Γ ⊢[PRAAx] le ((A*H*C+m*A)*D) (succ S)) →
    (Γ ⊢[PRAAx] le ((pw t b*b)*D) (unit K)) →
    (Γ ⊢[PRAAx] distanceBounded (power (radiusPoint U V) j) (sampledEntry K b m t) one (unit r)) := by
  intro S A j t R C b D payMesh payRoot
  let X := power (radiusPoint U V) j
  let Y := sampledEntry K b m t
  let F := power (radiusPoint one t) m
  let B := pw (unit r) b
  have hb : Γ ⊢[PRAAx] le one b := positive_product _ _ (pw_one_le ha (num 3)) hQ
  have hB : Γ ⊢[PRAAx] le one B := pw_one_le (unit_positive r) b
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ Common.one_le_two hB
  have firstRaw := powered_entry_against_reciprocal grid horizon p x Q m U V E H ha hS ht active hQ hV huv hH near
  have secondRaw := sampled_entry_power K b m t hb ht
  have first : Γ ⊢[PRAAx] distanceBounded (power X b) F one D :=
    distance_radius_mono _ _ _ _ _ _ (Common.one_le_succ S) hD
      (le_congr (.eqRefl _) (one_mul _).eqSymm payMesh) firstRaw
  have second : Γ ⊢[PRAAx] distanceBounded F (power Y b) one D :=
    distance_symmetric _ _ _ _ hD (distance_radius_mono _ _ _ _ _ _ (unit_positive K) hD
      (le_congr (.eqRefl _) (one_mul _).eqSymm payRoot) secondRaw)
  have all := distance_triangle_same _ _ _ _ _ _ hD first second
  have hPow : Γ ⊢[PRAAx] distanceBounded (power X b) (power Y b) one B :=
    distance_radius_mono _ _ _ _ _ _ hD hB (le_of_eq_add (d := zero) (by dsimp only [D,B]; ipra_ring)) all
  exact inverse_unit_power_distance X Y b (unit r) (GaussianRationalReciprocal.power_canonical _ _)
    (qmul_canonical _ _) (positive_power _ j (radius_nonnegative U V hV))
    (sampled_entry_nonnegative K b m t) hb (unit_positive r) hPow

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalEntryRoot
