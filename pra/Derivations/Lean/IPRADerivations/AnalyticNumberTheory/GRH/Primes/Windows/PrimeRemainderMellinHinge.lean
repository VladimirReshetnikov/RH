import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderMellinPowerSum
import IPRADerivations.Analysis.RationalArithmetic.Directions.GaussianRationalTravelScaling

/-! The two-power primitive for one actual truncated prime coefficient
and its agreement with the rational left-cell hinge. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderMellinHinge

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator radius_represents radius_multiply radius_congr radius_bounded)
open GaussianEulerDecayFactorBounds (fraction_is_radius_point)
open GaussianEulerPowerIncrement (point)
open GaussianGammaEulerHeadShift (shifted)
open GaussianNamedDifferenceQuotient (separated)
open GaussianPositiveRationalLogarithm (fraction)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_radius_mono)
open GaussianRationalHorner (qmul positive_product represents_congr)
open GaussianRationalMetric (qsub distanceBounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRoundedPower (multiplication_difference distance_mul_left)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open PrimeRemainderMellinPowerCell (panel power_shift_diagonal)
open PrimeRemainderMellinPowerSum (quadrature primitiveDiff cost dyadic_mellin_power)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def paired (u v m : PTm n) : PTm n := qsub (qmul (radiusPoint one m) u) v
def pairedPanels (p z B m a b N : PTm n) : PTm n :=
  paired (quadrature p (shifted z B) B a b N) (quadrature p z B a b N) m
def pairedPrimitive (p z B m a b N : PTm n) : PTm n :=
  paired (primitiveDiff p (shifted z B) B a b N) (primitiveDiff p z B a b N) m

private theorem reciprocal_unit (m : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] GaussianRationalMetric.bounded (radiusPoint one m) one one :=
  GaussianCoefficientNameBounds.bounded_radius_mono_den (le_refl _) hm (radius_bounded one m hm)

private theorem paired_distance (u v u' v' m A C D : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hD : Γ ⊢[PRAAx] le one D) (hu : Γ ⊢[PRAAx] distanceBounded u u' A D)
    (hv : Γ ⊢[PRAAx] distanceBounded v v' C D) :
    Γ ⊢[PRAAx] distanceBounded (paired u v m) (paired u' v' m) (A+C) D := by
  have first := GaussianRationalRoundedPower.multiply_distance_bound (radiusPoint one m) u u' A D hD
    (reciprocal_unit m hm) hu
  exact GaussianFastValueCut.distance_difference_same _ _ _ _ _ _ _ hD first hv

/-- The two integrated powers for a fixed positive cutoff term are
read at the same endpoints and estimated with the same mesh clock. -/
theorem dyadic_paired_primitive (p z R B T m a v N : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (sep : Γ ⊢[PRAAx] separated z B) (sep' : Γ ⊢[PRAAx] separated (shifted z B) B)
    (hc : Γ ⊢[PRAAx] GaussianEulerExponentCompactBounds.source (shifted z B) R B one)
    (hc' : Γ ⊢[PRAAx] GaussianEulerExponentCompactBounds.source (shifted (shifted z B) B) R B one)
    (hab : Γ ⊢[PRAAx] le (unit v) a) (ht : Γ ⊢[PRAAx] le (a+N) (T*unit v))
    (small : Γ ⊢[PRAAx] le (R+one) a) (clock : Γ ⊢[PRAAx] le (v+v) p) :
    Γ ⊢[PRAAx] distanceBounded (pairedPrimitive p z B m a (unit v) N) (pairedPanels p z B m a (unit v) N)
      (two*cost R B T) (unit v) :=
  distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (paired_distance _ _ _ _ m _ _ _ hm (unit_positive v)
      (dyadic_mellin_power p (shifted z B) R B T a v N sep' hc' hab ht small clock)
      (dyadic_mellin_power p z R B T a v N sep hc hab ht small clock))

/-- The difference of the two positive reciprocal fractions is the
same exact cleared hinge used by the original remainder numerator. -/
theorem active_hinge (m a b : PTm n) (hm : Γ ⊢[PRAAx] le one m) (ha : Γ ⊢[PRAAx] le one a)
    (live : Γ ⊢[PRAAx] le (b*m) a) :
    Γ ⊢[PRAAx] qsub (radiusPoint one m) (radiusPoint b a) ≐ radiusPoint (monus a (b*m)) (a*m) := by
  let c := radiusPoint one m
  let d := radiusPoint b a
  let D := a*m
  let e := monus a (b*m)
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ ha hm
  have cRep := GaussianRationalHorner.represents_rescale c (radiusNumerator one) m a (radius_represents one m hm)
  have cRep' := represents_congr (.eqRefl _) (GaussianRootAlgebra.equal_refl _) (mul_comm m a) cRep
  have dRep := GaussianRationalHorner.represents_rescale d (radiusNumerator b) a m (radius_represents b a ha)
  have raw := GaussianRationalMetric.qsub_represents c d _ _ D hD cRep' dRep
  have eq := eq_add_of_le live
  have oneNumerator : Γ ⊢[PRAAx] GaussianRootAlgebra.equal
      (GaussianRootAlgebra.sub (ComplexLogarithmRemainder.scale a (radiusNumerator one))
        (ComplexLogarithmRemainder.scale m (radiusNumerator b))) (radiusNumerator e) := by
    apply GaussianRootAlgebra.equal_of_values <;>
      simp only [radiusNumerator, GaussianRootAlgebra.re_sub, GaussianRootAlgebra.im_sub,
        GaussianRootAlgebra.re_scale, GaussianRootAlgebra.im_scale, ComplexLogarithmRemainder.eval_re_code,
        ComplexLogarithmRemainder.eval_im_code, ZT.toZ_ofNat] <;> ipra_simps
    · dsimp only [e]
      rw [natEq eq]
      ipra_simps
      ring
    · ring
  exact GaussianRationalHorner.canonical_unique _ _ _ _ (GaussianRationalMetric.qsub_canonical c d)
    (GaussianRationalHorner.ofGaussian_canonical _ _ hD) hD
    (represents_congr (.eqRefl _) oneNumerator (.eqRefl _) raw) (radius_represents e D hD)

def hingePanel (p z B m a b : PTm n) : PTm n :=
  qmul (radiusPoint (monus a (b*m)) (a*m*b)) (point p (shifted z B) B a b)

private theorem negative_power_observation (p z B a b T : PTm n)
    (h : Γ ⊢[PRAAx] GaussianEulerIntegrandName.source z B a b)
    (ht : Γ ⊢[PRAAx] le a (T*b)) :
    Γ ⊢[PRAAx] distanceBounded (point p z B a b)
      (qmul (radiusPoint b a) (point p (shifted z B) B a b)) (b*(two*(T+one))) (a*unit p) := by
  let U := unit p
  let Q := point p z B a b
  let P := point p (shifted z B) B a b
  let r := radiusPoint b a
  have hp := unit_positive (Γ := Γ) p
  have ha := h.andE₂.andE₁
  have hb := h.andE₂.andE₂
  have cross := power_shift_diagonal p z B a b T h ht
  have read : Γ ⊢[PRAAx] qmul r (qmul (fraction a b) Q) ≐ Q :=
    (qmul_associative _ _ _).eqSymm.eqTrans
      ((qmul_congr ((qmul_congr (.eqRefl _) (fraction_is_radius_point a b hb)).eqTrans
        (GaussianRationalTravelScaling.inverse_radius a b ha hb)) (.eqRefl _)).eqTrans
        ((qmul_commutative _ _).eqTrans
          (qmul_one_right Q (GaussianRadiusExponentialName.sample_canonical _ _ _ _))))
  have other := distance_mul_left ha hp (radius_bounded b a ha)
    (distance_symmetric P _ _ U hp cross)
  exact distance_congr read (.eqRefl _) (.eqRefl _) (.eqRefl _) other

/-- On an actual active panel the two powers differ from the original
cleared hinge only by the common observation-clock error. -/
theorem panel_against_hinge (p z B m a b T : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] GaussianEulerIntegrandName.source z B a b)
    (live : Γ ⊢[PRAAx] le (b*m) a) (ht : Γ ⊢[PRAAx] le a (T*b)) :
    Γ ⊢[PRAAx] distanceBounded (paired (panel p (shifted z B) B a b) (panel p z B a b) m)
      (hingePanel p z B m a b) (two*(T+one)) (a*unit p) := by
  let Q := point p (shifted z B) B a b
  let P := point p z B a b
  let c := radiusPoint one m
  let d := radiusPoint b a
  let w := radiusPoint one b
  let D := a*unit p
  have ha := h.andE₂.andE₁
  have hb := h.andE₂.andE₂
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ ha (unit_positive p)
  have neg := negative_power_observation p z B a b T h ht
  have scaled := distance_mul_left hb hD (radius_bounded one b hb) neg
  have refined : Γ ⊢[PRAAx] distanceBounded (qmul w P) (qmul w (qmul d Q)) (two*(T+one)) D :=
    distance_radius_mono _ _ _ _ _ _ (positive_product _ _ hb hD) hD
      (le_congr (by ipra_ring) (.eqRefl _) (le_refl _)) scaled
  let first := qmul c (qmul w Q)
  have refl := GaussianRationalPowerDifference.distance_refl_zero first D hD
  have diff := GaussianFastValueCut.distance_difference_same first (qmul w P) first (qmul w (qmul d Q))
    zero (two*(T+one)) D hD refl refined
  have comm : Γ ⊢[PRAAx] first ≐ qmul w (qmul c Q) :=
    (qmul_associative c w Q).eqSymm.eqTrans
      ((qmul_congr (qmul_commutative c w) (.eqRefl _)).eqTrans (qmul_associative w c Q))
  have inside : Γ ⊢[PRAAx] qsub (qmul w (qmul c Q)) (qmul w (qmul d Q)) ≐ qmul w (qmul (qsub c d) Q) :=
    (multiplication_difference w (qmul c Q) (qmul d Q)).eqTrans
    (qmul_congr (.eqRefl _) ((qsub_congr (qmul_commutative c Q) (qmul_commutative d Q)).eqTrans
      ((multiplication_difference Q c d).eqTrans (qmul_commutative Q (qsub c d)))))
  have fold : Γ ⊢[PRAAx] qsub first (qmul w (qmul d Q)) ≐ hingePanel p z B m a b :=
    (qsub_congr comm (.eqRefl _)).eqTrans (inside.eqTrans
      ((qmul_congr (.eqRefl _) (qmul_congr (active_hinge m a b hm ha live) (.eqRefl _))).eqTrans
        ((qmul_associative _ _ _).eqSymm.eqTrans (qmul_congr
          ((radius_multiply one b _ (a*m) hb (positive_product _ _ ha hm)).eqTrans
            (radius_congr (one_mul _) (mul_comm b (a*m)))) (.eqRefl _)))))
  exact distance_congr (.eqRefl _) fold (zero_add _) (.eqRefl _) diff

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderMellinHinge
