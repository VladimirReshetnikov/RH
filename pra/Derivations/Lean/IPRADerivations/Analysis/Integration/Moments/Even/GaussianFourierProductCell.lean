import IPRADerivations.Core.EvalTactics
import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierQuadraticIncrement
import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierPhaseIncrement

/-! The finite product step for the actual Gaussian times an imaginary
phase. It retains exactly the Gaussian derivative and the Fourier
phase derivative in the linear term of the rational cell. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianFourierProductCell

open_ipra
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianCyclicExponentialSamples (sampleBound exponential_bound)
open GaussianDominantPairAlgebra (radius_bounded)
open GaussianEulerDecayFactorBounds (fraction_is_radius_point)
open GaussianEulerDecayIncrement (decay_observation_uniform_bound)
open GaussianEulerIntegrandName (decayPoint)
open GaussianFourierMomentCommonGrid (weight)
open GaussianFourierPhaseIncrement (phase original_phase_linear_increment)
open GaussianFourierQuadraticIncrement (original_gaussian_linear_increment)
open GaussianGammaCanonicalExponent (constantF)
open GaussianNameArithmetic (product_distance)
open GaussianNameRingLaws (three)
open GaussianFourierPhasePoint (point point_bound)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianRationalDistanceOrder (distance_congr distance_radius_scale distance_radius_mono distance_triangle_same)
open GaussianRationalHorner (canonical qadd qmul positive_product ofGaussian_canonical)
open GaussianRationalMetric (bounded distanceBounded qnegative_canonical)
open GaussianRationalPowerAlgebra (qmul_commutative qmul_shuffle)
open GaussianRationalPowerDifference (bounded_sum_one)
open GaussianRationalReciprocal (bound_congr bounded_negative bounded_product bounded_product_one qone_bounded)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSumAlgebra (qadd_associative)
open GaussianRationalSyntheticDivision (qone qadd_congr qsub_congr qmul_congr qadd_sub_cancel qone_canonical)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianSignedNameExponentialOrder (constant_input)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def observation (negative : Bool) (p R k b A B c d : PTm n) : PTm n :=
  qmul (weight p A B c d) (phase negative p R (k*A) (b*B))

private theorem one_product (t : PTm n) (ht : Γ ⊢[PRAAx] canonical t) : Γ ⊢[PRAAx] qmul qone t ≐ t :=
  (qmul_commutative qone t).eqTrans (qmul_one_right t ht)

private theorem linear_product_remainder (g h : PTm n) (hg : Γ ⊢[PRAAx] canonical g)
    (hh : Γ ⊢[PRAAx] canonical h) :
    Γ ⊢[PRAAx] qmul (qadd qone g) (qadd qone h) ≐ qadd (qadd qone (qadd g h)) (qmul g h) := by
  let d := qadd qone h
  have right : Γ ⊢[PRAAx] qmul (qadd qone g) d ≐ qadd (qmul qone d) (qmul g d) :=
    (qmul_commutative _ _).eqTrans ((qmul_add d qone g).eqTrans
      (qadd_congr (qmul_commutative d qone) (qmul_commutative d g)))
  have first := (qmul_add qone qone h).eqTrans (qadd_congr (qmul_one_right qone qone_canonical) (one_product h hh))
  have second := (qmul_add g qone h).eqTrans (qadd_congr (qmul_one_right g hg) (.eqRefl _))
  exact right.eqTrans ((qadd_congr first second).eqTrans
    ((qadd_associative qone h (qadd g (qmul g h))).eqTrans
      ((qadd_congr (.eqRefl qone) ((qadd_associative h g (qmul g h)).eqSymm.eqTrans
        (qadd_congr (GaussianReciprocalHorner.qadd_commutative h g) (.eqRefl _)))).eqTrans
          (qadd_associative qone (qadd g h) (qmul g h)).eqSymm)))

private theorem derivative_product (W X g h CW CX L P D H : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hH : Γ ⊢[PRAAx] le one H)
    (hW : Γ ⊢[PRAAx] bounded W CW one) (hX : Γ ⊢[PRAAx] bounded X CX one)
    (hg : Γ ⊢[PRAAx] bounded g L D) (hh : Γ ⊢[PRAAx] bounded h P H)
    (cg : Γ ⊢[PRAAx] canonical g) (ch : Γ ⊢[PRAAx] canonical h) :
    Γ ⊢[PRAAx] distanceBounded (qmul (qmul W (qadd qone g)) (qmul X (qadd qone h)))
      (qmul (qmul W X) (qadd qone (qadd g h))) ((CW*CX)*(L*P)) (D*H) := by
  let u := qadd qone (qadd g h)
  have inc : Γ ⊢[PRAAx] distanceBounded (qmul (qadd qone g) (qadd qone h)) u (L*P) (D*H) := by
    have read := (qsub_congr (linear_product_remainder g h cg ch) (.eqRefl u)).eqTrans
      (qadd_sub_cancel u (qmul g h) (GaussianRationalHorner.qmul_canonical _ _))
    exact bound_congr read.eqSymm (.eqRefl _) (.eqRefl _) (bounded_product g h L D P H hD hH hg hh)
  exact distance_congr (qmul_shuffle W (qadd qone g) X (qadd qone h)).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (distance_mul_left_one (positive_product D H hD hH) (bounded_product_one hW hX) inc)

/-- Explicit finite first-order comparison for the original Gaussian
Fourier integrand on a positive cell. The leading term is the sum of the
real Gaussian drift and the imaginary phase drift. -/
theorem original_product_linear_increment (negative : Bool) (p R k b A E B c d M : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hb : Γ ⊢[PRAAx] le one b)
    (hA : Γ ⊢[PRAAx] le one A) (hE : Γ ⊢[PRAAx] le one E) (hB : Γ ⊢[PRAAx] le one B)
    (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d)
    (cap : Γ ⊢[PRAAx] le (two*A+E) M)
    (phaseCap : Γ ⊢[PRAAx] le (k*(A+E)) (R*(b*B)))
    (small : Γ ⊢[PRAAx] le (c*(E*(two*A+E))) (d*(B*B)))
    (phaseSmall : Γ ⊢[PRAAx] le (k*E) (b*B)) :
    let D := d*(B*B)
    let H := b*B
    let S := sampleBound R
    let L := two*c*A*E
    let P := k*E
    let U := unit p
    let G := (three*(c*M*(c*M))+three*c*D)*(E*E)*U+num 20*(D*D)
    let J := S*(P*P)*U+(num 6*S+num 9)*(H*H)
    Γ ⊢[PRAAx] distanceBounded (observation negative p R k b (A+E) B c d)
      (qmul (observation negative p R k b A B c d) (qadd qone (qadd (decayPoint L D) (point negative P H))))
      (G*(H*H)*S+num 6*(J*(D*D))+(three*S)*(L*P)*(D*H*U)) ((D*D)*(H*H)*U) := by
  intro D H S L P U G J
  let V := (D*D)*(H*H)*U
  let W := weight p A B c d
  let W' := weight p (A+E) B c d
  let X := phase negative p R (k*A) H
  let X' := phase negative p R (k*(A+E)) H
  let g := decayPoint L D
  let h := point negative P H
  have hD : Γ ⊢[PRAAx] le one D := by ipra_pos with [hd, hB] using [D]
  have hH : Γ ⊢[PRAAx] le one H := by ipra_pos with [hb, hB] using [H]
  have hU := unit_positive (Γ := Γ) p
  have dPos := positive_product (Γ := Γ) _ _ hD hD
  have hPos := positive_product (Γ := Γ) _ _ hH hH
  have hV := positive_product (Γ := Γ) _ _ (positive_product _ _ dPos hPos) hU
  have tPos : Γ ⊢[PRAAx] le one (c*(A*A)) := by ipra_pos with [hc, hA]
  have wb := decay_observation_uniform_bound (c*(A*A)) D p tPos hD
  have xInput := fun (a : PTm n) (ha : Γ ⊢[PRAAx] le a (R*H)) =>
    constant_input (point negative a H) R (point_bound negative a H R one hH (le_refl one)
      (le_congr (one_mul a).eqSymm (.eqRefl _) ha))
  have oldX : Γ ⊢[PRAAx] bounded X S one := exponential_bound constantF R _ p
    (xInput (k*A) (le_trans (mul_le_mul_left k (le_add_right A E)) phaseCap))
  have newX : Γ ⊢[PRAAx] bounded X' S one := exponential_bound constantF R _ p (xInput _ phaseCap)
  have gBound := bounded_negative _ _ _ hD
    (bound_congr (fraction_is_radius_point L D hD).eqSymm (.eqRefl _) (.eqRefl _) (radius_bounded L D hD))
  have hBound := point_bound negative P H P H hH hH
    (le_congr (mul_comm P H) (.eqRefl _) (le_refl (P*H)))
  have linSmall : Γ ⊢[PRAAx] le L D := le_trans
    (le_of_eq_add (d := c*(E*E)) (by dsimp only [L]; ipra_ring)) small
  have gUnit := bounded_radius_mono _ _ _ one one hD (le_refl one)
    (le_congr (Common.mul_one_right L).eqSymm (one_mul D).eqSymm linSmall) gBound
  have wLinear : Γ ⊢[PRAAx] bounded (qmul W (qadd qone g)) (num 6) one :=
    bound_congr (.eqRefl _) (by dsimp only [three]; ipra_ring) (.eqRefl _)
      (bounded_product_one wb (bounded_sum_one qone_bounded gUnit))
  have gaussian := original_gaussian_linear_increment p A E B c d M hA hE hB hc hd cap small
  have phaseNear := original_phase_linear_increment negative p R (k*A) P H hR hH
    (le_congr (by dsimp only [P]; ipra_ring) (.eqRefl _) phaseCap) phaseSmall
  have phaseNext : Γ ⊢[PRAAx] phase negative p R (k*A+P) H ≐ X' := by
    change Γ ⊢[PRAAx] phase negative p R (k*A+P) H ≐ phase negative p R (k*(A+E)) H
    ipra_congr (phase negative (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl p, .eqRefl R, (by dsimp only [P]; ipra_ring), .eqRefl H]
      using [phase, GaussianRadiusExponentialName.sample, GaussianRadiusExponentialName.subst_data, GaussianFourierPhasePoint.subst_point, subst_ap2]
  have phaseReady := distance_congr phaseNext (.eqRefl _) (.eqRefl _) (.eqRefl _) phaseNear
  have gaussScaled : Γ ⊢[PRAAx] distanceBounded W' (qmul W (qadd qone g)) (G*(H*H)) V :=
    distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (by simp only [V]; ipra_ring)
    (distance_radius_scale (positive_product _ _ dPos hU) hPos gaussian)
  have phaseScaled : Γ ⊢[PRAAx] distanceBounded X' (qmul X (qadd qone h)) (J*(D*D)) V :=
    distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (by simp only [V]; ipra_ring)
    (distance_radius_scale (positive_product _ _ hPos hU) dPos phaseReady)
  have near := product_distance W' (qmul W (qadd qone g)) X' (qmul X (qadd qone h)) _ _ V S (num 6) hV
    gaussScaled phaseScaled newX wLinear
  have drift := derivative_product W X g h three S L P D H hD hH wb oldX gBound hBound
    (qnegative_canonical _) (ofGaussian_canonical _ H hH)
  have driftScaled : Γ ⊢[PRAAx] distanceBounded (qmul (qmul W (qadd qone g)) (qmul X (qadd qone h)))
      (qmul (qmul W X) (qadd qone (qadd g h))) ((three*S)*(L*P)*(D*H*U)) V :=
    distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (by simp only [V]; ipra_ring)
    (distance_radius_scale (positive_product _ _ hD hH) (positive_product _ _ (positive_product _ _ hD hH) hU) drift)
  exact distance_triangle_same _ _ _ _ _ V hV near driftScaled

#print axioms original_product_linear_increment

end LeanProofs.IPRA.Analysis.GaussianFourierProductCell
