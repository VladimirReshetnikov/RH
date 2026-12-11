import IPRADerivations.Core.EvalTactics
import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierCandidateCell
import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierRealFrequencyDrift

/-! The comparison function for the Fourier mass is the original
Gaussian with reciprocal quadratic coefficient, multiplied by a single
fixed observation of the mass at frequency zero. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianFourierGaussianRecurrence

open_ipra
open GaussianApproximateInverseDistance (multiply_distance)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianCompactRiemannName (fraction_congr)
open GaussianCompactRiemannSplit (fraction_cancel)
open GaussianEulerIntegrandName (decayPoint subst_decayPoint)
open GaussianFourierCandidateCell (nonnegative_gaussian_linear_increment zero_weight)
open GaussianFourierMomentCommonGrid (weight subst_weight)
open GaussianPositiveRationalLogarithm (fraction)
open GaussianFourierRealFrequencyDrift (multiplier_unit)
open GaussianNameRingLaws (three)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (canonical positive_product qadd qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalSyntheticDivision (qadd_congr qone qmul_congr)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open MetricTactics (qnegative_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def gaussian (p k b c d Z : PTm n) : PTm n := qmul Z (weight p k b d (num 4*c))
def multiplier (k e b c d : PTm n) : PTm n := qadd qone (decayPoint (d*e*k) ((two*c)*(b*b)))

ipra_subst gaussian [subst_weight, PTm.subst_num]
ipra_subst multiplier [subst_decayPoint, GaussianRationalSyntheticDivision.subst_qone, two, one, PTm.subst_succ, PTm.subst_zero]

theorem gaussian_zero (p b c d Z : PTm n) (hb : Γ ⊢[PRAAx] le one b) (hc : Γ ⊢[PRAAx] le one c)
    (hz : Γ ⊢[PRAAx] canonical Z) : Γ ⊢[PRAAx] gaussian p zero b c d Z ≐ Z :=
  (qmul_congr (.eqRefl Z) (zero_weight p b d (num 4*c) hb
    (positive_product _ _ (show Γ ⊢[PRAAx] le one (num 4 : PTm n) by ipra_le 3) hc))).eqTrans (qmul_one_right _ hz)

theorem multiplier_bound (k e b c d : PTm n) (hb : Γ ⊢[PRAAx] le one b) (hc : Γ ⊢[PRAAx] le one c)
    (contract : Γ ⊢[PRAAx] le (d*e*k) ((two*c)*(b*b))) : Γ ⊢[PRAAx] bounded (multiplier k e b c d) one one :=
  multiplier_unit _ _ (positive_product _ _ (positive_product _ _ Common.one_le_two hc)
    (positive_product _ _ hb hb)) contract

set_option maxHeartbeats 400000 in
/-- A sampled comparison Gaussian satisfies the same linear step as
one actual Fourier frequency cell, including the initial cell. -/
theorem gaussian_recurrence (p k e b c d M Z L : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hb : Γ ⊢[PRAAx] le one b)
    (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d)
    (cap : Γ ⊢[PRAAx] le (two*k+e) M)
    (small : Γ ⊢[PRAAx] le (d*(e*(two*k+e))) ((num 4*c)*(b*b)))
    (anchor : Γ ⊢[PRAAx] bounded Z L one) :
    let D := (num 4*c)*(b*b)
    let S := d*M
    Γ ⊢[PRAAx] distanceBounded (gaussian p (k+e) b c d Z)
      (qmul (multiplier k e b c d) (gaussian p k b c d Z))
      (L*((three*(S*S)+three*d*D)*(e*e)*unit p+num 20*(D*D))) (D*D*unit p) := by
  intro D S
  let H := (two*c)*(b*b)
  let T := d*e*k
  let W := weight p k b d (num 4*c)
  let U := qadd qone (decayPoint (two*d*k*e) D)
  let V := multiplier k e b c d
  have hb2 := positive_product (Γ := Γ) b b hb hb
  have hc4 := positive_product (Γ := Γ) (num 4) c (show Γ ⊢[PRAAx] le one (num 4 : PTm n) by ipra_le 3) hc
  have hH := positive_product (Γ := Γ) (two*c) (b*b) (positive_product _ _ Common.one_le_two hc) hb2
  have hD := positive_product (Γ := Γ) (num 4*c) (b*b) hc4 hb2
  have den := positive_product (Γ := Γ) (D*D) (unit p) (positive_product _ _ hD hD) (unit_positive p)
  have numerator : Γ ⊢[PRAAx] two*d*k*e ≐ two*T := by unfold T; ipra_ring
  have denominator : Γ ⊢[PRAAx] D ≐ two*H := by unfold D H; ipra_ring
  have scaledFraction : Γ ⊢[PRAAx] fraction (two*d*k*e) D ≐ fraction (two*T) (two*H) :=
    fraction_congr (two*d*k*e) (two*T) D (two*H) numerator denominator
  have epoint : Γ ⊢[PRAAx] decayPoint (two*d*k*e) D ≐ decayPoint T H :=
    qnegative_congr (scaledFraction.eqTrans (fraction_cancel two T H Common.one_le_two hH))
  have factors : Γ ⊢[PRAAx] qmul Z (qmul W U) ≐ qmul V (qmul Z W) :=
    (qmul_congr (.eqRefl Z) (qmul_congr (.eqRefl W) (qadd_congr (.eqRefl qone) epoint))).eqTrans
      ((qmul_associative Z W V).eqSymm.eqTrans (qmul_commutative (qmul Z W) V))
  let Y := weight p (k+e) b d (num 4*c)
  let A := (three*(S*S)+three*d*D)*(e*e)*unit p+num 20*(D*D)
  let K := D*D*unit p
  have step : Γ ⊢[PRAAx] distanceBounded Y (qmul W U) A K :=
    nonnegative_gaussian_linear_increment p k e b d (num 4*c) M he hb hd hc4 cap small
  have scaled : Γ ⊢[PRAAx] distanceBounded (qmul Z Y) (qmul Z (qmul W U)) (L*A) K :=
    multiply_distance Z Y (qmul W U) L A K den anchor step
  change Γ ⊢[PRAAx] distanceBounded (qmul Z Y) (qmul V (qmul Z W)) (L*A) K
  exact distance_congr (.eqRefl (qmul Z Y)) factors (.eqRefl (L*A)) (.eqRefl K) scaled

#print axioms gaussian_zero
#print axioms multiplier_bound
#print axioms gaussian_recurrence

end LeanProofs.IPRA.Analysis.GaussianFourierGaussianRecurrence
