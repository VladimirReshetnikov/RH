import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierSpatialContinuity
import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierOmittedSpatialPrefix
import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierOddPeriodization
import IPRADerivations.Analysis.Stirling.Raabe.LogPrimitives.GaussianRaabeLogPrimitiveCell

/-! Spatial variation for the original Fourier observation multiplied
by the first-moment coordinate. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianFourierOddSpatialContinuity

open_ipra
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEulerDecayGlobalIncrement (observation_bound)
open GaussianEulerExponentCompactBounds (fraction_bound)
open GaussianFourierMomentCommonGrid (weight subst_weight)
open GaussianFourierOddPeriodization (firstWeight)
open GaussianFourierOmittedSpatialPrefix (observation_bound_six)
open GaussianFourierPeriodization (gaussian_increment)
open GaussianFourierPhaseIncrement (phase)
open GaussianFourierProductCell (observation)
open GaussianFourierSpatialContinuity (variationNumerator subst_variationNumerator observation_increment)
open GaussianNameArithmetic (product_distance)
open GaussianPositiveRationalLogarithm (fraction subst_fraction)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalHorner (positive_product qmul subst_qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (bounded_product_one)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk _ t)

theorem multiply_coordinate_increment (x y a h P T B E D : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hD : Γ ⊢[PRAAx] le one D)
    (cap : Γ ⊢[PRAAx] le (a+h) (T*P)) (norm : Γ ⊢[PRAAx] bounded y B one)
    (changeValue : Γ ⊢[PRAAx] distanceBounded x y E (P*D)) :
    Γ ⊢[PRAAx] distanceBounded (qmul (fraction (a+h) P) x) (qmul (fraction a P) y)
      (T*E+B*h*D) (P*D) := by
  let u := fraction (a+h) P
  let v := fraction a P
  have hPD := positive_product (Γ := Γ) P D hP hD
  have movement := GaussianRationalReciprocal.bound_congr
    (GaussianRaabeLogPrimitiveCell.fraction_difference a h P hP).eqSymm (.eqRefl _) (.eqRefl _)
    (GaussianRaabeLogPrimitiveCell.fraction_bound h P hP)
  have step : Γ ⊢[PRAAx] distanceBounded u v (h*D) (P*D) := distance_radius_mono _ _ _ _ _ _ hP hPD (le_of_eq_add (d := zero) (by ipra_ring)) movement
  have raw := product_distance x y u v E (h*D) (P*D) T B hPD changeValue step
    (fraction_bound (a+h) P T hP cap) norm
  exact distance_congr (qmul_commutative x u) (qmul_commutative y v) (by ipra_ring) (.eqRefl _) raw

def firstObservation (negative : Bool) (p R k b a P c d : PTm n) : PTm n :=
  qmul (fraction a P) (observation negative p R k b a P c d)
ipra_subst firstObservation [observation, phase, subst_weight]

theorem first_observation_congr (negative : Bool) (p R k b c d : PTm n) {a a' P P' : PTm n}
    (ea : Γ ⊢[PRAAx] a ≐ a') (eP : Γ ⊢[PRAAx] P ≐ P') :
    Γ ⊢[PRAAx] firstObservation negative p R k b a P c d ≐ firstObservation negative p R k b a' P' c d := by
  ipra_congr (firstObservation negative (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) : PTm 8)
    with [.eqRefl p, .eqRefl R, .eqRefl k, .eqRefl b, ea, eP, .eqRefl c, .eqRefl d] using [subst_firstObservation]

theorem first_observation_bound (negative : Bool) (p R k b P T c d i : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hb : Γ ⊢[PRAAx] le one b) (hP : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] le one d)
    (hi : Γ ⊢[PRAAx] le i (P*T)) (cap : Γ ⊢[PRAAx] le (k*T) (R*b)) :
    Γ ⊢[PRAAx] bounded (firstObservation negative p R k b i P c d) (T*num 6) one :=
  bounded_product_one (fraction_bound i P T hP (le_congr (.eqRefl _) (mul_comm P T) hi))
    (observation_bound_six negative p R k b P T c d i hR hb hP hd hi cap)

def firstVariation (p R c T W h P : PTm n) : PTm n :=
  T*variationNumerator p R c T W h P+num 6*h*unit p
ipra_subst firstVariation [subst_variationNumerator]

/-- On the shared rational grid, the first-moment oscillation charges
the even row's variation and the movement of the spatial coordinate. -/
theorem first_observation_increment (negative : Bool) (p R k b a h P c d T W : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hb : Γ ⊢[PRAAx] le one b) (hP : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] le one d)
    (spatialCap : Γ ⊢[PRAAx] le (a+h) (T*P)) (phaseCap : Γ ⊢[PRAAx] le (k*(a+h)) (R*(b*P)))
    (wholePhase : Γ ⊢[PRAAx] le (k*T) (R*b))
    (phaseStep : Γ ⊢[PRAAx] le (k*h) (b*P)) (ratio : Γ ⊢[PRAAx] le k (W*b)) :
    Γ ⊢[PRAAx] distanceBounded (firstObservation negative p R k b (a+h) P c d) (firstObservation negative p R k b a P c d)
      (firstVariation p R c T W h P) (P*unit p) :=
  multiply_coordinate_increment _ _ a h P T (num 6) _ (unit p) hP (unit_positive p) spatialCap
    (observation_bound_six negative p R k b P T c d a hR hb hP hd
      (le_congr (.eqRefl _) (mul_comm T P) (le_trans (le_add_right _ _) spatialCap)) wholePhase)
    (observation_increment negative p R k b a h P c d T W hR hb hP hd spatialCap phaseCap phaseStep ratio)

theorem first_weight_increment (p a h P c d T : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] le one d) (cap : Γ ⊢[PRAAx] le (a+h) (T*P)) :
    Γ ⊢[PRAAx] distanceBounded (firstWeight p (a+h) P c d) (firstWeight p a P c d)
      (T*(num 16*c*T*h*unit p+num 14*d*P)+two*h*(d*unit p)) (P*(d*unit p)) := by
  let D := d*unit p
  let E := num 16*c*T*h*unit p+num 14*d*P
  have hD := positive_product (Γ := Γ) d (unit p) hd (unit_positive p)
  have even : Γ ⊢[PRAAx] distanceBounded (weight p (a+h) P c d) (weight p a P c d) E (P*D) :=
    distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (by unfold D; ipra_ring)
    (gaussian_increment p a h P c d T hP hd cap)
  exact multiply_coordinate_increment _ _ a h P T two E D hP hD cap
    (observation_bound p (c*(a*a)) (d*(P*P)) (positive_product _ _ hd (positive_product _ _ hP hP))) even

#print axioms first_observation_increment
#print axioms first_weight_increment

end LeanProofs.IPRA.Analysis.GaussianFourierOddSpatialContinuity
