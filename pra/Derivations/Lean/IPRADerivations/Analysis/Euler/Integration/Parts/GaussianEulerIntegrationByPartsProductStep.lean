import IPRADerivations.Analysis.Euler.Integration.Parts.GaussianEulerIntegrationByPartsLinear

/-!
# Actual original power-times-decay first-order remainder

The checked original power and decay increments feed the literal product
residual identity. On a positive compact interval, both quadratic and
sampling errors have constants independent of the time numerator and
step. The step is at most one; no division by that step is used.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianEulerIntegrationByPartsProductStep

open_ipra
open GaussianEulerIntegrationByPartsLinear (decay originalProduct productLinear decayLinear)
open GaussianEulerPowerIncrement (point slopeTerm)
open GaussianEulerCompactPowerMajorant (majorant original_power_observation)
open GaussianRationalFirstOrderProductError (error productError)
open GaussianRationalHorner (qadd qmul positive_product qmul_canonical)
open GaussianRationalMetric (qsub bounded distanceBounded)
open GaussianRationalSyntheticDivision (qone qadd_congr)
open GaussianRationalReciprocal (bound_congr bounded_product bounded_negative)
open GaussianRationalPowerDifference (bounded_sum_same)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

def source (z R B E T a b c : PTm n) : Fm PTm n :=
  GaussianEulerPowerShiftRate.source z R B E T a b c ⋏ (le one c ⋏ le c b)
def powerCurvature (R E T : PTm n) : PTm n := E*E*
  (GaussianRadiusExponentialLipschitzRate.factor (GaussianEulerPowerShiftRate.radius R E T)*(R+one)+majorant R E T*((R+one)*(R+one)))
def linearBound (R E T : PTm n) : PTm n := majorant R E T*(R+one)*E
def curvature (R E T : PTm n) : PTm n := num 3*powerCurvature R E T+num 3*majorant R E T+num 6*linearBound R E T
def observationCost (R E T : PTm n) : PTm n := num 18+num 20*majorant R E T+num 20*linearBound R E T
def numerator (p R E T b c : PTm n) : PTm n := curvature R E T*c*c*unit p+observationCost R E T*(b*b)
def denominator (p b : PTm n) : PTm n := b*b*unit p

private theorem source_a_pos {z R B E T a b c : PTm n} (h : Γ ⊢[PRAAx] source z R B E T a b c) : Γ ⊢[PRAAx] le one a := h.andE₁.andE₂.andE₁.andE₁.andE₁
private theorem source_b_pos {z R B E T a b c : PTm n} (h : Γ ⊢[PRAAx] source z R B E T a b c) : Γ ⊢[PRAAx] le one b := h.andE₁.andE₂.andE₁.andE₁.andE₂

theorem denominator_positive (p b : PTm n) (hb : Γ ⊢[PRAAx] le one b) : Γ ⊢[PRAAx] le one (denominator p b) :=
  positive_product _ _ (positive_product b b hb hb) (unit_positive p)

theorem original_power_error (p z R B E T a b c : PTm n)
    (h : Γ ⊢[PRAAx] source z R B E T a b c) : Γ ⊢[PRAAx]
    bounded (error (point p z B (a+c) b) (point p z B a b) (slopeTerm p z B a b c))
      (powerCurvature R E T*c*c*unit p+num 6*(b*b)) (denominator p b) :=
  let hb := source_b_pos h; let hp := unit_positive (Γ := Γ) p
  bounded_radius_mono _ _ _ _ _ (positive_product _ _ (positive_product b b hb hb) (positive_product _ _ hp hp))
    (denominator_positive p b hb)
    (le_of_eq_add (d := zero) (by
      dsimp only [GaussianEulerPowerIncrement.compactNumerator,GaussianEulerPowerIncrement.remainderDenominator,
        GaussianEulerPowerIncrement.curvature,GaussianEulerPowerIncrement.productRemainder,GaussianEulerPowerExponentialShift.coefficient,
        GaussianEulerPowerShiftRate.numerator,powerCurvature,denominator]
      ipra_ring))
    (GaussianEulerPowerIncrement.compact_power_increment p p z R B E T a b c h.andE₁)

theorem original_decay_error (p z R B E T a b c : PTm n)
    (h : Γ ⊢[PRAAx] source z R B E T a b c) : Γ ⊢[PRAAx]
    bounded (error (decay p (a+c) b) (decay p a b) (decayLinear p a b c))
      (num 3*c*c*unit p+num 20*(b*b)) (denominator p b) :=
  bound_congr (GaussianEulerPowerShiftRate.displaced_difference _ _ _ (qmul_canonical _ _)).eqSymm (.eqRefl _) (.eqRefl _)
    (GaussianRationalDistanceOrder.distance_congr
      ((GaussianEulerDecayMesh.observation_numerator_congr _ _ (b*b) p (by ipra_ring : Γ ⊢[PRAAx] a*b+c*b ≐ (a+c)*b)).eqTrans
        (GaussianEulerDecayMesh.observation_rescale (a+c) b b p (source_b_pos h) (source_b_pos h)))
      ((GaussianRationalCoefficientScaling.qmul_add _ _ _).eqTrans
        (qadd_congr (GaussianReciprocalHorner.qmul_one_right _ (GaussianRadiusExponentialName.sample_canonical _ _ _ _)) (.eqRefl _)))
      (by unfold GaussianNameRingLaws.three; ipra_ring) (.eqRefl _)
      (GaussianEulerDecayIncrement.decay_linear_increment a b c b p (source_a_pos h) (source_b_pos h) h.andE₂.andE₁ (source_b_pos h) h.andE₂.andE₂))

theorem decay_linear_bound (p a b c : PTm n) (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b) : Γ ⊢[PRAAx]
    bounded (decayLinear p a b c) (num 3*c) b :=
  bound_congr (.eqRefl _) (by unfold GaussianNameRingLaws.three; ipra_ring) (by ipra_ring)
    (bounded_product _ _ _ _ _ _ (le_refl one) hb (GaussianEulerDecayIncrement.decay_observation_uniform_bound a b p ha hb)
      (bounded_negative _ c b hb (bound_congr (GaussianEulerDecayFactorBounds.fraction_is_radius_point c b hb).eqSymm (.eqRefl _) (.eqRefl _)
        (GaussianDominantPairAlgebra.radius_bounded c b hb))))

theorem original_decay_variation (p z R B E T a b c : PTm n)
    (h : Γ ⊢[PRAAx] source z R B E T a b c) : Γ ⊢[PRAAx]
    bounded (qsub (decay p (a+c) b) (decay p a b)) (num 6*c*b*unit p+num 20*(b*b)) (denominator p b) :=
  let D := denominator p b; let P := unit p; let hb := source_b_pos h; let hD := denominator_positive p b hb
  bound_congr (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (GaussianRationalDistanceOrder.norm_from_distance_same hD
      (bounded_radius_mono _ _ _ (num 3*c*b*P+num 20*(b*b)) D hD hD
        (le_congr (by ipra_ring) (by ipra_ring) (add_le_add_right (num 20*(b*b)*D) (mul_le_mul_right (num 3*c*P*D) h.andE₂.andE₂)))
        (original_decay_error p z R B E T a b c h))
      (bounded_radius_mono _ _ _ (num 3*c*b*P) D hb hD
        (le_of_eq_add (d := zero) (by dsimp only [D,P,denominator]; ipra_ring))
        (decay_linear_bound p a b c (source_a_pos h) hb)))

theorem original_power_linear_bound (p z R B E T a b c : PTm n)
    (h : Γ ⊢[PRAAx] source z R B E T a b c) : Γ ⊢[PRAAx]
    bounded (slopeTerm p z B a b c) (linearBound R E T*c) b :=
  bound_congr (.eqRefl _) (by unfold linearBound; ipra_ring) (by ipra_ring)
    (bounded_product _ _ _ _ _ _ (le_refl one) (source_b_pos h)
      (original_power_observation p z R B E T a b h.andE₁.andE₁ h.andE₁.andE₂.andE₁)
      (bounded_radius_mono _ _ _ ((R+one)*E*c) b (source_a_pos h) (source_b_pos h)
        (le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_right ((R+one)*c) h.andE₁.andE₂.andE₁.andE₂.andE₁))
        (GaussianEulerPowerExponentIncrement.linear_bound z R B a c h.andE₁.andE₁.andE₁ h.andE₁.andE₁.andE₂.andE₂ (source_a_pos h))))

/-- The actual original product observations have a genuine uniform
quadratic step residual, with an explicit independent sampling cost. -/
theorem original_product_error (p z R B E T a b c : PTm n)
    (h : Γ ⊢[PRAAx] source z R B E T a b c) : Γ ⊢[PRAAx]
    bounded (productError (point p z B (a+c) b) (point p z B a b) (decay p (a+c) b) (decay p a b)
      (slopeTerm p z B a b c) (decayLinear p a b c)) (numerator p R E T b c) (denominator p b) := by
  let D := denominator p b; let P := unit p; let M := majorant R E T; let L := linearBound R E T; let K := powerCurvature R E T
  have hb := source_b_pos h; have hD := denominator_positive p b hb; have full := positive_product _ _ hb hD
  exact bounded_radius_mono _ _ _ (numerator p R E T b c) D full hD
    (by dsimp only [numerator,curvature,observationCost,K,L,M,P]
        ipra_le (20*𝔞 (linearBound R E T)*𝔞 b*𝔞 b*𝔞 D)*sl h.andE₂.andE₂)
    (bound_congr (GaussianRationalFirstOrderProductError.product_error_identity _ _ _ _ _ _).eqSymm (.eqRefl _) (.eqRefl _)
      (bounded_sum_same _ _ _ _ _ full
        (bounded_sum_same _ _ _ _ _ full
          (bounded_radius_mono _ _ _ ((K*c*c*P+num 6*(b*b))*num 3*b) (b*D) (positive_product _ _ hD (le_refl one)) full
            (le_of_eq_add (d := zero) (by unfold GaussianNameRingLaws.three; ipra_ring))
            (bounded_product _ _ _ _ _ _ hD (le_refl one) (original_power_error p z R B E T a b c h)
              (GaussianEulerDecayIncrement.decay_observation_uniform_bound (a+c) b p (le_trans (source_a_pos h) (le_add_right a c)) hb)))
          (bounded_radius_mono _ _ _ (M*(num 3*c*c*P+num 20*(b*b))*b) (b*D) (positive_product _ _ (le_refl one) hD) full
            (le_of_eq_add (d := zero) (by ipra_ring))
            (bounded_product _ _ _ _ _ _ (le_refl one) hD
              (original_power_observation p z R B E T a b h.andE₁.andE₁ h.andE₁.andE₂.andE₁) (original_decay_error p z R B E T a b c h))))
        (bounded_product (slopeTerm p z B a b c) (qsub (decay p (a+c) b) (decay p a b)) (L*c) b (num 6*c*b*P+num 20*(b*b)) D hb hD
          (original_power_linear_bound p z R B E T a b c h) (original_decay_variation p z R B E T a b c h))))

theorem original_product_increment (p z R B E T a b c : PTm n)
    (h : Γ ⊢[PRAAx] source z R B E T a b c) : Γ ⊢[PRAAx]
    distanceBounded (qsub (originalProduct p z B (a+c) b) (originalProduct p z B a b))
      (productLinear p z B a b c) (numerator p R E T b c) (denominator p b) :=
  original_product_error p z R B E T a b c h

theorem original_Euler_product_uniform_first_order_bound_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 9
    (source (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) ⟶
      distanceBounded (qsub (originalProduct (var 0) (var 1) (var 3) (var 6+var 8) (var 7))
        (originalProduct (var 0) (var 1) (var 3) (var 6) (var 7)))
        (productLinear (var 0) (var 1) (var 3) (var 6) (var 7) (var 8))
        (numerator (var 0) (var 2) (var 4) (var 5) (var 7) (var 8)) (denominator (var 0) (var 7))) :=
  closeUniv 9 (.impI (original_product_increment _ _ _ _ _ _ _ _ _ Prf.hyp0))

end LeanProofs.IPRA.Analysis.GaussianEulerIntegrationByPartsProductStep
