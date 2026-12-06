import IPRADerivations.Analysis.Euler.Integration.Parameters.GaussianEulerPowerIncrement
import IPRADerivations.Analysis.Euler.Integration.Parts.Recurrences.GaussianEulerIntegrationByPartsParameterShift
import IPRADerivations.Analysis.Euler.Integration.Decay.Damping.GaussianEulerWeightedHalfDecay

/-! The finite power primitive on the actual one-cell rational grid.
The extra exponent from a primitive cancels the denominator from the
Euler power increment, leaving precisely the panel width. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderMellinPowerCell

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_multiply radius_congr)
open GaussianEulerDecayFactorBounds (fraction_is_radius_point)
open GaussianEulerIntegrationByPartsParameterShift (powerProductF powerProductData original_power_parameter_shift)
open GaussianEulerIntegrandName (coefficient powerF powerData power_regular)
open GaussianEulerPowerExponentIncrement (linear linear_bound)
open GaussianEulerPowerIncrement (point increment slopeTerm compactNumerator compact_power_increment curvature)
open GaussianEulerPowerShiftRate (source)
open GaussianGammaCanonicalExponent (constantF constant_at)
open GaussianGammaEulerHeadShift (shifted)
open GaussianPositiveRationalLogarithm (fraction)
open GaussianNameArithmetic (multiply_at multiplyModulus recode_congr)
open GaussianNameEquivalence (cross_at point_at)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_triangle_same)
open GaussianRationalHorner (qmul qmul_canonical positive_product)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRoundedPower (distance_mul_left distance_mul_left_one)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

private def productClock (p z B a b : PTm n) : PTm n :=
  GaussianFastValueCut.exponent (multiplyModulus constantF powerF (fraction a b) (powerData z B a b)) p

private theorem product_at (p z B a b : PTm n) :
    Γ ⊢[PRAAx] ap2 powerProductF p (powerProductData z B a b) ≐
      qmul (fraction a b) (point (productClock p z B a b) z B a b) :=
  (multiply_at constantF powerF _ _ p).eqTrans
    ((recode_congr (qmul_congr (constant_at _ _) (.eqRefl _))).eqTrans
      (GaussianExponentialReference.recode_fixed _ (qmul_canonical _ _)))

/-- Raising the actual power exponent by one agrees with literal
multiplication by the rational argument at the same observation clock. -/
theorem power_shift_diagonal (p z B a b T : PTm n)
    (h : Γ ⊢[PRAAx] GaussianEulerIntegrandName.source z B a b) (ht : Γ ⊢[PRAAx] le a (T*b)) :
    Γ ⊢[PRAAx] distanceBounded (point p (shifted z B) B a b)
      (qmul (fraction a b) (point p z B a b)) (two*(T+one)) (unit p) := by
  let u := productClock p z B a b
  let U := unit p
  let V := unit u
  have hp : Γ ⊢[PRAAx] le one U := unit_positive p
  have hv : Γ ⊢[PRAAx] le one V := unit_positive u
  have hUU := positive_product _ _ hp hp
  have grow : Γ ⊢[PRAAx] le U V := GaussianExponentialReference.unit_monotone (le_add_right _ _)
  have leftRaw := cross_at _ _ _ _ p p (original_power_parameter_shift z B a b h)
  have left := distance_radius_mono _ _ _ _ two U hUU hp
    (le_congr (by ipra_ring) (.eqRefl _) (le_refl (two*(U*U)))) leftRaw
  have points := point_at powerF (powerData z B a b) u p (power_regular z B a b h)
  have cap := GaussianEulerExponentCompactBounds.fraction_bound a b T h.andE₂.andE₂ ht
  have raw := distance_mul_left_one (positive_product _ _ hv hp) cap points
  have right := distance_radius_mono _ _ _ _ (two*T) U (positive_product _ _ hv hp) hp
    (show Γ ⊢[PRAAx] le ((T*(V+U))*U) ((two*T)*(V*U)) by
      ipra_le (𝔞 T*𝔞 U)*sl grow) raw
  have align := distance_congr (product_at p z B a b).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) right
  have total := distance_triangle_same _ _ _ _ _ _ hp left align
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _) total

private theorem cell_product (z B a b X : PTm n) (ha : Γ ⊢[PRAAx] le one a)
    (hb : Γ ⊢[PRAAx] le one b) : Γ ⊢[PRAAx]
    qmul (linear z B a one) (qmul (fraction a b) X) ≐
      qmul (coefficient z B) (qmul (radiusPoint one b) X) := by
  let c := coefficient z B
  let u := fraction one a
  let v := fraction a b
  have cancel : Γ ⊢[PRAAx] qmul u v ≐ radiusPoint one b :=
    (qmul_congr (fraction_is_radius_point one a ha) (fraction_is_radius_point a b hb)).eqTrans
      ((radius_multiply one a a b ha hb).eqTrans
        ((radius_congr (.eqRefl _) (mul_comm a b)).eqTrans (GaussianEulerWeightedHalfDecay.radius_rescale one b a hb ha)))
  exact (qmul_associative c u (qmul v X)).eqTrans
    (qmul_congr (.eqRefl _) ((qmul_associative u v X).eqSymm.eqTrans (qmul_congr cancel (.eqRefl _))))

def panel (p z B a b : PTm n) : PTm n := qmul (radiusPoint one b) (point p z B a b)
def value (p z B a b : PTm n) : PTm n := qmul (coefficient (shifted z B) B) (panel p z B a b)
def clockCost (R T : PTm n) : PTm n := num 6+(R+one)*(two*(T+one))
def numerator (p R T b : PTm n) : PTm n := curvature R one T one*unit p+clockCost R T*(b*b)
def denominator (p b : PTm n) : PTm n := (b*b)*unit p

/-- The actual primitive increment differs from the corresponding
left-endpoint panel by a quadratic mesh term and a dyadic clock term.
The constants are independent of the chosen panel numerator. -/
theorem primitive_cell (p z R B T a b : PTm n)
    (h : Γ ⊢[PRAAx] source (shifted z B) R B one T a b one) :
    Γ ⊢[PRAAx] distanceBounded (increment p p (shifted z B) B a b one) (value p z B a b)
      (numerator p R T b) (denominator p b) := by
  let y := shifted z B
  let U := unit p
  let D := denominator p b
  let S := two*(T+one)
  let E := (R+one)*S
  let K := curvature R one T one
  have ha : Γ ⊢[PRAAx] le one a := h.andE₂.andE₁.andE₁.andE₁
  have hb : Γ ⊢[PRAAx] le one b := h.andE₂.andE₁.andE₁.andE₂
  have hp : Γ ⊢[PRAAx] le one U := unit_positive p
  have hbb := positive_product _ _ hb hb
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ hbb hp
  have Bpos : Γ ⊢[PRAAx] le one B := h.andE₁.andE₁
  have shift := power_shift_diagonal p z B a b T (.andI Bpos (.andI ha hb)) h.andE₂.andE₁.andE₂.andE₂
  have lin := linear_bound y R B a one Bpos h.andE₁.andE₂.andE₂ ha
  have rightRaw := distance_mul_left ha hp lin shift
  have read := cell_product y B a b (point p z B a b) ha hb
  have right : Γ ⊢[PRAAx] distanceBounded (slopeTerm p y B a b one) (value p z B a b) (E*(b*b)) D :=
    distance_congr (qmul_commutative (linear y B a one) (point p y B a b))
      read (.eqRefl _) (.eqRefl _)
      (distance_radius_mono _ _ _ _ _ _ (positive_product _ _ ha hp) hD
        (show Γ ⊢[PRAAx] le ((((R+one)*one)*S)*D) ((E*(b*b))*(a*U)) by
          dsimp only [D,denominator,E]
          ipra_le (𝔞 (R+one)*𝔞 S*𝔞 b*𝔞 b*𝔞 U)*sl ha) rightRaw)
  have uq := positive_product _ _ hp hp
  have left : Γ ⊢[PRAAx] distanceBounded (increment p p y B a b one) (slopeTerm p y B a b one)
      (K*U+num 6*(b*b)) D :=
    distance_radius_mono _ _ _ _ _ _ (positive_product _ _ hbb uq) hD
      (le_congr (by dsimp only [D,denominator,compactNumerator,K,U]; unfold unit; ipra_ring)
        (.eqRefl _) (le_refl _)) (compact_power_increment p p y R B one T a b one h)
  exact distance_congr (.eqRefl _) (.eqRefl _)
    (by dsimp only [numerator,clockCost,E,S,K,U]; ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ hD left right)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderMellinPowerCell
