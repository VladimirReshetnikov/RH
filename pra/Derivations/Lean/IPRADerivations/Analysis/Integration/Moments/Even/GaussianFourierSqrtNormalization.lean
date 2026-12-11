import IPRADerivations.Core.EvalTactics
import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierFrequencyCancellation

/-! Normalize the rational Fourier formula by the original checked
half-Gaussian square-root value. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianFourierSqrtNormalization

open_ipra
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianCompactRiemannName (dyadic_monotone)
open GaussianEulerDecayIncrement (decay_observation_uniform_bound)
open GaussianFastValueCut (exponent query_budget)
open GaussianFourierCofinalTransform (grid initialReference)
open GaussianFourierFrequencyCancellation (cofinal_fourier_transform_unscaled)
open GaussianFourierFrequencyRecurrence (mass)
open GaussianFourierGaussianRecurrence (gaussian)
open GaussianFourierMomentCommonGrid (weight)
open GaussianGammaHalfSqrtValues (momentData momentF original_even_moment)
open GaussianNameArithmetic (sum_distance)
open GaussianNameEquivalence (cross_at)
open GaussianNameRingLaws (three)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_triangle_same)
open GaussianRationalHorner (positive_product qadd)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRoundedPower (distance_mul_left_one)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def sqrtReference (r c d x : PTm n) : PTm n :=
  let z := ap2 momentF r (momentData zero c d x)
  qadd z z

private theorem reference_normalization (r c d x : PTm n)
    (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] distanceBounded (initialReference r c d) (sqrtReference r c d x) (num 4) (unit r) := by
  let F := GaussianEvenMomentIntegral.nameF
  let H := GaussianEvenMomentIntegral.data zero c d
  let Y := momentData zero c d x
  let Z := ap2 F r H
  let W := ap2 momentF r Y
  let U := unit r
  have hU := unit_positive (Γ := Γ) r
  have raw := cross_at F momentF H Y r r (original_even_moment zero c d x hc hd)
  have half : Γ ⊢[PRAAx] distanceBounded Z W two U :=
    distance_radius_mono _ _ _ _ _ _ (positive_product _ _ hU hU) hU (by ipra_le 0) raw
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (sum_distance Z W Z W two two U hU half half)

/-- The cofinal native Fourier quadrature is within four dyadic units
of the reciprocal-coefficient Gaussian times the checked whole-line
square-root normalization. -/
theorem cofinal_fourier_sqrt_normalized (t e b c d x : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hb : Γ ⊢[PRAAx] le one b)
    (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d) :
    let g := grid t e b c d
    Γ ⊢[PRAAx] distanceBounded
      (mass g.clock g.phaseRadius e b one g.width g.spatialDenominator g.spatialPanels c d)
      (gaussian g.clock e b c d (sqrtReference g.cutoff c d x)) (num 4) (unit t) := by
  intro g
  let p := g.clock
  let r := g.cutoff
  let Z := initialReference r c d
  let Y := sqrtReference r c d x
  let W := weight p e b d (num 4*c)
  let U := unit t
  let s := g.residual
  let u := s+num 3
  have hr := unit_positive (Γ := Γ) r
  have hU := unit_positive (Γ := Γ) t
  have four : Γ ⊢[PRAAx] le one (num 4 : PTm n) := by ipra_le 3
  have w : Γ ⊢[PRAAx] bounded W three one :=
    decay_observation_uniform_bound (d*(e*e)) ((num 4*c)*(b*b)) p
      (positive_product _ _ hd (positive_product _ _ he he))
      (positive_product _ _ (positive_product _ _ four hc) (positive_product _ _ hb hb))
  have base := reference_normalization r c d x hc hd
  have later : Γ ⊢[PRAAx] le (exponent (num 24) t) r :=
    le_trans (le_add_right _ (exponent (num 18*e) u)) (le_add_right _ _)
  have funds := le_trans (query_budget (num 24) t) (dyadic_monotone _ _ later)
  have cap : Γ ⊢[PRAAx] le (three*num 4*U) (one*unit r) := by
    unfold three
    ipra_le sl funds + 12*𝔞 U
  have second : Γ ⊢[PRAAx] distanceBounded (gaussian p e b c d Z) (gaussian p e b c d Y) one U :=
    distance_radius_mono _ _ _ _ _ _ hr hU cap (distance_congr (qmul_commutative W Z) (qmul_commutative W Y)
      (.eqRefl _) (.eqRefl _) (distance_mul_left_one hr w base))
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ (num 3) one U hU (cofinal_fourier_transform_unscaled t e b c d he hb hc hd) second)

#print axioms cofinal_fourier_sqrt_normalized

end LeanProofs.IPRA.Analysis.GaussianFourierSqrtNormalization
