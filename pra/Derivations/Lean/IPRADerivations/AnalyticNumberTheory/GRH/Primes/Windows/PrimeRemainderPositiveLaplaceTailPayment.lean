import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderPositiveLaplaceTail

/-! A positive mass cap pays the omitted exponent terms at a single
explicit clock, independently of the number of integration nodes. -/

set_option autoImplicit false
set_option maxHeartbeats 510000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderPositiveLaplaceTailPayment

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radius_congr radius_multiply)
open GaussianPositiveExponentialOrder (radius_real_representation)
open GaussianPositiveExponentialProduct (real_product)
open GaussianPositiveExponentialTermBound (actual_positive_fraction)
open GaussianPositiveRadiusFiniteSum (boundBy rowBounds sum_bound)
open GaussianPositiveRealArithmetic (natural_representation)
open GaussianRationalExponentialTail (cutoff precisionDenominator precision_positive)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded comparison_of_cleared comparison_to_cleared distanceBounded)
open PrimeRemainderPositiveLaplaceMoments (shiftedPrefix)
open PrimeRemainderPositiveLaplaceTail (argumentBounds shifted_tail_mass_bound)
open RationalArgmin (rationalLE rationalLE_congr transitive)
open RationalSupMetric (denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem explicit_radius (z v R D : PTm n) (h : Γ ⊢[PRAAx] boundBy z v)
    (hD : Γ ⊢[PRAAx] le one D) (hle : Γ ⊢[PRAAx] rationalLE (fstT v) (fstT (radiusPoint R D))) :
    Γ ⊢[PRAAx] bounded z R D := by
  let E := denominatorOf (fstT v)
  let A := GaussianPositiveRealArithmetic.numerator (fstT v)
  have hE : Γ ⊢[PRAAx] le one E := RationalArgmin.denominator_positive _
  have comparison := comparison_to_cleared _ _ A R E D
    (natural_representation (fstT v) h.andE₁.andE₂) (radius_real_representation R D hD) hle
  exact bounded_radius_mono z A E R D hE hD (le_congr (mul_comm D A) (.eqRefl _) comparison) h.andE₂

/-- The actual later exponential quadrature is within one unit of the
Taylor quadrature at the explicit tail clock. Its mass bound is on the
original real sum, with no count factor. -/
theorem later_exponential_quadrature_distance (weight argument : PTm 2) (M x U p k W : PTm n)
    (hw : Γ ⊢[PRAAx] rowBounds weight weight M x x)
    (ha : Γ ⊢[PRAAx] argumentBounds argument M x U)
    (mass : Γ ⊢[PRAAx] rationalLE (fstT (sum weight M x)) (fstT (radiusPoint W one)))
    (pay : Γ ⊢[PRAAx] le W (precisionDenominator p)) :
    let J := cutoff U p
    Γ ⊢[PRAAx] distanceBounded (shiftedPrefix weight argument M (J+k) x)
      (shiftedPrefix weight argument M J x) one one := by
  intro J
  let D := precisionDenominator p
  let d := radiusPoint one D
  let m := sum weight M x
  let v := qmul d m
  have hD : Γ ⊢[PRAAx] le one D := precision_positive p
  have hd := actual_positive_fraction (Γ := Γ) one D hD
  have hm := (sum_bound weight weight M x x hw).andE₁
  have hW := actual_positive_fraction (Γ := Γ) W one (le_refl one)
  have times : Γ ⊢[PRAAx] rationalLE (fstT v) (fstT (qmul d (radiusPoint W one))) :=
    rationalLE_congr (real_product d m hm.andE₁).eqSymm (real_product d (radiusPoint W one) hW.andE₁).eqSymm
      (RationalArithmetic.multiply_monotone _ _ _ hd.andE₂ mass)
  have read := (radius_multiply one D W one hD (le_refl one)).eqTrans (radius_congr (one_mul W) (Common.mul_one_right D))
  have unit : Γ ⊢[PRAAx] rationalLE (fstT (radiusPoint W D)) (fstT (radiusPoint one one)) :=
    comparison_of_cleared _ _ W one D one hD (le_refl one)
      (radius_real_representation W D hD) (radius_real_representation one one (le_refl one))
      (le_congr (one_mul W).eqSymm (one_mul D).eqSymm pay)
  exact explicit_radius _ v one one (shifted_tail_mass_bound weight argument M x U p k hw ha)
    (le_refl one) (transitive times (rationalLE_congr (congrFst read).eqSymm (.eqRefl _) unit))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderPositiveLaplaceTailPayment
