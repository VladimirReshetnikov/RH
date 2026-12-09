import IPRADerivations.AnalyticNumberTheory.GRH.Euler.Reciprocal.NonrealEulerLocalFactors
import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianUnitDiskNormalization
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalRoundedPower

/-! Compare the actual two sampled character factors to a single
normalized sample and its exact square. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonrealEulerLocalFactorPerturbation

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (ofGaussian ofGaussian_represents qmul)
open GaussianRationalMetric (bounded bounded_of_cleared distanceBounded)
open GaussianRationalReciprocal (power qone bound_congr bounded_difference_one bounded_product_one)
open GaussianRationalPowerAlgebra (unit_bounded norm_one)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same)
open GaussianCoefficientNameBounds (bounded_radius_mono bounded_radius_mono_one)
open GaussianRationalPowerDifference (budget distance_refl_zero power_distance_bound bounded_power_integer)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianNameArithmetic (product_distance)
open NonrealEulerUnitNormalization (normalized numerator denominator denominator_positive normalized_cleared normalization_error)
open NonrealEulerLocalFactors (local_factors_bound factor)
open NonrealEulerCenterPayment (eulerCombination)
open ComplexLogarithmRemainder (normSq_scale normSq_one scale oneCode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Local loss from a χ² sampling error P/D and a norm excess 1/D
of the original sampled character. -/
def localBudget (P : PTm n) : PTm n := num 8*(num 324+num 16*(P+num 3))

private theorem weight_bound (T R : PTm n) (hR : Γ ⊢[PRAAx] le one R)
    (hT : Γ ⊢[PRAAx] le T R) : Γ ⊢[PRAAx] bounded (ofGaussian (scale T oneCode) R) one one := by
  have eq := (normSq_scale T oneCode).eqTrans
    ((congrMul (.eqRefl _) (normSq_one (Γ := Γ))).eqTrans (Common.mul_one_right _))
  exact bounded_of_cleared _ _ _ _ _ hR (le_refl one) (ofGaussian_represents _ _ hR)
    (le_congr (((by ipra_ring : Γ ⊢[PRAAx] (one*one)*ComplexLogarithmRemainder.normSq (scale T oneCode) ≐
      ComplexLogarithmRemainder.normSq (scale T oneCode)).eqTrans eq).eqSymm)
      (by ipra_ring) (AnalyticNumberTheory.PhiLower.le_mul_mono hT hT))

private theorem factor_bound (T R q B : PTm n)
    (hw : Γ ⊢[PRAAx] bounded (ofGaussian (scale T oneCode) R) one one)
    (hq : Γ ⊢[PRAAx] bounded q B one) : Γ ⊢[PRAAx] bounded (factor T R q) (one+B) one :=
  bound_congr (.eqRefl _) (congrAdd (.eqRefl _) (one_mul _)) (.eqRefl _)
    (bounded_difference_one (unit_bounded qone norm_one) (bounded_product_one hw hq))

private theorem factor_distance (T R q r A D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (hw : Γ ⊢[PRAAx] bounded (ofGaussian (scale T oneCode) R) one one)
    (h : Γ ⊢[PRAAx] distanceBounded q r A D) :
    Γ ⊢[PRAAx] distanceBounded (factor T R q) (factor T R r) A D :=
  distance_congr (.eqRefl _) (.eqRefl _) (zero_add _) (.eqRefl _)
    (GaussianFastValueCut.distance_difference_same _ _ _ _ _ _ _ hD
      (distance_refl_zero qone D hD)
      (distance_congr (.eqRefl _) (.eqRefl _) (one_mul A) (.eqRefl _)
        (distance_mul_left_one hD hw h)))

private theorem factor_four_budget : Γ ⊢[PRAAx] budget (num 3 : PTm n) one (num 4) ≐ num 108 := by
  have base : Γ ⊢[PRAAx] pw (num 3) (pred (num 4)) ≐ num 27 :=
    (congrAp2 powF (pred_succ (num 3)) (.eqRefl _)).eqTrans (pw_numeral 3 3)
  exact (congrMul (congrMul (.eqRefl _) base) (.eqRefl _)).eqTrans (by ipra_ring)

/-- The local factors admit an explicit disk-valued reference product
at distance at most localBudget(P)/D. -/
theorem local_near_unit (T V q sq P D : PTm n)
    (hR : Γ ⊢[PRAAx] le one (T+V)) (hD : Γ ⊢[PRAAx] le one D)
    (hq : Γ ⊢[PRAAx] bounded q (D+one) D) (hs : Γ ⊢[PRAAx] bounded sq two one)
    (hsq : Γ ⊢[PRAAx] distanceBounded sq (qmul q q) P D) :
    let g := normalized q one D
    let w := factor T (T+V) qone
    let ref := eulerCombination w (factor T (T+V) g) (factor T (T+V) (qmul g g))
    Γ ⊢[PRAAx] bounded ref one one ⋏
      distanceBounded (eulerCombination w (factor T (T+V) q) (factor T (T+V) sq))
        ref (localBudget P) D := by
  let R := T+V
  let g := normalized q one D
  let G := denominator q one D
  let a := numerator q D
  let w := factor T R qone
  let q' := factor T R q
  let g' := factor T R g
  let sq' := factor T R sq
  let gs' := factor T R (qmul g g)
  have hG := denominator_positive q one D hD
  have hGa := normalized_cleared q one D hD hq
  have ref := local_factors_bound T V G a hR hG hGa
  have gBound : Γ ⊢[PRAAx] bounded g one one :=
    bounded_of_cleared _ _ _ _ _ hG (le_refl one) (ofGaussian_represents _ _ hG)
      (le_congr (by ipra_ring) (by ipra_ring) hGa)
  have qBound : Γ ⊢[PRAAx] bounded q two one :=
    bounded_radius_mono _ _ _ _ _ hD (le_refl one)
      (le_congr (by ipra_ring) (by ipra_ring) (add_le_add_left D hD)) hq
  have hWeight := weight_bound T R hR (le_add_right _ _)
  have normError := normalization_error q one D hD hq
  have qSq : Γ ⊢[PRAAx] distanceBounded (qmul q q) (qmul g g) (num 3) D :=
    distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
      (product_distance q g q g _ _ _ _ _ hD normError normError qBound gBound)
  have sqNear := distance_triangle_same _ _ _ _ _ _ hD hsq qSq
  have qNear := factor_distance T R q g _ _ hD hWeight normError
  have sNear := factor_distance T R sq (qmul g g) _ _ hD hWeight sqNear
  have gRadius : Γ ⊢[PRAAx] bounded g' two one :=
    bound_congr (.eqRefl _) (by ipra_ring) (.eqRefl _) (factor_bound _ _ _ _ hWeight gBound)
  have qRadius : Γ ⊢[PRAAx] bounded q' (num 3) one :=
    bound_congr (.eqRefl _) (by ipra_ring) (.eqRefl _) (factor_bound _ _ _ _ hWeight qBound)
  have sRadius : Γ ⊢[PRAAx] bounded sq' (num 3) one :=
    bound_congr (.eqRefl _) (by ipra_ring) (.eqRefl _) (factor_bound _ _ _ _ hWeight hs)
  have gRadius3 := bounded_radius_mono_one (le_succ_self two) gRadius
  have q4Near := distance_congr (.eqRefl _) (.eqRefl _) factor_four_budget (.eqRefl _)
    (power_distance_bound _ _ _ _ _ _ hD qRadius gRadius3 qNear)
  have g4Radius := bound_congr (.eqRefl _) (pw_numeral 2 4) (.eqRefl _)
    (bounded_power_integer _ _ (num 4) gRadius)
  have inner := product_distance (power q' (num 4)) (power g' (num 4)) sq' gs' _ _ _ _ _
    hD q4Near sNear sRadius g4Radius
  have principalRadius : Γ ⊢[PRAAx] bounded w two one :=
    bound_congr (.eqRefl _) (by ipra_ring) (.eqRefl _)
      (factor_bound _ _ _ _ hWeight (unit_bounded qone norm_one))
  have p3Radius := bound_congr (.eqRefl _) (pw_numeral 2 3) (.eqRefl _)
    (bounded_power_integer _ _ (num 3) principalRadius)
  exact .andI ref (distance_congr (.eqRefl _) (.eqRefl _) (by unfold localBudget; ipra_ring)
    (.eqRefl _) (distance_mul_left_one hD p3Radius inner))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonrealEulerLocalFactorPerturbation
