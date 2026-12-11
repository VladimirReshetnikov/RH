import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalLowerBounds
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.OrderTactics

/-! # Cleared Poisson bounds on the counted disk -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPoissonArithmetic

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (normSq normSq_eval scale)
open GaussianRootAlgebra (sub re_sub im_sub re_scale im_scale)
open GaussianRationalHorner (represents represents_rescale positive_product)
open GaussianRationalL1 (rawDen rawGaussian raw_den_positive raw_represents)
open GaussianRationalMetric (qnormSq bounded qnormSq_represents
  comparison_to_cleared comparison_of_cleared bounded_to_cleared)
open GaussianEuclideanDistanceName (fraction fraction_represents)
open RationalArgmin (rationalLE rationalLE_congr reflexive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem squared_identity (u v : PTm n) : Γ ⊢[PRAAx]
    num 42*normSq (sub u v)+num 7*normSq v ≐
      num 6*normSq u+normSq (sub (scale (num 7) v) (scale (num 6) u)) := by
  apply deriveNat
  ipra_simps; simp only [normSq_eval, re_sub, im_sub, re_scale, im_scale]; ipra_simps; ring

/-- Clear a common denominator E after multiplying both circle
coordinates by 15. The boundary radius is 14 and the query radius
is at most 12. The actual Poisson denominator has a positive gap. -/
theorem denominator_lower (u v E : PTm n)
    (hu : Γ ⊢[PRAAx] normSq u ≐ num 196*(E*E))
    (hv : Γ ⊢[PRAAx] le (normSq v) (num 144*(E*E))) :
    Γ ⊢[PRAAx] le (num 4*(E*E)) (normSq (sub u v)) :=
  RationalValueBounds.positive_cancel (Common.one_le_succ (num 41)) (le_of_add_le_add_right
    (show Γ ⊢[PRAAx] le (num 42*(num 4*(E*E))+num 7*normSq v) (num 42*normSq (sub u v)+num 7*normSq v)
      by ipra_le! with [hu, hv, squared_identity u v]))

/-- The original Harnack constant 13 bounds the cleared Poisson
numerator by 13 times its actual denominator. -/
theorem numerator_le_thirteen (u v E : PTm n)
    (hu : Γ ⊢[PRAAx] normSq u ≐ num 196*(E*E))
    (hv : Γ ⊢[PRAAx] le (normSq v) (num 144*(E*E))) :
    Γ ⊢[PRAAx] le (normSq u) (normSq v+num 13*normSq (sub u v)) :=
  RationalValueBounds.positive_cancel (Common.one_le_succ (num 41)) (le_of_add_le_add_right
    (show Γ ⊢[PRAAx] le (num 42*normSq u+num 49*normSq v) (num 42*(normSq v+num 13*normSq (sub u v))+num 49*normSq v)
      by ipra_le! with [hu, hv, squared_identity u v]))

def circleNumerator (u v : PTm n) : PTm n := scale (rawDen v) (rawGaussian u)
def queryNumerator (u v : PTm n) : PTm n := scale (rawDen u) (rawGaussian v)
def kernelDenominator (u v : PTm n) : PTm n := normSq (sub (circleNumerator u v) (queryNumerator u v))
def kernelNumerator (u v : PTm n) : PTm n := monus (normSq (circleNumerator u v)) (normSq (queryNumerator u v))
def kernel (u v : PTm n) : PTm n := fraction (kernelNumerator u v) (kernelDenominator u v)

/-- The radius hypotheses at the common denominator of the original points. -/
theorem cleared_radii (u v : PTm n)
    (hu : Γ ⊢[PRAAx] qnormSq u ≐ fraction (num 196) one)
    (hv : Γ ⊢[PRAAx] bounded v (num 12) one) :
    Γ ⊢[PRAAx] normSq (circleNumerator u v) ≐ num 196*((rawDen u*rawDen v)*(rawDen u*rawDen v)) ⋏
      le (normSq (queryNumerator u v)) (num 144*((rawDen u*rawDen v)*(rawDen u*rawDen v))) := by
  let E := rawDen u*rawDen v
  let U := circleNumerator u v
  let V := queryNumerator u v
  have hE : Γ ⊢[PRAAx] le one E := positive_product _ _ (raw_den_positive u) (raw_den_positive v)
  have squared := qnormSq_represents u U E hE (represents_rescale _ _ _ _ (raw_represents u))
  have target := fraction_represents (Γ := Γ) (num 196) one (le_refl one)
  exact .andI
    (le_antisymm
      (le_congr (one_mul (normSq U)) (.eqRefl _) (comparison_to_cleared _ _ (normSq U) (num 196) (E*E) one
        squared target (rationalLE_congr hu.eqSymm (.eqRefl _) (reflexive _))))
      (le_congr (mul_comm (E*E) (num 196)) (Common.mul_one_right _) (comparison_to_cleared _ _ (num 196) (normSq U) one (E*E)
        target squared (rationalLE_congr (.eqRefl _) hu.eqSymm (reflexive _)))))
    (le_congr (by ipra_ring) (by dsimp only [E]; ipra_ring) (bounded_to_cleared v V E (num 12) one hE (le_refl one)
      (GaussianRationalSyntheticDivision.rescale_to _ _ _ _ _ (raw_represents v) (mul_comm _ _)) hv))

/-- On the actual rational radius-14 circle and for a radius-12
query the computed Poisson denominator is positive and the coefficient
is at most 13. Both input points use their original rational codes. -/
theorem rational_kernel_bounds (u v : PTm n)
    (hu : Γ ⊢[PRAAx] qnormSq u ≐ fraction (num 196) one)
    (hv : Γ ⊢[PRAAx] bounded v (num 12) one) :
    Γ ⊢[PRAAx] le one (kernelDenominator u v) ⋏ rationalLE (kernel u v) (fraction (num 13) one) := by
  let E := rawDen u*rawDen v
  let U := circleNumerator u v
  let V := queryNumerator u v
  let D := kernelDenominator u v
  have hE : Γ ⊢[PRAAx] le one E := positive_product _ _ (raw_den_positive u) (raw_den_positive v)
  have rad := cleared_radii u v hu hv
  have hD : Γ ⊢[PRAAx] le one D := le_trans
    (positive_product _ _ (Common.one_le_succ (num 3)) (positive_product _ _ hE hE))
    (denominator_lower U V E rad.andE₁ rad.andE₂)
  exact .andI hD (comparison_of_cleared _ _ (kernelNumerator u v) (num 13) D one hD (le_refl one)
    (fraction_represents _ _ hD) (fraction_represents _ _ (le_refl one))
    (le_congr (one_mul _).eqSymm (.eqRefl _) (Order.monus_le_of_le_add (numerator_le_thirteen U V E rad.andE₁ rad.andE₂))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPoissonArithmetic
