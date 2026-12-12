import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealWeightedModel
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ReferenceModelReal
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaEvenGaussianOrder
import IPRADerivations.Analysis.RationalArithmetic.Distances.MetricTactics

/-! Uniform bounds of the weighted real model for exponents at most
one, including the left limit and the value at one. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealWeightedBudget

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianDominantPairAlgebra (radiusPoint radius_congr radius_one radius_represents)
open GaussianRationalHorner (ofGaussian_canonical)
open GaussianPositiveRealArithmetic (positive positive_congr positive_from_representation positive_multiply)
open GaussianRationalLowerBounds (lower inverse_bound)
open GaussianRationalMetric (bounded qsub qsub_canonical)
open GaussianRationalReciprocal (qone qone_bounded)
open GaussianRationalSyntheticDivision (qsub_congr)
open ReferenceModelReal (unit_interval)
open RHContourRealModelReference (anchor)
open RHContourRealWeightedModel (weight explicit)

open private positive_radius_difference from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaEvenGaussianOrder

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem positive_radius (a B : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] positive (radiusPoint a B) :=
  positive_from_representation _ a B (ofGaussian_canonical _ _ hB) hB (radius_represents a B hB)

/-- Every rational exponent between zero and one makes the model
weight nonnegative. Both factors of s(1−s) are at most one. -/
theorem unit_signs (r0 z a B : PTm n) (hB : Γ ⊢[PRAAx] le one B) (ha : Γ ⊢[PRAAx] le a B)
    (read : Γ ⊢[PRAAx] qsub z r0 ≐ radiusPoint a B) :
    Γ ⊢[PRAAx] positive (qsub z r0) ⋏ positive (qsub qone (qsub z r0)) := by
  have order : Γ ⊢[PRAAx] le (a*one) (one*B) := by ipra_le! with [ha]
  have complement := (qsub_congr radius_one.eqSymm read).eqTrans
    ((positive_radius_difference one one a B (le_refl _) hB order).eqTrans
      (radius_congr (congrMonus (one_mul B) (Common.mul_one_right a)) (one_mul B)))
  exact .andI (positive_congr read.eqSymm (positive_radius a B hB))
    (positive_congr complement.eqSymm (positive_radius (monus B a) B hB))

theorem bounds (K rb f r0 Ru Rt z F M R : PTm n)
    (hR : Γ ⊢[PRAAx] le one R)
    (hSf : Γ ⊢[PRAAx] positive f) (hF : Γ ⊢[PRAAx] bounded f F one)
    (hS : Γ ⊢[PRAAx] positive (qsub z r0)) (hS₁ : Γ ⊢[PRAAx] positive (qsub qone (qsub z r0)))
    (hK : Γ ⊢[PRAAx] bounded K M one) (hκ : Γ ⊢[PRAAx] bounded (anchor f r0 Ru Rt) M one)
    (hβ : Γ ⊢[PRAAx] lower (qsub z rb) one R) :
    Γ ⊢[PRAAx] positive (weight f r0 z) ⋏ bounded (weight f r0 z) F one ⋏
      bounded (explicit K rb f r0 Ru Rt z) (F*(M*R)+(one+F*M)) one := by
  let s := qsub z r0
  have space := unit_interval s (qsub_canonical _ _) hS hS₁
  have pos : Γ ⊢[PRAAx] positive (weight f r0 z) :=
    positive_multiply f _ hSf (positive_multiply s _ hS hS₁)
  have wBound : Γ ⊢[PRAAx] bounded (weight f r0 z) F one := by
    ipra_bound_arith with [hF,space.1,space.2] using [weight,s]
  have hInv := inverse_bound (qsub z rb) one R (le_refl _) hR hβ
  exact .andI pos (.andI wBound (by
    ipra_bound_arith with [wBound,hK,hInv,qone_bounded,hF,hκ,space.1] using [explicit,s]))

#print axioms unit_signs
#print axioms bounds

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealWeightedBudget
