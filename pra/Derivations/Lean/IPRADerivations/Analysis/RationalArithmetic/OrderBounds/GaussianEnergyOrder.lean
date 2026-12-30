import IPRADerivations.Analysis.Exponential.PositiveAxis.FiniteEstimates.GaussianPositiveExponentialTermBound
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianNaturalFraction
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianNaturalCoordinate

/-! # Natural lower bounds after division on the nonnegative real axis

A bound by D times J before division gives a bound by J on the
actual product with the rational factor 1/D. The original Gaussian
input may use any representation. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianEnergyOrder

open_ipra

open GaussianDominantPairAlgebra (radiusPoint radius_congr radius_multiply)
open GaussianNaturalFraction (natural_radius radius_rescale)
open GaussianNaturalSampleLower (real_represents)
open GaussianPositiveExponentialProduct (real_product)
open GaussianPositiveExponentialTermBound (actual_positive_fraction)
open GaussianPositiveRealArithmetic (positive positive_natural)
open GaussianRationalHorner (qmul)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalSyntheticDivision (qmul_congr)
open RationalArgmin (rationalLE rationalLE_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem natural_order (J K : PTm n) (h : Γ ⊢[PRAAx] le J K) :
    Γ ⊢[PRAAx] rationalLE (fstT (naturalPoint J)) (fstT (naturalPoint K)) :=
  GaussianRationalMetric.comparison_of_cleared _ _ J K one one (le_refl _) (le_refl _)
    (real_represents J) (real_represents K)
    (le_congr (one_mul J).eqSymm (by ipra_ring) h)

theorem divide_multiple (J D : PTm n) (hd : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] qmul (radiusPoint one D) (naturalPoint (D*J)) ≐ naturalPoint J := by
  refine (qmul_congr (.eqRefl _) (natural_radius _)).eqTrans ?_
  refine (radius_multiply one D (D*J) one hd (le_refl one)).eqTrans ?_
  refine Prf.eqTrans ?_ ((radius_rescale J one D (le_refl one) hd).eqTrans (natural_radius J).eqSymm)
  exact radius_congr (by ipra_ring) (mul_comm D one)

theorem divided_lower (J D q : PTm n) (hd : Γ ⊢[PRAAx] le one D) (hq : Γ ⊢[PRAAx] positive q)
    (h : Γ ⊢[PRAAx] rationalLE (fstT (naturalPoint (D*J))) (fstT q)) :
    Γ ⊢[PRAAx] rationalLE (fstT (naturalPoint J)) (fstT (qmul (radiusPoint one D) q)) := by
  have ha := actual_positive_fraction one D hd
  have e := real_product (Γ := Γ) (radiusPoint one D) _ (positive_natural (D*J)).andE₁
  exact rationalLE_congr (e.eqSymm.eqTrans (congrFst (divide_multiple J D hd)))
    (real_product (radiusPoint one D) q hq.andE₁).eqSymm
    (RationalArithmetic.multiply_monotone _ _ _ ha.andE₂ h)

#print axioms natural_order
#print axioms divide_multiple
#print axioms divided_lower

end LeanProofs.IPRA.Analysis.GaussianEnergyOrder
