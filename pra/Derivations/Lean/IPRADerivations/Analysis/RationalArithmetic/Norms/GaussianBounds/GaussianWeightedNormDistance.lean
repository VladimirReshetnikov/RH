import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianWeightedNormVariation
import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianRationalNormSquareTransport
import IPRADerivations.Analysis.RationalArithmetic.Distances.GaussianFractionDistance

/-! Compare weighted squared norms when both the weight and the
Gaussian rational can vary. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianWeightedNormDistance

open_ipra
open GaussianNaturalFraction (fraction fraction_bound fraction_embedding)
open GaussianNameArithmetic (product_distance)
open GaussianRationalDistanceOrder (distance_congr distance_radius_scale)
open GaussianRationalHorner (positive_product qmul)
open GaussianRationalMetric (bounded distanceBounded qnormSq)
open GaussianRationalNormSquareTransport (value actual_squared_norm)
open GaussianRationalSyntheticDivision (qmul_congr)
open RationalGaussianEmbedding (embed embed_multiply)
open GaussianWeightedNormVariation (weightedNorm)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

theorem weighted_as_product (z U V : PTm n) :
    Γ ⊢[PRAAx] embed (weightedNorm z U V) ≐
      qmul (embed (GaussianEuclideanDistanceName.fraction U V)) (value z) :=
  (embed_multiply (GaussianEuclideanDistanceName.fraction U V) (qnormSq z)).eqTrans
    (qmul_congr (.eqRefl _) (actual_squared_norm z).eqSymm)

theorem embedded_fraction_cap (A B C : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (cap : Γ ⊢[PRAAx] le A (C*B)) :
    Γ ⊢[PRAAx] bounded (embed (GaussianEuclideanDistanceName.fraction A B)) C one :=
  GaussianCoefficientNameBounds.bounded_radius_mono _ A B C one hB (le_refl one)
    (le_congr (Common.mul_one_right A).eqSymm (.eqRefl _) cap)
    (GaussianRationalReciprocal.bound_congr (fraction_embedding A B hB).eqSymm (.eqRefl _) (.eqRefl _)
      (fraction_bound A B hB))

/-- Crossing two positive native time ratios bounds the difference
between their reciprocals after accounting for the common lower endpoint. -/
theorem reciprocal_time_distance (U V X M W T K : PTm n)
    (hU : Γ ⊢[PRAAx] le one U) (hX : Γ ⊢[PRAAx] le one X) (hK : Γ ⊢[PRAAx] le one K)
    (floors : Γ ⊢[PRAAx] le V (T*U) ⋏ le M (T*X))
    (gap : Γ ⊢[PRAAx] U*M+W ≐ X*V) (width : Γ ⊢[PRAAx] le (K*W) (V*M)) :
    Γ ⊢[PRAAx] distanceBounded (fraction M X) (fraction V U) (T*T) K := by
  have clamp := le_trans width (Common.mul_le_mul floors.andE₁ floors.andE₂)
  refine GaussianFractionDistance.fraction_distance M X V U (T*T) K hX hU hK ?_ ?_
  · ipra_le 𝔞(K*W) + 𝔞(T*T*X*U) with 𝔞(K)*natEq gap
  · ipra_le sl clamp with 𝔞(K)*natEq gap

/-- The exact embedded squared norm has a distance bound with an
independent allowance for the weight and the Gaussian rational. -/
theorem weighted_distance (z w U V X M A B T C D E F : PTm n)
    (hU : Γ ⊢[PRAAx] le one U) (hX : Γ ⊢[PRAAx] le one X)
    (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] le one F)
    (early : Γ ⊢[PRAAx] le V (T*U))
    (hz : Γ ⊢[PRAAx] bounded z A one) (hw : Γ ⊢[PRAAx] bounded w B one)
    (near : Γ ⊢[PRAAx] distanceBounded z w C D)
    (time : Γ ⊢[PRAAx] distanceBounded (fraction M X) (fraction V U) E F) :
    Γ ⊢[PRAAx] distanceBounded (embed (weightedNorm z M X)) (embed (weightedNorm w V U))
      (E*D*(A*A)+T*(((A+B)*C)*F)) (F*D) := by
  let a := embed (GaussianEuclideanDistanceName.fraction M X)
  let b := embed (GaussianEuclideanDistanceName.fraction V U)
  have ht := embedded_fraction_cap V U T hU early
  have normZ := GaussianRationalNormSquareTransport.value_bound hz
  have valueNear := GaussianRationalNormSquareTransport.distance z w A B C D hD hz hw near
  have nearTime := distance_congr (fraction_embedding M X hX).eqSymm (fraction_embedding V U hU).eqSymm
    (.eqRefl _) (.eqRefl _) (distance_radius_scale hF hD time)
  have nearZ := distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (mul_comm D F)
    (distance_radius_scale hD hF valueNear)
  have product := product_distance a b (value z) (value w) (E*D) (((A+B)*C)*F) (F*D) (A*A) T
    (positive_product F D hF hD) nearTime nearZ normZ ht
  exact distance_congr (weighted_as_product z M X).eqSymm (weighted_as_product w V U).eqSymm
    (.eqRefl _) (.eqRefl _) product

#print axioms reciprocal_time_distance
#print axioms weighted_distance

end LeanProofs.IPRA.Analysis.GaussianWeightedNormDistance
