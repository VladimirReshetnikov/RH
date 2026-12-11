import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaWeightedNormVariation
import IPRADerivations.Analysis.Euler.PositiveAxis.PowerCharts.ImageGrids.Lattice.GaussianEulerPositivePowerChartImageWeights
import IPRADerivations.Analysis.Euler.Integration.Decay.Damping.GaussianEulerWeightedHalfDecay
import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianRationalNormSquareTransport

/-! Transfer a native complex theta distance to its detector
squared-norm observation, allowing time to vary independently. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaWeightedNormDistance

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianDominantPairAlgebra (radius_bounded)
open GaussianEulerDecayFactorBounds (fraction_is_radius_point)
open GaussianEulerDecayOrder (fraction_embedding)
open GaussianEulerExponentCompactBounds (fraction_bound)
open GaussianEulerPositivePowerChartImageWeights (fraction_difference)
open GaussianEulerWeightedHalfDecay (radius_rescale)
open GaussianNameArithmetic (product_distance)
open GaussianPositiveRationalLogarithm (fraction)
open GaussianRationalConjugation (point_bound)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_radius_scale distance_symmetric)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalNormSquareTransport (value actual_squared_norm)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr)
open RationalGaussianEmbedding (embed embed_multiply)
open TwistThetaWeightedNormVariation (weightedNorm)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem fraction_rescale (a b c : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hc : Γ ⊢[PRAAx] le one c) :
    Γ ⊢[PRAAx] fraction (a*c) (b*c) ≐ fraction a b :=
  (fraction_is_radius_point _ _ (positive_product b c hb hc)).eqTrans
    ((radius_rescale a b c hb hc).eqTrans (fraction_is_radius_point a b hb).eqSymm)

/-- Crossing two positive native time ratios bounds the difference
between their reciprocals after accounting for the common lower endpoint. -/
theorem reciprocal_time_distance (U V X M W T K : PTm n)
    (hU : Γ ⊢[PRAAx] le one U) (hX : Γ ⊢[PRAAx] le one X) (hK : Γ ⊢[PRAAx] le one K)
    (floors : Γ ⊢[PRAAx] le V (T*U) ⋏ le M (T*X))
    (gap : Γ ⊢[PRAAx] U*M+W ≐ X*V) (width : Γ ⊢[PRAAx] le (K*W) (V*M)) :
    Γ ⊢[PRAAx] distanceBounded (fraction M X) (fraction V U) (T*T) K := by
  let L := U*X
  have hL : Γ ⊢[PRAAx] le one L := positive_product U X hU hX
  have time : Γ ⊢[PRAAx] le (M*U) (V*X) :=
    le_congr (mul_comm _ _) (mul_comm _ _) (le_of_eq_add gap.eqSymm)
  have diff := fraction_difference (M*U) (V*X) L hL time
  have exactWidth : Γ ⊢[PRAAx] monus (V*X) (M*U) ≐ W :=
    Common.monus_of_eq ((mul_comm V X).eqTrans (gap.eqSymm.eqTrans (congrAdd (mul_comm U M) (.eqRefl W))))
  have scaledLate : Γ ⊢[PRAAx] fraction (M*U) L ≐ fraction M X :=
    (GaussianCompactRiemannName.fraction_congr _ _ _ _ (.eqRefl _) (mul_comm U X)).eqTrans
      (fraction_rescale M X U hX hU)
  have scaledEarly := fraction_rescale V U X hU hX
  have read := (qsub_congr scaledEarly scaledLate).eqSymm.eqTrans
    (diff.eqTrans (GaussianCompactRiemannName.fraction_congr _ _ _ _ exactWidth (.eqRefl _)))
  have near : Γ ⊢[PRAAx] distanceBounded (fraction V U) (fraction M X) W L :=
    bound_congr read.eqSymm (.eqRefl _) (.eqRefl _)
      (bound_congr (fraction_is_radius_point W L hL).eqSymm (.eqRefl _) (.eqRefl _) (radius_bounded W L hL))
  have clamps : Γ ⊢[PRAAx] le (K*W) ((T*T)*L) :=
    le_trans width (le_congr (.eqRefl _) (by dsimp only [L]; ipra_ring) (Common.mul_le_mul floors.andE₁ floors.andE₂))
  exact distance_radius_mono _ _ _ _ _ _ hL hK (le_congr (mul_comm K W) (.eqRefl _) clamps)
    (distance_symmetric _ _ W L hL near)

/-- The exact embedded squared norm has a distance bound with an
independent allowance for the time weight and the theta observation. -/
theorem weighted_distance (z w U V X M A B T C D E F : PTm n)
    (hU : Γ ⊢[PRAAx] le one U) (hX : Γ ⊢[PRAAx] le one X)
    (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] le one F)
    (early : Γ ⊢[PRAAx] le V (T*U))
    (hz : Γ ⊢[PRAAx] bounded z A one) (hw : Γ ⊢[PRAAx] bounded w B one)
    (near : Γ ⊢[PRAAx] distanceBounded z w C D)
    (time : Γ ⊢[PRAAx] distanceBounded (fraction M X) (fraction V U) E F) :
    Γ ⊢[PRAAx] distanceBounded (embed (weightedNorm z M X)) (embed (weightedNorm w V U))
      (E*D*(A*A)+T*(((A+B)*C)*F)) (F*D) := by
  let a := fraction M X
  let b := fraction V U
  have ht := fraction_bound V U T hU early
  have normZ : Γ ⊢[PRAAx] bounded (value z) (A*A) one :=
    GaussianRationalReciprocal.bounded_product_one hz (point_bound z A one (le_refl one) hz)
  have valueNear := GaussianRationalNormSquareTransport.distance z w A B C D hD hz hw near
  have nearTime := distance_radius_scale hF hD time
  have nearZ := distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (mul_comm D F)
    (distance_radius_scale hD hF valueNear)
  have product := product_distance a b (value z) (value w) (E*D) (((A+B)*C)*F) (F*D) (A*A) T
    (positive_product F D hF hD) nearTime nearZ normZ ht
  have new := (qmul_congr (fraction_embedding M X hX).eqSymm (actual_squared_norm z)).eqTrans (embed_multiply _ _).eqSymm
  have old := (qmul_congr (fraction_embedding V U hU).eqSymm (actual_squared_norm w)).eqTrans (embed_multiply _ _).eqSymm
  exact distance_congr new old (.eqRefl _) (.eqRefl _) product

#print axioms reciprocal_time_distance
#print axioms weighted_distance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaWeightedNormDistance
