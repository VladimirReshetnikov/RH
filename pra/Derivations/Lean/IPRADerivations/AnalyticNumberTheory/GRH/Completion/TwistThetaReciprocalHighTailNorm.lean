import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianWeightedNormVariation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaDetectorPanelMass

/-! The high reflected theta tail can bound the original unscaled
low-time Mellin rows directly. No reciprocal quadrature at zero is
needed, since the original right-endpoint observation is positive. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaReciprocalHighTailNorm

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (fraction fraction_order fraction_represents)
open GaussianRationalL1 (nonnegative_of_representation)
open GaussianRationalMetric (qnormSq bounded)
open GaussianRationalSyntheticBounds (add_monotone)
open RationalAlgebra (multiply_associative multiply_congr add_congr)
open RationalArgmin (rationalLE rationalLE_congr reflexive transitive)
open RationalArithmetic (add multiply multiply_monotone)
open RationalConvexClockRescale (fraction_rescale)
open RationalNonnegativePowers (fraction_congr fraction_multiply)
open TwistThetaDetectorPanelMass (add_fraction_same)
open GaussianWeightedNormVariation (weightedNorm)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem reciprocal_weight_read (v b V : PTm n) (hb : Γ ⊢[PRAAx] le one b) (hV : Γ ⊢[PRAAx] le one V) :
    Γ ⊢[PRAAx] multiply (fraction (V*V) (b*b)) (weightedNorm v b V) ≐ weightedNorm v V b := by
  let r := fraction (V*V) (b*b)
  let s := b*V
  have hbb : Γ ⊢[PRAAx] le one (b*b) := by ipra_pos with [hb]
  have hs : Γ ⊢[PRAAx] le one s := by ipra_pos with [hb, hV] using [s]
  have read : Γ ⊢[PRAAx] multiply r (fraction b V) ≐ fraction V b :=
    (fraction_multiply (V*V) (b*b) b V hbb hV).eqTrans
      ((fraction_congr (by dsimp only [s]; ipra_ring) (by dsimp only [s]; ipra_ring)).eqTrans
        (fraction_rescale V b s hb hs))
  exact (multiply_associative r (fraction b V) (qnormSq v)).eqSymm.eqTrans (multiply_congr read (.eqRefl _))

private theorem high_weighted_upper (w K V : PTm n)
    (hK : Γ ⊢[PRAAx] le one K) (hV : Γ ⊢[PRAAx] le one V) (tail : Γ ⊢[PRAAx] le (num 16*K) V)
    (cap : Γ ⊢[PRAAx] bounded w (two*(K*K)) (V*V)) :
    Γ ⊢[PRAAx] rationalLE (weightedNorm w V K) (fraction (K*K) (num 4*(V*V))) := by
  let C := two*(K*K)
  let D := V*V
  let q := fraction (C*C) (D*D)
  let r := fraction V K
  have hDD : Γ ⊢[PRAAx] le one (D*D) := by ipra_pos with [hV] using [D]
  have hDen : Γ ⊢[PRAAx] le one (K*(D*D)) := by ipra_pos with [hK, hDD]
  have hV4 : Γ ⊢[PRAAx] le one (num 4*(V*V)) := by ipra_pos with [hV]
  have sign := nonnegative_of_representation r V K hK (fraction_represents V K hK)
  have raw : Γ ⊢[PRAAx] rationalLE (multiply r (qnormSq w)) (multiply r q) :=
    multiply_monotone _ _ _ sign cap
  have read := fraction_multiply V K (C*C) (D*D) hK hDD
  have clear : Γ ⊢[PRAAx] le ((num 4*(V*V))*(V*(C*C))) ((K*K)*(K*(D*D))) :=
    le_congr (by dsimp only [C, D]; ipra_ring) (by dsimp only [D]; ipra_ring)
      (mul_le_mul_right (V*V*V*(K*K*K)) tail)
  exact transitive (rationalLE_congr (.eqRefl _) read raw)
    (fraction_order _ _ _ _ hDen hV4 clear)

set_option maxHeartbeats 650000 in
/-- At reflected time at least 16, the original Mellin observation is
bounded by P even at the first positive time node b=1/V. The independent
Poisson error has scaled allowance 1/(4V²), and the power error 1/4. -/
theorem original_high_tail_bound (q v w P b V E : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hb : Γ ⊢[PRAAx] le one b) (hV : Γ ⊢[PRAAx] le one V)
    (tail : Γ ⊢[PRAAx] le (num 16*(P*b)) V)
    (cap : Γ ⊢[PRAAx] bounded w (two*((P*b)*(P*b))) (V*V))
    (poisson : Γ ⊢[PRAAx] rationalLE (weightedNorm v b V) (add (weightedNorm w V (P*b)) E))
    (poissonPaid : Γ ⊢[PRAAx] rationalLE E (fraction one (num 4*(V*V))))
    (phase : Γ ⊢[PRAAx] rationalLE (qnormSq q) (add (weightedNorm v V b) (fraction one (num 4)))) :
    Γ ⊢[PRAAx] bounded q P one := by
  let K := P*b
  let D := num 4*(V*V)
  let s := fraction (K*K) D
  let r := fraction (V*V) (b*b)
  have hK : Γ ⊢[PRAAx] le one K := by ipra_pos with [hP, hb] using [K]
  have hKK : Γ ⊢[PRAAx] le one (K*K) := by ipra_pos with [hK]
  have hD : Γ ⊢[PRAAx] le one D := by ipra_pos with [hV] using [D]
  have hbb : Γ ⊢[PRAAx] le one (b*b) := by ipra_pos with [hb]
  have hScale : Γ ⊢[PRAAx] le one (two*(b*b)*(V*V)) := by ipra_pos with [hb, hV]
  have hFour : Γ ⊢[PRAAx] le one (num 4) := by ipra_pos
  have hTwo := Common.one_le_two (Γ := Γ)
  have hPP : Γ ⊢[PRAAx] le one (P*P) := by ipra_pos with [hP]
  have poissonSlack := transitive poissonPaid
    (fraction_order one D (K*K) D hD hD (le_congr (mul_comm one D) (.eqRefl _) (mul_le_mul_right D hKK)))
  have high := high_weighted_upper w K V hK hV tail cap
  have normalization := add_fraction_same (K*K) (K*K) D hD
  have low := transitive poisson (rationalLE_congr (.eqRefl _) normalization (add_monotone _ _ _ _ high poissonSlack))
  have factor := nonnegative_of_representation r _ _ hbb (fraction_represents _ _ hbb)
  have scaled := multiply_monotone r _ _ factor low
  have reduce : Γ ⊢[PRAAx] multiply r (fraction (K*K+K*K) D) ≐ fraction (P*P) two :=
    (fraction_multiply _ _ _ _ hbb hD).eqTrans
      ((fraction_congr (by dsimp only [K]; ipra_ring) (by dsimp only [D]; ipra_ring)).eqTrans
        (fraction_rescale (P*P) two (two*(b*b)*(V*V)) hTwo hScale))
  have lowPaid := rationalLE_congr (reciprocal_weight_read v b V hb hV) reduce scaled
  have first : Γ ⊢[PRAAx] fraction (P*P) two ≐ fraction (P*P*two) (num 4) :=
    ((fraction_congr (.eqRefl _) (by ipra_ring)).eqTrans (fraction_rescale (P*P) two two hTwo hTwo)).eqSymm
  have sumRead := (add_congr first (.eqRefl (fraction one (num 4)))).eqTrans
    (add_fraction_same (P*P*two) one (num 4) hFour)
  have final : Γ ⊢[PRAAx] rationalLE (add (fraction (P*P) two) (fraction one (num 4))) (fraction (P*P) one) :=
    rationalLE_congr sumRead.eqSymm (.eqRefl _) (fraction_order _ _ _ _ hFour (le_refl one) (by ipra_le! with [hPP]))
  have combined := transitive phase (transitive (add_monotone _ _ _ _ lowPaid (reflexive _)) final)
  exact rationalLE_congr (.eqRefl _) (fraction_congr (.eqRefl _) (one_mul one).eqSymm) combined

#print axioms original_high_tail_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaReciprocalHighTailNorm
