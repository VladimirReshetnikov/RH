import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaPanelRefinement

/-! The pointwise quadrature error throughout an actual detector panel,
including independent rational encodings of its left and interior times. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaPanelIntegralBound

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (fraction fraction_order)
open GaussianRationalFiniteSum (sum_canonical)
open GaussianRationalL1 (rawDen raw_represents raw_den_positive nonnegative_of_representation)
open GaussianRationalMetric (qnormSq qnormSq_represents)
open GaussianRationalSyntheticBounds (add_monotone)
open RationalAlgebra (multiply_congr multiply_monotone_right)
open RationalArgmin (rationalLE rationalLE_congr reflexive transitive)
open RationalArithmetic (add multiply)
open RationalNonnegativePowers (fraction_congr)
open RationalSquareRootBounds (square)
open TwistThetaAmplitudes (unitAmplitudes)
open TwistThetaDetectorGrid (gridEnd panelCount panel_node_inside)
open TwistThetaOriginalTruncation (thetaSum)
open TwistThetaPanelIntegrand (detector_integrand_upper)
open TwistThetaPanelRefinement (refined_theta_distance)
open TwistThetaPanelSchedule (mesh precision integrand_error_paid)
open TwistThetaTruncationAtNode (lowerSample)
open TwistThetaTruncationGrid (rootScale)
open TwistThetaWeightedNormVariation (weightedNorm)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def panelMesh (N T z : PTm n) : PTm n := mesh N (num 4*rootScale T) z
def panelPrecision (N T : PTm n) : PTm n := precision N (num 4*rootScale T)

private theorem integrand_time_order (v U V A B : PTm n)
    (hU : Γ ⊢[PRAAx] le one U) (hA : Γ ⊢[PRAAx] le one A) (before : Γ ⊢[PRAAx] le (U*B) (A*V)) :
    Γ ⊢[PRAAx] rationalLE (weightedNorm v B A) (weightedNorm v V (U+zero)) := by
  have hE := raw_den_positive (Γ := Γ) v
  have hEE : Γ ⊢[PRAAx] le one (rawDen v*rawDen v) := by ipra_pos with [hE]
  have sign := nonnegative_of_representation (qnormSq v) _ _ hEE
    (qnormSq_represents v _ _ hE (raw_represents v))
  have order := fraction_order B A V U hA hU (le_congr (.eqRefl _) (mul_comm _ _) before)
  exact rationalLE_congr (.eqRefl _) (multiply_congr (fraction_congr (.eqRefl V) (add_zero U).eqSymm) (.eqRefl _))
    (multiply_monotone_right _ _ _ sign order)

/-- For any rational time `A/B` in a detector panel, the original finite
integrand is bounded by that panel's literal left contribution per unit
length, plus `1/2048`. The two original precisions can be chosen separately. -/
theorem original_integrand_on_detector_panel (f : PTm 2) (N T K panel prime A B j p q x z r : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hT : Γ ⊢[PRAAx] le one T) (hK : Γ ⊢[PRAAx] le one K)
    (hB : Γ ⊢[PRAAx] le one B) (inside : Γ ⊢[PRAAx] lt panel (panelCount K T))
    (left : Γ ⊢[PRAAx] le ((K+panel)*B) (A*(T*K)))
    (right : Γ ⊢[PRAAx] le (A*(T*K)) (succ (K+panel)*B))
    (meshPaid : Γ ⊢[PRAAx] le (panelMesh N T z) K) (hj : Γ ⊢[PRAAx] le j one)
    (clockP : Γ ⊢[PRAAx] le (panelPrecision N T) p) (clockQ : Γ ⊢[PRAAx] le (panelPrecision N T) q)
    (coef : Γ ⊢[PRAAx] unitAmplitudes f N x)
    (witness : Γ ⊢[PRAAx] rationalLE (square r) (weightedNorm (thetaSum f N (succ prime) A B j p x z) B A)) :
    let U := K+panel
    let V := T*K
    Γ ⊢[PRAAx] rationalLE r
      (add (multiply (lowerSample f N prime U V j q x z (rootScale T)) (fraction V U)) (fraction one (num 2048))) := by
  intro U V
  let H := rootScale T
  let J := num 4*H
  let W := monus (A*V) (U*B)
  let upper := thetaSum f N (succ prime) A B j p x z
  let fixed := multiply (lowerSample f N prime U V j q x z H) (fraction V U)
  have hU : Γ ⊢[PRAAx] le one U := by ipra_pos with [hK] using [U]
  have hV : Γ ⊢[PRAAx] le one V := by ipra_pos with [hT, hK] using [V]
  have hH : Γ ⊢[PRAAx] le one H := by ipra_pos with [hT] using [H, rootScale]
  have hJ : Γ ⊢[PRAAx] le one J := by ipra_pos with [hH] using [J]
  have hUB : Γ ⊢[PRAAx] le one (U*B) := by ipra_pos with [hU, hB]
  have hA : Γ ⊢[PRAAx] le one A := Common.one_le_of_pos (DiophantineNumberTheory.Coprime.pos_of_eq_mul
    (Common.pos_of_one_le (le_trans hUB left)) (mul_comm A V))
  have fit : Γ ⊢[PRAAx] le (succ U) (num 16*V) :=
    le_congr (.eqRefl _) (by dsimp only [V, gridEnd]; ipra_ring) (panel_node_inside K T panel hT inside)
  have high : Γ ⊢[PRAAx] le A (num 16*B) := Common.mul_cancel_le hV
    (le_congr (mul_comm _ _) (by ipra_ring) (le_trans right (mul_le_mul_right B fit)))
  have gap : Γ ⊢[PRAAx] U*B+W ≐ A*V := (eq_add_of_le left).eqSymm
  have contained : Γ ⊢[PRAAx] le W B := le_of_add_le_add_right (c := U*B)
    (le_congr (gap.eqSymm.eqTrans (add_comm (U*B) W)) ((succ_mul U B).eqTrans (add_comm (U*B) B)) right)
  have width : Γ ⊢[PRAAx] le (mesh N J z*W) (V*B) := le_trans (Common.mul_le_mul meshPaid contained)
    (mul_le_mul_right B (le_congr (one_mul K) (.eqRefl _) (mul_le_mul_right K hT)))
  have near := refined_theta_distance f N J prime U V A B W j p q x z hN hJ hV hB hj high
    gap width clockP clockQ coef
  have floor : Γ ⊢[PRAAx] le V (T*U) := mul_le_mul_left T (le_add_right K panel)
  have bound := detector_integrand_upper f N prime U zero V T j q x z H upper (num 3) J r hV hT hH hJ
    floor (sum_canonical _ _ _) near (transitive witness (integrand_time_order upper U V A B hU hA left))
  have pay := fraction_order (num 3) J one H hJ hH (by ipra_le! using [J])
  exact transitive bound (add_monotone fixed fixed _ _ (reflexive fixed) (integrand_error_paid T _ hT pay))

#print axioms original_integrand_on_detector_panel

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaPanelIntegralBound
