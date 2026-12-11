import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOddModeModels
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaFrozenGaussianTails

/-! The signed odd modes inherit an inverse-square majorant from
the second exponential monomial. The coefficient of this majorant
is independent of the square-root and Fourier clocks. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOddModeDecay

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit bounded_radius_mono)
open GaussianDominantPairAlgebra (radius_bounded)
open GaussianEulerDecayFactorBounds (fraction_is_radius_point)
open GaussianFourierCofinalOddTransform (oddGaussian)
open GaussianFourierOddPeriodizationTail (clockCost subst_clockCost weight_decay)
open GaussianFourierPhasePoint (point_bound)
open GaussianRationalHorner (positive_product qmul)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr bounded_product)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalSquareInterval (scaledRowsBoundedOn)
open MetricTactics (bounded_difference_same)
open RetainedCharacterDyadicRadius (phaseClock)
open TwistThetaFrozenGaussianMass (numerator denominator)
open TwistThetaFrozenGaussianTails (massCap)
open TwistThetaNativeClassParity (negativeIndex)
open TwistThetaOddFejerCesaro (differenceBody)
open TwistThetaOddModeModels (body model_at)
open TwistThetaOddModePairs (phaseData subst_phaseData branch signed_at)
open TwistThetaOddModePhase (mode_bound)
open TwistThetaOrdinaryDualKernel (phaseDifference)
open TwistThetaPeriodizedCofinalModels (data subst_data)
open TwistThetaSqrtPiSnapshot (rootNumerator rootDenominator root_range)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk _ t)

def row : PTm 2 := differenceBody (branch body false) (branch body true)

def cap (F L : PTm n) : PTm n := num 768*massCap L*(num 4*(F*F))

theorem cap_pays (h F U V L : PTm n) (range : Γ ⊢[PRAAx] le U (F*V)) :
    let a := numerator h U
    let b := denominator h V
    Γ ⊢[PRAAx] le (num 768*massCap L*(a*a)) (cap F L*(b*b)) := by
  intro a b
  have roots := (root_range (Γ := Γ) h).andE₂
  have ratio : Γ ⊢[PRAAx] le a (two*F*b) := by
    dsimp only [a, b, numerator, denominator]
    ipra_le 2*𝔞 (rootDenominator h)*sl range+𝔞 U*sl roots
  exact le_congr (.eqRefl _) (by unfold cap; ipra_ring) (mul_le_mul_left _ (sq_le_sq ratio))

theorem phase_bound (p F r j : PTm n)
    (hF : Γ ⊢[PRAAx] le one F) (hp : Γ ⊢[PRAAx] le (phaseClock zero) p) :
    Γ ⊢[PRAAx] bounded (phaseDifference F p r j) (num 4) one :=
  bound_congr (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (bounded_difference_same (le_refl one) (mode_bound p F (negativeIndex F j) r hF hp)
      (mode_bound p F j r hF hp))

theorem row_at (p q F r e b c d Z i : PTm n) :
    Γ ⊢[PRAAx] inst2 row i (phaseData p F r (data q e b c d Z)) ≐
      qmul (phaseDifference F p r (succ i)) (oddGaussian q (e*succ i) b c d Z) :=
  (signed_at body p F r (data q e b c d Z) i).eqTrans
    (qmul_congr (.eqRefl _) (model_at q e b c d Z (succ i)))

theorem signed_decay (p q F r e b c d Z j J A B : PTm n)
    (hF : Γ ⊢[PRAAx] le one F) (hp : Γ ⊢[PRAAx] le (phaseClock zero) p)
    (hb : Γ ⊢[PRAAx] le one b) (low : Γ ⊢[PRAAx] le b e) (high : Γ ⊢[PRAAx] le e (num 8*b))
    (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d)
    (hj : Γ ⊢[PRAAx] le one j) (range : Γ ⊢[PRAAx] le j J)
    (hour : Γ ⊢[PRAAx] le (clockCost d J) (unit q))
    (amplitude : Γ ⊢[PRAAx] bounded Z A one) (paid : Γ ⊢[PRAAx] le (num 768*A*c) (B*d)) :
    Γ ⊢[PRAAx] bounded (qmul (phaseDifference F p r j) (oddGaussian q (e*j) b c d Z)) B (j*j) := by
  let E := d*(j*j)
  have hE : Γ ⊢[PRAAx] le one (E*E) := by ipra_pos with [hd, hj] using [E]
  have hC := positive_product (Γ := Γ) two c Common.one_le_two hc
  have decay := weight_decay q (e*j) b d (num 4*c) j J hb hd (by ipra_pos with [hc]) hj
    (le_congr (mul_comm _ _) (.eqRefl _) (mul_le_mul_right j low)) range hour
  have mass := bounded_product _ _ _ _ _ _ (le_refl one) hE amplitude decay
  have ratio := bound_congr (fraction_is_radius_point d _ hC).eqSymm (.eqRefl _) (.eqRefl _) (radius_bounded d _ hC)
  have phase := point_bound false (e*j) b (num 8*j) one hb (le_refl _) (by ipra_le 𝔞 j*sl high)
  have slope := bounded_product _ _ _ _ _ _ hC (le_refl _) ratio phase
  have raw := bounded_product _ _ _ _ _ _ (positive_product _ _ hC (le_refl _))
    (positive_product _ _ (le_refl _) hE) slope mass
  have result := bounded_product _ _ _ _ _ _ (le_refl one) (by ipra_pos with [hC, hE])
    (phase_bound p F r j hF hp) raw
  refine bounded_radius_mono _ _ _ _ _ (by ipra_pos with [hC, hE]) (positive_product _ _ hj hj) ?_ result
  unfold E
  ipra_le 2*𝔞 c*𝔞 d*(𝔞 j)^3*(sl paid+𝔞 B*𝔞 d*sl hj)

theorem rows_bounded (p q F r e b c d Z J A B : PTm n)
    (hF : Γ ⊢[PRAAx] le one F) (hp : Γ ⊢[PRAAx] le (phaseClock zero) p)
    (hb : Γ ⊢[PRAAx] le one b) (low : Γ ⊢[PRAAx] le b e) (high : Γ ⊢[PRAAx] le e (num 8*b))
    (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d)
    (hour : Γ ⊢[PRAAx] le (clockCost d J) (unit q))
    (amplitude : Γ ⊢[PRAAx] bounded Z A one) (paid : Γ ⊢[PRAAx] le (num 768*A*c) (B*d)) :
    Γ ⊢[PRAAx] scaledRowsBoundedOn row zero J B one (phaseData p F r (data q e b c d Z)) := by
  unfold scaledRowsBoundedOn
  ipra_enter [hi] with [hF, hp, hb, low, high, hc, hd, hour, amplitude, paid] using
    [Syn.shift, subst_data, subst_phaseData, subst_clockCost, unit, phaseClock, CharacterRootPhaseCutoffs.phasePrecisionFloor]
  ipra_scope i sh Δ shifting [p, q, F, r, e, b, c, d, Z, J, A, B]
  have decay := signed_decay p' q' F' r' e' b' c' d' Z' (succ i) J' A' B'
    hF hp hb low high hc hd (Common.one_le_succ _) hi hour amplitude paid
  exact bound_congr (row_at p' q' F' r' e' b' c' d' Z' i).eqSymm (.eqRefl _) (by ipra_ring) decay

#print axioms cap_pays
#print axioms rows_bounded

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOddModeDecay
