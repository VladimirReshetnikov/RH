import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaEvenModeAssembly
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOddModeDecay

/-! The positive and negative frequency rows in the even transform
share a Gaussian factor. The two phases need no symmetry assumption. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaEvenModeDecay

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianFourierGaussianRecurrence (gaussian)
open GaussianFourierModeDecay (fourier_inverse_square)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (positive_product qmul qadd)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalReciprocal (bound_congr bounded_product_one_left)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open GaussianReciprocalSquareInterval (scaledRowsBoundedOn)
open MetricTactics (bounded_sum_same)
open QSumTactics (qsum_distance_add_same)
open RetainedCharacterDyadicRadius (phaseClock)
open TwistThetaEvenModeAssembly (mean)
open TwistThetaEvenModeCesaro (opposite sum_at)
open TwistThetaNativeClassParity (negativeIndex)
open TwistThetaOddCesaroPrefix (mean_to_prefix)
open TwistThetaOddFejerCesaro (differenceBody)
open TwistThetaOddModePairs (phaseData subst_phaseData branch branch_at)
open TwistThetaOddModePhase (mode_bound)
open TwistThetaPeriodizedCofinalModels (body data subst_data model_at)
open TwistThetaPeriodizedFourierFold (mode subst_mode)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk _ t)

def phaseSum (F p r j : PTm n) : PTm n := qadd (mode p F j r) (mode p F (negativeIndex F j) r)
ipra_subst phaseSum [subst_mode, TwistThetaNativeClassParity.subst_negativeIndex]

def row : PTm 2 := differenceBody (branch body false) (opposite (branch body true))

def modelPrefix (p F r N z : PTm n) : PTm n :=
  let x := phaseData p F r z
  qadd (inst2 (branch body true) zero x) (sum row N x)

theorem phase_bound (p F r j : PTm n)
    (hF : Γ ⊢[PRAAx] le one F) (hp : Γ ⊢[PRAAx] le (phaseClock zero) p) :
    Γ ⊢[PRAAx] bounded (phaseSum F p r j) (num 4) one :=
  bound_congr (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (bounded_sum_same (le_refl one) (mode_bound p F j r hF hp)
      (mode_bound p F (negativeIndex F j) r hF hp))

theorem row_at (p q F r e b c d Z i : PTm n) :
    Γ ⊢[PRAAx] inst2 row i (phaseData p F r (data q e b c d Z)) ≐
      qmul (phaseSum F p r (succ i)) (gaussian q (e*succ i) b c d Z) := by
  let z := data q e b c d Z
  have read := sum_at (Γ := Γ) (branch body false) (branch body true) i (phaseData p F r z)
  have pos := branch_at (Γ := Γ) body false p F r z (succ i)
  have neg := branch_at (Γ := Γ) body true p F r z (succ i)
  refine (read.eqTrans (qadd_congr pos neg)).eqTrans ?_
  refine Prf.eqTrans ?_ (qmul_congr (.eqRefl _) (model_at q e b c d Z (succ i)))
  simp only [Bool.false_eq_true, ↓reduceIte, phaseSum, z]
  ipra_gauss_eq

private theorem rows_bounded (p q F r e b c d Z J A B : PTm n)
    (hF : Γ ⊢[PRAAx] le one F) (hp : Γ ⊢[PRAAx] le (phaseClock zero) p)
    (hb : Γ ⊢[PRAAx] le one b) (low : Γ ⊢[PRAAx] le b e)
    (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d)
    (hour : Γ ⊢[PRAAx] le (two*d*(J*J)) (unit q))
    (amplitude : Γ ⊢[PRAAx] bounded Z A one) (paid : Γ ⊢[PRAAx] le (num 32*A*c) (B*d)) :
    Γ ⊢[PRAAx] scaledRowsBoundedOn row zero J B one (phaseData p F r (data q e b c d Z)) := by
  unfold scaledRowsBoundedOn
  ipra_enter [hi] with [hF, hp, hb, low, hc, hd, hour, amplitude, paid] using
    [Syn.shift, subst_data, subst_phaseData, unit, phaseClock, CharacterRootPhaseCutoffs.phasePrecisionFloor]
  ipra_scope i sh Δ shifting [p, q, F, r, e, b, c, d, Z, J, A, B]
  let j := succ i
  have hj : Δ ⊢[PRAAx] le one j := Common.one_le_succ _
  have hD : Δ ⊢[PRAAx] le one (d'*(j*j)) := positive_product _ _ hd (positive_product _ _ hj hj)
  have raw := fourier_inverse_square q' e' b' j J' c' d' Z' A' hb low hc hd hj hi hour amplitude
  have both := bounded_product_one_left hD (phase_bound p' F' r' j hF hp) raw
  have small : Δ ⊢[PRAAx] le (num 32*A'*c') (B'*d') := paid
  have bound := bounded_radius_mono _ _ _ B' (j*j) hD (positive_product _ _ hj hj)
    (by ipra_le (𝔞 j)^2*sl small) both
  exact bound_congr (row_at p' q' F' r' e' b' c' d' Z' i).eqSymm (.eqRefl _) (by unfold j; ipra_ring) bound

theorem unweighted (p q F r e b c d Z t J N A B : PTm n)
    (hF : Γ ⊢[PRAAx] le one F) (hp : Γ ⊢[PRAAx] le (phaseClock zero) p)
    (hb : Γ ⊢[PRAAx] le one b) (low : Γ ⊢[PRAAx] le b e)
    (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d)
    (hour : Γ ⊢[PRAAx] le (two*d*(J*J)) (unit q))
    (amplitude : Γ ⊢[PRAAx] bounded Z A one) (paid : Γ ⊢[PRAAx] le (num 32*A*c) (B*d))
    (hN : Γ ⊢[PRAAx] le one N) (before : Γ ⊢[PRAAx] le N J)
    (tail : Γ ⊢[PRAAx] le (B*unit t) N) (early : Γ ⊢[PRAAx] le (two*N*N*B*unit t) J) :
    let z := data q e b c d Z
    Γ ⊢[PRAAx] distanceBounded (mean body p F r J z) (modelPrefix p F r N z) two (unit t) := by
  intro z
  have rows := rows_bounded p q F r e b c d Z J A B hF hp hb low hc hd hour amplitude paid
  have near := mean_to_prefix (branch body false) (opposite (branch body true)) t J N B (phaseData p F r z)
    rows hN before tail early
  have fixed := distance_refl_zero (Γ := Γ) (inst2 (branch body true) zero (phaseData p F r z)) (unit t) (unit_positive t)
  exact distance_congr (.eqRefl _) (.eqRefl _) (zero_add _) (.eqRefl _)
    (qsum_distance_add_same (unit_positive t) fixed near)

#print axioms row_at
#print axioms unweighted

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaEvenModeDecay
