import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOddFejerCesaro
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOddModeEstimate
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOddModePhase
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryDualKernel

/-! Evaluate the two orientations of a signed mode pair on the original
conductor. Both branches use the same positive-frequency Gaussian model. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOddModePairs

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterAdditiveGram (frequency)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEulerExponentCompactBounds (negative_distance)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_same distance_triangle_same)
open GaussianRationalHorner (qmul qzero positive_product)
open GaussianRationalMetric (distanceBounded qnegative qsub)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qmul_zero_right qmul_congr qsub_congr)
open RetainedCharacterDyadicRadius (phaseClock)
open TwistThetaCyclicFourierShift (shiftPhase)
open TwistThetaNativeClassParity (negativeIndex)
open TwistThetaOddFejerCesaro (matrix matrix_at differenceBody difference_at)
open TwistThetaOddModeEstimate (positive_coefficient)
open TwistThetaOddModePhase (mode_bound positive_phase negative_phase complement_address)
open TwistThetaOddPeriodizedFourierFold (coefficient subst_data)
open TwistThetaOrdinaryDualKernel (phaseDifference)
open TwistThetaPeriodizedFourierFold (mode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def phaseData (p F r z : PTm n) : PTm n := pairVector 3 ![p,F,r,z]
ipra_subst phaseData [pairVector, subst_pairT]

private def modeTerm (f : PTm 2) (reverse : Bool) : PTm 5 :=
  let i := if reverse then var 0 else negativeIndex (var 2) (var 0)
  qmul (mode (var 1) (var 2) i (var 3)) (inst2 f (var 0) (var 4))

def branch (f : PTm 2) (reverse : Bool) : PTm 2 :=
  Syn.subst (Matrix.vecCons (var 0) (pairVectorField 3 (var 1))) (modeTerm f reverse)

theorem branch_at (f : PTm 2) (reverse : Bool) (p F r z j : PTm n) :
    Γ ⊢[PRAAx] inst2 (branch f reverse) j (phaseData p F r z) ≐
      qmul (mode p F (if reverse then j else negativeIndex F j) r) (inst2 f j z) := by
  change Γ ⊢[PRAAx] Syn.subst ![j, phaseData p F r z] (branch f reverse) ≐ _
  have read := subst_pairVector_eq (Γ := Γ) (modeTerm f reverse) j ![p,F,r,z]
  cases reverse <;>
    simpa [branch, phaseData, modeTerm, TwistThetaPeriodizedFourierFold.subst_mode,
      TwistThetaNativeClassParity.subst_negativeIndex, subst_inst2] using read

theorem branch_zero (f : PTm 2) (reverse : Bool) (p F r z : PTm n) (vanish : Γ ⊢[PRAAx] inst2 f zero z ≐ qzero) :
    Γ ⊢[PRAAx] inst2 (branch f reverse) zero (phaseData p F r z) ≐ qzero :=
  (branch_at f reverse p F r z zero).eqTrans ((qmul_congr (.eqRefl _) vanish).eqTrans (qmul_zero_right _))

theorem signed_at (f : PTm 2) (p F r z i : PTm n) :
    Γ ⊢[PRAAx] inst2 (differenceBody (branch f false) (branch f true)) i (phaseData p F r z) ≐
      qmul (phaseDifference F p r (succ i)) (inst2 f (succ i) z) := by
  rw [difference_at]
  refine (qsub_congr (branch_at f false p F r z (succ i)) (branch_at f true p F r z (succ i))).eqTrans ?_
  simp only [Bool.false_eq_true, ↓reduceIte]
  unfold phaseDifference mode
  ipra_gauss_eq

def modelRows (f : PTm 2) (p q t c d P J K z : PTm n) : Fm PTm n :=
  let sh := fun v : PTm n => Syn.shift v
  .all (le (var 0) (sh J) ⟶ distanceBounded (coefficient (sh p) (sh q) (sh c) (sh d) (sh P) (var 0) (sh K))
    (inst2 f (var 0) (sh z)) one ((two*sh J)*unit (sh t)))
ipra_subst modelRows [coefficient, subst_data, Syn.subst_shift, Syn.shift_subst, unit]

private theorem model_at (f : PTm 2) (p q t c d P J K z j : PTm n)
    (models : Γ ⊢[PRAAx] modelRows f p q t c d P J K z) (hj : Γ ⊢[PRAAx] le j J) :
    Γ ⊢[PRAAx] distanceBounded (coefficient p q c d P j K) (inst2 f j z) one ((two*J)*unit t) := by
  ipra_specialize models at j as row with [hj] using [modelRows, coefficient, subst_data]
  exact row

theorem pair_match (f : PTm 2) (p q t c d P J K F u r z a b : PTm n)
    (hJ : Γ ⊢[PRAAx] le one J) (small : Γ ⊢[PRAAx] le J P)
    (hF : Γ ⊢[PRAAx] le one F) (hu : Γ ⊢[PRAAx] le one u) (size : Γ ⊢[PRAAx] P ≐ F*u)
    (hr : Γ ⊢[PRAAx] le r F) (ha : Γ ⊢[PRAAx] le a J) (hb : Γ ⊢[PRAAx] le b J)
    (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d) (hp : Γ ⊢[PRAAx] le (phaseClock zero) p)
    (range : Γ ⊢[PRAAx] le (TwistThetaOddFejerFunding.head t d) K)
    (hour : Γ ⊢[PRAAx] le (GaussianFourierOddPeriodizationTail.clockCost c K) (unit q))
    (vanish : Γ ⊢[PRAAx] inst2 f zero z ≐ qzero) (models : Γ ⊢[PRAAx] modelRows f p q t c d P J K z) :
    Γ ⊢[PRAAx] distanceBounded
      (qmul (shiftPhase p P (frequency P a b) (r*u)) (coefficient p q c d P (frequency P a b) K))
      (inst3 (matrix (branch f false) (branch f true)) a b (phaseData p F r z)) (num 4) ((two*J)*unit t) := by
  let D := (two*J)*unit t
  have hD : Γ ⊢[PRAAx] le one D :=
    positive_product _ _ (positive_product _ _ Common.one_le_two hJ) (unit_positive t)
  have hP := le_trans hJ small
  have room := le_trans hb small
  have hphase := mode_bound p P (frequency P a b) (monus P (r*u)) hP hp
  rw [matrix_at]
  ipra_rcases le_total b a as up | down with [hD, hP, hJ, small, hF, hu, size, hr, ha, hb, hc, hd, room,
    range, hour, vanish, models, hphase]
  · let j := monus a b
    have hj := le_trans (Common.monus_le_self a b) ha
    have row := model_at f p q t c d P J K z j models hj
    have approx := distance_mul_left_one hD hphase
      (distance_congr (positive_coefficient p q c d P a b K hP room up).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) row)
    have z₀ := (congrInst2 (branch f true) up (.eqRefl (phaseData p F r z))).eqTrans
      (branch_zero f true p F r z vanish)
    have a₁ := (branch_at f false p F r z j).eqTrans
      (qmul_congr (positive_phase p P F u a b r hF hu size hr room up).eqSymm (.eqRefl _))
    have read := (qsub_congr a₁ z₀).eqTrans
      (GaussianRationalReconstruction.qsub_zero_right _ (GaussianRationalHorner.qmul_canonical _ _))
    exact distance_congr (.eqRefl _) read.eqSymm (.eqRefl _) (.eqRefl _)
      (distance_radius_mono_same hD (by ipra_le 2) approx)
  · let j := monus b a
    have hj := le_trans (Common.monus_le_self b a) hb
    have row := model_at f p q t c d P J K z j models hj
    have near := TwistThetaOddModeEstimate.complement_paid p q t c d P J j K hc hd hJ small hj range hour
    have code := complement_address P a b room down
    have read : le a b :: Γ ⊢[PRAAx] coefficient p q c d P (frequency P a b) K ≐ coefficient p q c d P (monus P j) K := by
      ipra_congr (coefficient (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) : PTm 7)
        with [.eqRefl p, .eqRefl q, .eqRefl c, .eqRefl d, .eqRefl P, code, .eqRefl K] using [coefficient, subst_data]
    have close := distance_triangle_same _ _ _ _ _ _ hD near (negative_distance _ _ _ _ hD row)
    have approx := distance_mul_left_one hD hphase
      (distance_congr read.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) close)
    have z₀ := (congrInst2 (branch f false) down (.eqRefl (phaseData p F r z))).eqTrans
      (branch_zero f false p F r z vanish)
    have b₁ := (branch_at f true p F r z j).eqTrans
      (qmul_congr (negative_phase p P F u a b r hF hu size hr room down).eqSymm (.eqRefl _))
    refine distance_congr (.eqRefl _) ?_ (by ipra_ring) (.eqRefl _) approx
    exact ((qsub_congr z₀ b₁).eqTrans (by unfold shiftPhase; ipra_gauss_eq)).eqSymm

#print axioms signed_at
#print axioms pair_match

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOddModePairs
