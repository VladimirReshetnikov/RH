import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryUniformRight
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaReciprocalDetectorClock
import IPRADerivations.Foundations.PowerTactics

/-! The stored ordinary chart already pays the finer reciprocal detector
comparison at the fixed reflected coefficient cutoff. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryReciprocalMeshBudget

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open GaussianRationalHorner (positive_product)
open TwistThetaCommonChartMesh (common_denominator detectorRefinement multiplier)
open TwistThetaCommonChartSchedule (columns)
open TwistThetaDetectorGrid (meshFactor)
open TwistThetaGaussianShiftIdentity (piBound)
open TwistThetaLeftMellinFineCells (thetaRadius)
open TwistThetaOrdinaryRightMeshSchedule (accuracyDenominator cutoffDemand)
open TwistThetaOrdinaryUniformRight (uniformSchedule lowerTime upperTime)
open TwistThetaPanelSchedule (mesh slope)
open TwistThetaReciprocalDetectorClock (normClock)
open TwistThetaRightCutoffPayment (gridDemand)
open TwistThetaRightGridSchedule (meshDemand)
open TwistThetaTruncationGrid (coefficientCutoff)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem norm_clock_cap (t H : PTm n)
    (ht : Γ ⊢[PRAAx] le one t) (hH : Γ ⊢[PRAAx] le H (num 64)) :
    Γ ⊢[PRAAx] le (normClock t H) (num 65536*pw t (num 6)) := by
  let M := (t*t)*(t*t)*(t*t)
  have cubes : Γ ⊢[PRAAx] le (t*t*t) M := by
    unfold M
    have three : Γ ⊢[PRAAx] le one (t*t*t) := by ipra_pos with [ht]
    ipra_le! with [three]
  have factor : Γ ⊢[PRAAx] le ((t*t)*(thetaRadius t*thetaRadius t)+t*((thetaRadius t+thetaRadius t)*num 3)) (num 16*M) := by
    ipra_le! with [cubes] using [thetaRadius, M]
  have read : Γ ⊢[PRAAx] M ≐ pw t (num 6) := by unfold M; ipra_pow_eq
  exact le_congr (.eqRefl _) ((by ipra_ring : Γ ⊢[PRAAx] (num 16*M)*(num 64*num 64) ≐ num 65536*M).eqTrans
      (congrMul (.eqRefl _) read)) (Common.mul_le_mul factor (sq_le_sq hH))

private theorem slope_cap (S z : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] le (slope S z) (num 2048*pw S (num 4)*piBound z) := by
  have hPi : Γ ⊢[PRAAx] le one (piBound z) := GaussianNameBounds.U_positive _ _
  have hSS : Γ ⊢[PRAAx] le one (S*S) := by ipra_pos with [hS]
  have small : Γ ⊢[PRAAx] le (S*S) (S*S*S*S*piBound z) := by
    have rest : Γ ⊢[PRAAx] le one (S*S*piBound z) := by ipra_pos with [hSS, hPi]
    exact le_congr (Common.mul_one_right _) (by ipra_ring) (mul_le_mul_left (S*S) rest)
  let X := S*S*S*S*piBound z
  have split : Γ ⊢[PRAAx] slope S z ≐ S*S+num 1536*X := by unfold TwistThetaPanelSchedule.slope X; ipra_ring
  have enough : Γ ⊢[PRAAx] le (one+num 1536) (num 2048) := by ipra_le!
  have paid : Γ ⊢[PRAAx] le (X+num 1536*X) (num 2048*X) :=
    le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_right X enough)
  have read : Γ ⊢[PRAAx] X ≐ pw S (num 4)*piBound z :=
    congrMul (by ipra_pow_eq) (.eqRefl _)
  have reorder : Γ ⊢[PRAAx] num 2048*X ≐ num 2048*pw S (num 4)*piBound z :=
    (congrMul (.eqRefl _) read).eqTrans (by ipra_ring)
  exact le_congr split.eqSymm reorder (le_trans (add_le_add_right (num 1536*X) small) paid)

private theorem variation_mesh_cap (P t N z H : PTm n)
    (ht : Γ ⊢[PRAAx] le one t) (hN : Γ ⊢[PRAAx] le one N)
    (hH : Γ ⊢[PRAAx] le H (num 64)) (conductor : Γ ⊢[PRAAx] le P (t*t)) :
    Γ ⊢[PRAAx] le (mesh N (normClock t H) z*((num 16*num 16)*P))
      ((t*meshFactor t N)*(num 8192*pw t (num 5)*piBound z)) := by
  have radius := norm_clock_cap t H ht hH
  have variations := slope_cap N z hN
  have power6 : Γ ⊢[PRAAx] pw t (num 6) ≐ pw t (num 5)*t := by ipra_pow_eq
  have meshSize : Γ ⊢[PRAAx] le (pw N (num 4)) (pw (succ N) (num 4)) := pw_le_pw _ (le_succ_self N)
  have variations' := le_trans variations (mul_le_mul_right (piBound z) (mul_le_mul_left (num 2048) meshSize))
  have pow24 : Γ ⊢[PRAAx] pw two (num 24) ≐ num 16777216 := pw_numeral 2 24
  have numeric : Γ ⊢[PRAAx] (num 4*num 65536)*num 2048*(num 16*num 16) ≐ num 8192*pw two (num 24) :=
    (by ipra_ring : Γ ⊢[PRAAx] _ ≐ num 8192*num 16777216).eqTrans (congrMul (.eqRefl _) pow24.eqSymm)
  let common := pw t (num 5)*t*pw (succ N) (num 4)*piBound z*(t*t)
  have bound := Common.mul_le_mul (Common.mul_le_mul (mul_le_mul_left (num 4)
    (le_congr (.eqRefl _) (congrMul (.eqRefl _) power6) radius)) variations')
    (mul_le_mul_left (num 16*num 16) conductor)
  have reform : Γ ⊢[PRAAx] ((t*meshFactor t N)*(num 8192*pw t (num 5)*piBound z)) ≐
      (num 8192*pw two (num 24))*common := by
    unfold meshFactor common
    ipra_ring
  exact le_congr (.eqRefl _) (reform.eqTrans (congrMul numeric.eqSymm (.eqRefl common))).eqSymm
    (le_congr (.eqRefl _) (by unfold common; ipra_ring) bound)

set_option maxHeartbeats 800000 in
/-- The exact stored mesh funds the fixed reflected cutoff, at any root
budget through sixty-four and throughout the original conductor range. -/
theorem scheduled_mesh_paid (P t z Y C H : PTm n)
    (ht : Γ ⊢[PRAAx] le one t) (hH : Γ ⊢[PRAAx] le H (num 64)) (conductor : Γ ⊢[PRAAx] le P (t*t)) :
    let J := uniformSchedule t z Y C
    let N := coefficientCutoff t
    Γ ⊢[PRAAx] le (mesh N (normClock t H) z*((num 16*num 16)*P)) J.timeDenominator := by
  intro J N
  let A := J.columns
  let E := lowerTime t Y
  let T := upperTime t Y
  let P₀ := accuracyDenominator t
  let K := meshFactor t N
  let F := J.meshDemand
  let G := J.eulerPanels
  let M := J.detectorRefinement
  let R := TwistThetaGammaStripChart.radius Y
  have hN : Γ ⊢[PRAAx] le one N := by ipra_pos with [ht] using [N, coefficientCutoff]
  have hA : Γ ⊢[PRAAx] le N A := le_add_right _ _
  have hP₀ : Γ ⊢[PRAAx] le one P₀ := Common.one_le_succ _
  have hT : Γ ⊢[PRAAx] le A T := by
    have room : Γ ⊢[PRAAx] le A (cutoffDemand t) := by
      change Γ ⊢[PRAAx] le A (num 4*(two*A*P₀))
      ipra_le! with [hP₀]
    exact le_trans room (by ipra_le! using [T, upperTime])
  have basic : Γ ⊢[PRAAx] le (t*t) N := by
    have factor : Γ ⊢[PRAAx] le one (num 16384*t) := by ipra_pos with [ht]
    exact le_congr (Common.mul_one_right _) (by unfold N coefficientCutoff; ipra_ring)
      (mul_le_mul_left (t*t) factor)
  have cost : Γ ⊢[PRAAx] le (num 8192*pw t (num 5)) ((t*t)*N) := by
    have numeric : Γ ⊢[PRAAx] le (num 8192) (num 16384) := by ipra_le!
    have p5 : Γ ⊢[PRAAx] pw t (num 5) ≐ ((t*t)*t)*(t*t) := by ipra_pow_eq
    exact le_congr (congrMul (.eqRefl _) p5.eqSymm) (by unfold N coefficientCutoff; ipra_ring)
      (mul_le_mul_right (((t*t)*t)*(t*t)) numeric)
  have capacity : Γ ⊢[PRAAx] le (num 8192*pw t (num 5)*piBound z) (two*T*A*piBound z) := by
    have grown := Common.mul_le_mul (le_trans basic (le_trans hA hT)) hA
    exact mul_le_mul_right (piBound z) (le_trans (le_trans cost grown) (by ipra_le!))
  have demand : Γ ⊢[PRAAx] le (meshDemand A P₀ R E T z) F := le_add_right _ _
  have piDemand := TwistThetaRightGridSchedule.native_mesh_guard A P₀ R E T F z demand
  have hE : Γ ⊢[PRAAx] le one E := by ipra_le! using [E, lowerTime]
  have hG : Γ ⊢[PRAAx] le one G := GaussianCompactRiemannName.mesh_positive _ _ _
  have hFact : Γ ⊢[PRAAx] le one (fact A) := Common.one_le_of_pos (Primes.fact_pos A)
  have mulGrowth : Γ ⊢[PRAAx] le F M := by
    have factor : Γ ⊢[PRAAx] le one (two*(E*fact A)*G) := by ipra_pos with [hE, hFact, hG]
    have raised := Common.mul_le_mul (le_succ_self F) factor
    exact le_congr (Common.mul_one_right _) (by
      change Γ ⊢[PRAAx] succ F*(two*(E*fact A)*G) ≐ detectorRefinement A E F G
      unfold detectorRefinement multiplier
      ipra_ring) raised
  have read : Γ ⊢[PRAAx] J.timeDenominator ≐ (t*K)*M := common_denominator A E t K F G
  exact le_trans (variation_mesh_cap P t N z H ht hN hH conductor)
    (le_congr (.eqRefl _) read.eqSymm (mul_le_mul_left (t*K) (le_trans capacity (le_trans piDemand mulGrowth))))

#print axioms scheduled_mesh_paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryReciprocalMeshBudget
