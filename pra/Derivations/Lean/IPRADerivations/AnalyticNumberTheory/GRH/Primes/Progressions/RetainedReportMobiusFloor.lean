import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedMobiusStoredFloor
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedReportRightStripFloor

/-! The original counted-precision minimum has the required logarithm
observation throughout the closed strip 3/2 ≤ Re(s) ≤ 4. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedReportMobiusFloor

open_ipra
open LeanProofs.IPRA.Analysis
open CountedGridResolutionTerm (resolutionT precisionExponentT)
open PrincipalTaylorPrescribedBudget (prescribedStage)
open GeneratedExponentTables (count)
open GaussianRationalLowerBounds (lower norm_positive lower_to_cleared)
open GaussianRationalL1 (rawGaussian rawDen raw_den_positive raw_represents)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRootSchedule (binary_length_correct)
open CountedDiskMercatorLogStep (normNum normDen norm_den_positive)
open RetainedReportVertexLogFloor (selectedValue observation)
open RetainedReportVertexMinimum (minimumAt)
open RetainedReportRightStripFloor (logStage logError)
open GeneratedVertexNormSamples (samples)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A fractional norm floor strong enough to pay the actual counted
dyadic exponent gives a finite logarithm observation. -/
theorem observation_of_radius (z t B : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (h : Γ ⊢[PRAAx] lower z one B) (hpay : Γ ⊢[PRAAx] le (B*B) (unit (pred (t+t)))) :
    Γ ⊢[PRAAx] observation z (logStage t) t (logError t) := by
  let m := pred (t+t)
  let p := logStage t
  let U := unit p
  let V := num 4+two*m
  let W := num 4+two*(t+t)
  have h4 : Γ ⊢[PRAAx] le one (num 4) := Common.one_le_succ _
  have hn := norm_positive z one B (le_refl _) hB h
  have raw := lower_to_cleared z (rawGaussian z) (rawDen z) one B (raw_den_positive z) hB (raw_represents z) h
  have base : Γ ⊢[PRAAx] le (normDen z) (normNum z*(B*B)) :=
    le_congr (by unfold normDen; ipra_ring) (mul_comm _ _) raw
  have log := CountedDiskDyadicLog.inverse_dyadic_lower p (normNum z) (normDen z) m
    (.andI hn (norm_den_positive z)) (le_trans base (mul_le_mul_left _ hpay))
  have hU := unit_positive (Γ := Γ) p
  have reserve : Γ ⊢[PRAAx] le ((V+W)*num 4) U := (binary_length_correct _).andE₁
  refine .andI hn (.andI log ?_)
  exact RationalArgmin.rationalLE_congr (CountedDiskDyadicLog.same_fraction_add V W U hU).eqSymm (.eqRefl _)
    (CountedDiskAffineNormMargin.fraction_order (V+W) one U (num 4) hU h4
      (le_congr (.eqRefl _) (one_mul U).eqSymm reserve))

theorem selected_observation (q J L S i j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le one L)
    (hS : Γ ⊢[PRAAx] le one S) (hleft : Γ ⊢[PRAAx] le (num 3*S) (two*i))
    (hright : Γ ⊢[PRAAx] le i (num 4*S)) (hj : Γ ⊢[PRAAx] le j (two*(S*(J+num 8)))) :
    let H := J+num 8
    let D := resolutionT q L H
    let t := succ (precisionExponentT q L H)
    Γ ⊢[PRAAx] lt zero (count q) ⟶ observation (selectedValue q J D S H i j) (logStage t) t (logError t) := by
  intro H D t
  let k := prescribedStage q J L
  let w := QuadraticRightBoxGrid.centeredVertex J S H i j
  let R := samples q J k w
  let r := RationalArgmin.selected RetainedReportVertexMinimum.slotScore (pred (count q)) R
  let Δ := lt zero (count q) :: Γ
  refine .impI ?_
  have hr : Δ ⊢[PRAAx] lt r (count q) := Foundations.FiniteHausdorff.index_lt Prf.hyp0 (RationalArgmin.selected_spec _ _ _)
  have hk : Δ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock (num 12)) k := le_trans
    (le_of_eq_add (d := num 1069) (by unfold RetainedTaylorEvaluationName.clock; ipra_ring))
    (RetainedLeftReportQuotientBound.prescribed_stage_lower_bound q J L hq.wk hL.wk)
  have hl := RetainedMobiusStoredFloor.stored_lower q r J k i S H j hq.wk hr hS.wk hleft.wk hright.wk hj.wk (le_refl _) hk
  have bits := (PrincipalTaylorPrescribedBudget.majorant_caps q J (Γ := Δ) hq.wk).andE₁
  have big : Δ ⊢[PRAAx] le (num 18*num 13) (precisionExponentT q L H) := Common.mul_le_mul bits (le_add_right _ _)
  have ht : Δ ⊢[PRAAx] le (num 11) t := le_trans (le_of_eq_add (d := num 224) (by ipra_ring)) (Common.succ_le_succ big)
  have hm : Δ ⊢[PRAAx] le (num 10+num 10) (pred (t+t)) := Foundations.FiniteHausdorff.index_le_pred
    (le_trans (le_of_eq_add (d := one) (by ipra_ring)) (add_le_add₂ ht ht))
  have hbase : Δ ⊢[PRAAx] le (num 576) (unit (num 10)) :=
    le_congr (.eqRefl _) (pw_numeral 2 10).eqSymm (le_of_eq_add (d := num 448) (by ipra_ring))
  have pay := le_trans (Common.mul_le_mul hbase hbase) (le_congr (pw_add two (num 10) (num 10)) (.eqRefl _)
    (pw_le_pw_exp (Common.one_le_succ one) hm))
  exact observation_of_radius _ t (num 576) (Common.one_le_succ (num 575)) hl pay

theorem right_minimum (q J L S i j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le one L)
    (hS : Γ ⊢[PRAAx] le one S) (hleft : Γ ⊢[PRAAx] le (num 3*S) (two*i))
    (hright : Γ ⊢[PRAAx] le i (num 4*S)) (hj : Γ ⊢[PRAAx] le j (two*(S*(J+num 8)))) :
    let H := J+num 8
    Γ ⊢[PRAAx] minimumAt q J (resolutionT q L H) S H i j :=
  RetainedReportVertexLogFloor.minimumAt_of_log _ _ _ _ _ _ _ _ _
    (selected_observation q J L S i j hq hL hS hleft hright hj)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedReportMobiusFloor
