import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedReportVertexLogFloor
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftReportQuotientBound
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedTaylorRightStripMargin

/-! # Unconditional log observations on the right strip of the retained grid -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedReportRightStripFloor

open_ipra
open LeanProofs.IPRA.Analysis
open CountedGridResolutionTerm (resolutionT precisionExponentT)
open PrincipalTaylorPrescribedBudget (prescribedStage majorantBits)
open GeneratedExponentTables (count)
open GaussianRationalLowerBounds (lower norm_positive lower_to_cleared)
open GaussianRationalL1 (rawGaussian rawDen raw_den_positive raw_represents)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GaussianEuclideanDistanceName (fraction)
open CountedDiskMercatorLogStep (normNum normDen norm_den_positive)
open RetainedReportVertexLogFloor (selectedValue observation)
open RetainedReportVertexMinimum (minimumAt)
open GeneratedVertexNormSamples (samples)
open GaussianRationalMetric (squaredTolerance)
open PrincipalRightGridFormula (denominatorT firstT samplingPrecisionT)
open RightGridVertexMargin (activeVertexContext liftGrid)
open OneSidedReportScaleTerms (reportJT reportLT)
open RationalArgmin (rationalLE)
open CountedDiskDyadicLog (scaled logTwo)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A stage sufficient for both finite logarithm errors after comparing to
an exact inverse dyadic power. -/
def logStage (t : PTm n) : PTm n :=
  binaryLength (((num 4+two*pred (t+t))+(num 4+two*(t+t)))*num 4)

def logError (t : PTm n) : PTm n :=
  fraction (num 4+two*pred (t+t)) (unit (logStage t))

/-- The fixed norm floor 1/4 gives a finite logarithm observation of the
original rational Gaussian point, including its nonzero numerator. -/
theorem observation_of_quarter (z t : PTm n) (ht : Γ ⊢[PRAAx] le (num 3) t)
    (hl : Γ ⊢[PRAAx] lower z one (num 4)) :
    Γ ⊢[PRAAx] observation z (logStage t) t (logError t) := by
  let m := pred (t+t)
  let p := logStage t
  let U := unit p
  let V := num 4+two*m
  let W := num 4+two*(t+t)
  have h4 : Γ ⊢[PRAAx] le one (num 4) := Common.one_le_succ _
  have hn := norm_positive z one (num 4) (le_refl _) h4 hl
  have raw := lower_to_cleared z (rawGaussian z) (rawDen z) one (num 4)
    (raw_den_positive z) h4 (raw_represents z) hl
  have base : Γ ⊢[PRAAx] le (normDen z) (normNum z*pw two (num 4)) := by
    apply le_congr _ _ raw
    · unfold normDen
      ipra_ring
    · unfold normNum
      exact (mul_comm _ _).eqTrans (congrMul (.eqRefl _)
        ((by ipra_ring : Γ ⊢[PRAAx] num 4*num 4 ≐ num 16).eqTrans (pw_numeral 2 4).eqSymm))
  have hm : Γ ⊢[PRAAx] le (num 4) m := by
    apply Foundations.FiniteHausdorff.index_le_pred
    exact le_trans (le_of_eq_add (d := one) (by ipra_ring)) (add_le_add₂ ht ht)
  have log := CountedDiskDyadicLog.inverse_dyadic_lower p (normNum z) (normDen z) m
    (.andI hn (norm_den_positive z)) (le_trans base (mul_le_mul_left _ (pw_le_pw_exp (Common.one_le_succ _) hm)))
  have hU := unit_positive (Γ := Γ) p
  have reserve : Γ ⊢[PRAAx] le ((V+W)*num 4) U := (binary_length_correct _).andE₁
  refine .andI hn (.andI log ?_)
  exact RationalArgmin.rationalLE_congr (CountedDiskDyadicLog.same_fraction_add V W U hU).eqSymm (.eqRefl _)
    (CountedDiskAffineNormMargin.fraction_order (V+W) one U (num 4) hU h4
      (le_congr (.eqRefl _) (one_mul U).eqSymm reserve))

private theorem stage_paid (q J L : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le one L) :
    Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock (num 8)) (prescribedStage q J L) := by
  let K := prescribedStage q J L
  have hk : Γ ⊢[PRAAx] le one K := le_trans (Common.one_le_succ one) (le_add_right two _)
  have h := Common.succ_le_succ (RetainedLeftReportQuotientBound.report_split_stage_paid q J L hq hL)
  exact le_congr (by unfold RetainedTaylorEvaluationName.clock; ipra_ring) (Common.pos_of_one_le hk).eqSymm h

private theorem exponent_large (q J L : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] le (num 3) (succ (precisionExponentT q L (J+num 8))) := by
  have hb := (PrincipalTaylorPrescribedBudget.majorant_caps q J hq).andE₁
  have lower : Γ ⊢[PRAAx] le (num 18*num 13) (precisionExponentT q L (J+num 8)) :=
    Common.mul_le_mul hb (le_add_right _ _)
  exact le_trans (le_of_eq_add (d := num 232) (by ipra_ring)) (Common.succ_le_succ lower)

/-- Every actual active vertex with 2S ≤ i ≤ 4S has the finite logarithm
observation for its minimizing nonprincipal character at the prescribed
Taylor stage; there is no positivity or exposure hypothesis on that slot. -/
theorem selected_observation (q J L S i j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le one L)
    (hS : Γ ⊢[PRAAx] le one S) (hleft : Γ ⊢[PRAAx] le (two*S) i)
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
  have hr : Δ ⊢[PRAAx] lt r (count q) := Foundations.FiniteHausdorff.index_lt
    Prf.hyp0 (RationalArgmin.selected_spec _ _ _)
  exact observation_of_quarter _ t (exponent_large q J L hq.wk)
    (RetainedTaylorRightStripMargin.stored_lower (num 8) q r J k S H i j hq.wk hr
      hS.wk hleft.wk hright.wk hj.wk (le_refl _) (le_refl _) (stage_paid q J L hq.wk hL.wk))

theorem right_minimum (q J L S i j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le one L)
    (hS : Γ ⊢[PRAAx] le one S) (hleft : Γ ⊢[PRAAx] le (two*S) i)
    (hright : Γ ⊢[PRAAx] le i (num 4*S)) (hj : Γ ⊢[PRAAx] le j (two*(S*(J+num 8)))) :
    let H := J+num 8
    Γ ⊢[PRAAx] minimumAt q J (resolutionT q L H) S H i j :=
  RetainedReportVertexLogFloor.minimumAt_of_log _ _ _ _ _ _ _ _ _
    (selected_observation q J L S i j hq hL hS hleft hright hj)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedReportRightStripFloor
