import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedRateVertexTransfer
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedReportMobiusFloor

/-! Convert a quantitative Dirichlet lower bound into a certificate
at the original counted-grid resolution. The same report stage pays
both the stored Taylor evaluation and the logarithm comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedReportRateFloor

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalLowerBounds (lower)
open GaussianRationalHorner (positive_product)
open GaussianCoefficientNameBounds (unit)
open GaussianRootSchedule (binaryLength binary_length_correct)
open PrincipalTaylorPrescribedBudget (prescribedStage prescribed_stage_eq)
open RetainedTaylorEvaluationName (clock)
open CountedGridResolutionTerm (resolutionT precisionExponentT)
open GeneratedExponentTables (count)
open RetainedReportVertexMinimum (minimumAt)
open RetainedReportVertexLogFloor (selectedValue observation minimumAt_of_log)
open RetainedReportRightStripFloor (logStage logError)
open GeneratedVertexNormSamples (samples)
open RetainedMobiusRightStripLower (denominator)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- One coverage inequality pays both the original Taylor stage
and the squared norm needed by the original logarithm observation. -/
theorem counted_budget (q J L s B : PTm n)
    (hB : Γ ⊢[PRAAx] le (num 8*B) (unit s))
    (hstage : Γ ⊢[PRAAx] le (s+num 539) (precisionExponentT q L (J+num 8))) :
    let E := precisionExponentT q L (J+num 8)
    let t := succ E
    Γ ⊢[PRAAx] le (clock s) (prescribedStage q J L) ⋏ le ((two*B)*(two*B)) (unit (pred (t+t))) := by
  intro E t
  have paid : Γ ⊢[PRAAx] le (clock s) (prescribedStage q J L) :=
    le_congr (by unfold clock; ipra_ring) (prescribed_stage_eq q J L).eqSymm (add_le_add_right (num 4) hstage)
  have exponent : Γ ⊢[PRAAx] le s E := le_trans (le_add_right _ _) hstage
  have bound : Γ ⊢[PRAAx] le (two*B) (unit E) :=
    le_trans (mul_le_mul_right B (le_of_eq_add (d := num 6) (by ipra_ring)))
      (le_trans hB (GaussianExponentialReference.unit_monotone exponent))
  have width : Γ ⊢[PRAAx] le (E+E) (pred (t+t)) := Foundations.FiniteHausdorff.index_le_pred
    (le_of_eq_add (d := one) (by dsimp only [t]; ipra_ring))
  exact .andI paid (le_trans (Common.mul_le_mul bound bound)
    (le_congr (pw_add two E E) (.eqRefl _) (GaussianExponentialReference.unit_monotone width)))

/-- For a supplied raw denominator use its computed binary precision
with the exact same coverage test. -/
theorem counted_budget_at_radius (q J L B : PTm n)
    (h : Γ ⊢[PRAAx] le (binaryLength (num 8*B)+num 539) (precisionExponentT q L (J+num 8))) :
    let s := binaryLength (num 8*B)
    let t := succ (precisionExponentT q L (J+num 8))
    Γ ⊢[PRAAx] le (clock s) (prescribedStage q J L) ⋏ le ((two*B)*(two*B)) (unit (pred (t+t))) :=
  counted_budget _ _ _ _ B (binary_length_correct _).andE₁ h

/-- Supply a fractional lower floor on the minimizing stored slot to
recover the counted vertex certificate, for any raw denominator. -/
theorem minimum_of_selected_floor (q J L S i j s B : PTm n)
    (hpos : Γ ⊢[PRAAx] le one B) (hB : Γ ⊢[PRAAx] le (num 8*B) (unit s))
    (hstage : Γ ⊢[PRAAx] le (s+num 539) (precisionExponentT q L (J+num 8)))
    (h : let H := J+num 8
         let D := resolutionT q L H
         Γ ⊢[PRAAx] lt zero (count q) ⟶ lower (selectedValue q J D S H i j) one (two*B)) :
    Γ ⊢[PRAAx] minimumAt q J (resolutionT q L (J+num 8)) S (J+num 8) i j := by
  let H := J+num 8
  let D := resolutionT q L H
  let t := succ (precisionExponentT q L H)
  apply minimumAt_of_log q J L S H i j (logStage t) (logError t)
  refine .impI ?_
  have cap := (counted_budget q J L s B hB hstage).andE₂.wk (ψ := lt zero (count q))
  exact RetainedReportMobiusFloor.observation_of_radius _ t (two*B) (positive_product _ _ Common.one_le_two hpos.wk)
    (h.wk.impE Prf.hyp0) cap

/-- Available reciprocal exponent gap at the report's actual resolution. -/
def rate (q J L : PTm n) := monus (precisionExponentT q L (J+num 8)) (num 549)
ipra_subst rate [PrincipalTaylorPrescribedAcceptance.subst_precisionExponentT,PTm.subst_num,PTm.subst_monus]

/-- Every original positive report pays a rate at least 1071. -/
theorem rate_paid (q J L : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le one L) :
    let E := precisionExponentT q L (J+num 8)
    Γ ⊢[PRAAx] le (num 1071) (rate q J L) ⋏ (rate q J L+num 549 ≐ E) := by
  let E := precisionExponentT q L (J+num 8)
  let R := rate q J L
  have large : Γ ⊢[PRAAx] le (num 1620) E :=
    le_of_add_le_add_right (le_congr (by ipra_ring : Γ ⊢[PRAAx] num 1624 ≐ num 1620+num 4)
      (prescribed_stage_eq q J L) (RetainedLeftReportQuotientBound.prescribed_stage_lower_bound q J L hq hL))
  have small : Γ ⊢[PRAAx] le (num 549) E := le_trans (le_of_eq_add (d := num 1071) (by ipra_ring)) large
  have exactR : Γ ⊢[PRAAx] E ≐ R+num 549 := (eq_add_of_le small).eqTrans (add_comm _ _)
  exact .andI (le_of_add_le_add_right (le_congr (by ipra_ring) exactR large)) exactR.eqSymm

/-- Close every vertex meeting the fractional Dirichlet estimate at
any rate whose linear precision cost fits the report. -/
theorem minimum_at_rate (q J L S i j R : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hS : Γ ⊢[PRAAx] le one S) (hR : Γ ⊢[PRAAx] le one R)
    (hstage : Γ ⊢[PRAAx] le (R+num 549) (precisionExponentT q L (J+num 8)))
    (hleft : Γ ⊢[PRAAx] le (succ R*S) (R*i)) (hright : Γ ⊢[PRAAx] le i (num 4*S))
    (hj : Γ ⊢[PRAAx] le j (two*(S*(J+num 8)))) :
    Γ ⊢[PRAAx] minimumAt q J (resolutionT q L (J+num 8)) S (J+num 8) i j := by
  let H := J+num 8
  let D := resolutionT q L H
  let k := prescribedStage q J L
  let s := R+num 10
  let B := denominator R
  have stage : Γ ⊢[PRAAx] le (s+num 539) (precisionExponentT q L H) := le_congr (by dsimp only [s]; ipra_ring) (.eqRefl _) hstage
  have pay := RetainedRateVertexTransfer.rate_budget (Γ := Γ) R
  have hk := (counted_budget q J L s B pay stage).andE₁
  apply minimum_of_selected_floor q J L S i j s B (RetainedRateVertexTransfer.denominator_positive R) pay stage
  let w := QuadraticRightBoxGrid.centeredVertex J S H i j
  let V := samples q J k w
  let r := RationalArgmin.selected RetainedReportVertexMinimum.slotScore (pred (count q)) V
  let Δ := lt zero (count q) :: Γ
  refine .impI ?_
  have live : Δ ⊢[PRAAx] lt r (count q) := Foundations.FiniteHausdorff.index_lt Prf.hyp0 (RationalArgmin.selected_spec _ _ _)
  exact RetainedRateVertexTransfer.stored_at_rate q r J k i S H j s R hq.wk live hS.wk hR.wk hleft.wk hright.wk hj.wk
    (le_refl _) hk.wk pay.wk

theorem right_minimum (q J L S i j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le one L) (hS : Γ ⊢[PRAAx] le one S)
    (hleft : Γ ⊢[PRAAx] le (succ (rate q J L)*S) (rate q J L*i))
    (hright : Γ ⊢[PRAAx] le i (num 4*S)) (hj : Γ ⊢[PRAAx] le j (two*(S*(J+num 8)))) :
    Γ ⊢[PRAAx] minimumAt q J (resolutionT q L (J+num 8)) S (J+num 8) i j := by
  have bounds := rate_paid q J L hq hL
  exact minimum_at_rate q J L S i j (rate q J L) hq hS (le_trans (Common.one_le_succ (num 1070)) bounds.andE₁)
    (le_congr (.eqRefl _) bounds.andE₂ (le_refl _)) hleft hright hj

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedReportRateFloor
