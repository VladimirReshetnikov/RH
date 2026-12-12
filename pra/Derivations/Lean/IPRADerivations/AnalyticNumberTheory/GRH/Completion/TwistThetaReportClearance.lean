import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaClosedReport
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinarySelectedRow
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistAuditApart
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FloorFromMarginCaps
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.MarginFamilyCharacterMargin
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ContourCountContradiction

/-! A passing grid excludes every entry in the full twisted list
from the closed report rectangle at each funded later split. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaReportClearance

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open ContourCountContradiction (lower_bounded_absurd)
open FarRightSums (twistedRoots)
open GeneratedExponentTables (count)
open FloorFromMarginCaps (fit_nonprincipal_wide wide_inner)
open GaussianCoefficientNameBounds (bounded_radius_mono unit unit_positive)
open GaussianRationalHorner (canonical positive_product)
open GaussianRationalL1 (rawDen)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalRootLogDerivative (rootSum)
open FarRightConcat (root_sum_congr)
open GaussianRootSchedule (binary_length_correct)
open GridCoverNearest (nearest)
open MarginFamilyCharacterMargin (cap_positive)
open MarginFamilyCharacters (charCap)
open PrincipalRightGridFormula (denominatorT firstT)
open QuarticTaylorCoefficientProgram (anchor)
open RetainedInteriorRootSquare (realPositive realNegative imagPositive imagNegative)
open RetainedTaylorDegreeBudget (innerNumerator outerNumerator)
open RetainedTaylorUniformDerivativeBound (derivativeCap)
open TubeMarksNodes (factor_at factorsApart)
open TwistAuditApart (twisted_apart_of_rows)
open TwistAuditCertificate (passNet)
open TwistAuditTransfer (lipCap stageBudget rows_of_pass twisted_sum_uniform)
open TwistThetaClosedReport (cover recoded position)
open TwistThetaOrdinaryReportGrid (points)
open TwistThetaOrdinaryRoundedReport (halfDenominator denominator_twice)
open TwistThetaOrdinarySelectedRow (resolution phaseClock minimumSplitStage)

open private derivative_mono split_stage_guards resolution_le_mesh from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinarySelectedRow

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem inside (J x : PTm n) (hx : Γ ⊢[PRAAx] position J x) :
    Γ ⊢[PRAAx] bounded x (innerNumerator J) (num 128) :=
  bounded_radius_mono x _ (num 128) _ (num 128) (by ipra_pos) (by ipra_pos)
    (by ipra_le! with [fit_nonprincipal_wide (Γ := Γ) J]) (wide_inner J x hx)

private theorem gap (C B k : PTm n) (hC : Γ ⊢[PRAAx] le one C) (hB : Γ ⊢[PRAAx] le one B)
    (small : Γ ⊢[PRAAx] le (two*B) (unit (succ k))) :
    Γ ⊢[PRAAx] lt ((num 8*(num 10*C)*one*unit (succ k)+num 32*(num 10*C)*B)*B)
      (one*(unit (succ k)*(num 32*(num 10*C)*B))) := by
  have h1 := mul_le_mul_left (C*B) small
  have h2 : Γ ⊢[PRAAx] le one (C*B*unit (succ k)) :=
    positive_product _ _ (positive_product _ _ hC hB) (unit_positive _)
  ipra_le! with [h1,h2]

/-- The scale of the separation depends on the level and the
report margin, independently of the later split stage. -/
def scale (q d J B : PTm n) := num 32*(num 10*charCap (q*d) J)*B

theorem scale_positive (q d J B : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] le one (scale q d J B) := by
  ipra_pos with [hB,cap_positive (Γ := Γ) (q*d) J] using [scale]

theorem at_recoded_control (q d Q J L H B ks k z : PTm n)
    (prime : Γ ⊢[PRAAx] Primes.prime d) (odd : Γ ⊢[PRAAx] par d ≐ one)
    (hq : Γ ⊢[PRAAx] le one q) (cop : Γ ⊢[PRAAx] gcd q d ≐ one)
    (hQ : Γ ⊢[PRAAx] le one Q) (hL : Γ ⊢[PRAAx] le one L) (hd : Γ ⊢[PRAAx] le (q*d) Q)
    (hB : Γ ⊢[PRAAx] le one B) (hH : Γ ⊢[PRAAx] le H (J+num 12))
    (lateness : Γ ⊢[PRAAx] le (minimumSplitStage ks B) k)
    (phase : Γ ⊢[PRAAx] le (phasePrecisionFloor (phaseClock B)) (succ ks)) :
    let R := resolution Q J B
    (Γ ⊢[PRAAx] passNet q d J ks (points J (denominatorT Q L H R) H (firstT Q L H R)) B) →
    (Γ ⊢[PRAAx] le ((num 8*L+one)*rawDen z+(num 16*L)*realNegative z)
      ((num 16*L)*realPositive J z)) →
    (Γ ⊢[PRAAx] le (realPositive J z) (two*rawDen z+realNegative z)) →
    (Γ ⊢[PRAAx] le (imagPositive z) (rawDen z*H+imagNegative z)) →
    (Γ ⊢[PRAAx] le (imagNegative z) (rawDen z*H+imagPositive z)) →
    (Γ ⊢[PRAAx] distanceBounded (recoded J z) z zero one ⋏
      factorsApart (twistedRoots q d J k) (recoded J z) one (scale q d J B) ⋏
      bounded (rootSum (twistedRoots q d J k) (length (twistedRoots q d J k)) (recoded J z))
        (succ (count q)*(two*derivativeCap Q J*B+one)) one) := by
  intro R passes cut right up down
  let y := recoded J z
  let w := nearest J (denominatorT Q L H R) z
  let M := derivativeCap Q J
  let Dn := halfDenominator Q L H R
  have hR : Γ ⊢[PRAAx] le one R := Common.one_le_succ _
  have cap := derivative_mono (q*d) Q J hd
  have lip : Γ ⊢[PRAAx] le (lipCap (q*d) J) (lipCap Q J) :=
    add_le_add₂ (mul_le_mul_right (outerNumerator J) cap) cap
  have paid : Γ ⊢[PRAAx] le (lipCap (q*d) J*B) (two*Dn) :=
    le_trans (mul_le_mul_right B lip) (le_trans (le_succ_self _)
      (le_congr (.eqRefl _) (denominator_twice Q L H R) (resolution_le_mesh Q L H R hQ hL)))
  have clock := (binary_length_correct (Γ := Γ) (stageBudget*B)).andE₁
  ipra_rcases split_stage_guards ks B k lateness as ⟨late,h550,small⟩
  ipra_rcases (cover q d Q J L H R ks B z hQ hL hR hH cut right up down) passes as
    ⟨hyc,hy,zeroErr,hwc,hw,hDn,near,pass⟩
  have rows := rows_of_pass q d J ks k (phaseClock B) y w B M Dn hq prime odd cop phase late
    hyc (inside J y hy) hwc (inside J w hw) hB hDn near paid clock cap pass
  let C := charCap (q*d) J
  let F := num 32*(num 10*C)*B
  have hC := cap_positive (Γ := Γ) (q*d) J
  have hF : Γ ⊢[PRAAx] le one F := by ipra_pos with [hC,hB] using [F,C]
  have half : Γ ⊢[PRAAx] le (two*(num 10*one)) F := by
    ipra_le! with [positive_product _ _ hC hB] using [F,C]
  have hyA : Γ ⊢[PRAAx] bounded y (anchor J) one :=
    bounded_radius_mono y _ (num 128) _ one (by ipra_pos) (le_refl _)
      (by ipra_le! with [Common.monus_le_self (Γ := Γ) (num 8*anchor J) (num 3)]) (wide_inner J y hy)
  have apart := twisted_apart_of_rows q d J k y B M _ (num 10) one F
    hq prime odd cop h550 hyc hyA (wide_inner J y hy) (fit_nonprincipal_wide J) (by ipra_pos)
    hF hB half (gap C B k hC hB small) rows
  exact .andI zeroErr (.andI apart
    (twisted_sum_uniform q d J k y B M hq prime odd cop h550 hyA hB small rows))

theorem at_recoded (q d Q J L H B ks k z : PTm n)
    (prime : Γ ⊢[PRAAx] Primes.prime d) (odd : Γ ⊢[PRAAx] par d ≐ one)
    (hq : Γ ⊢[PRAAx] le one q) (cop : Γ ⊢[PRAAx] gcd q d ≐ one)
    (hQ : Γ ⊢[PRAAx] le one Q) (hL : Γ ⊢[PRAAx] le one L) (hd : Γ ⊢[PRAAx] le (q*d) Q)
    (hB : Γ ⊢[PRAAx] le one B) (hH : Γ ⊢[PRAAx] le H (J+num 12))
    (lateness : Γ ⊢[PRAAx] le (minimumSplitStage ks B) k)
    (phase : Γ ⊢[PRAAx] le (phasePrecisionFloor (phaseClock B)) (succ ks)) :
    let R := resolution Q J B
    (Γ ⊢[PRAAx] passNet q d J ks (points J (denominatorT Q L H R) H (firstT Q L H R)) B) →
    (Γ ⊢[PRAAx] le ((num 8*L+one)*rawDen z+(num 16*L)*realNegative z)
      ((num 16*L)*realPositive J z)) →
    (Γ ⊢[PRAAx] le (realPositive J z) (two*rawDen z+realNegative z)) →
    (Γ ⊢[PRAAx] le (imagPositive z) (rawDen z*H+imagNegative z)) →
    (Γ ⊢[PRAAx] le (imagNegative z) (rawDen z*H+imagPositive z)) →
    (Γ ⊢[PRAAx] distanceBounded (recoded J z) z zero one ⋏
      factorsApart (twistedRoots q d J k) (recoded J z) one (scale q d J B)) := by
  intro R passes cut right up down
  have control := at_recoded_control q d Q J L H B ks k z prime odd hq cop hQ hL hd hB hH lateness
    phase passes cut right up down
  exact .andI control.andE₁ control.andE₂.andE₁

theorem at_point_control (q d Q J L H B ks k z : PTm n)
    (prime : Γ ⊢[PRAAx] Primes.prime d) (odd : Γ ⊢[PRAAx] par d ≐ one)
    (hq : Γ ⊢[PRAAx] le one q) (cop : Γ ⊢[PRAAx] gcd q d ≐ one)
    (hQ : Γ ⊢[PRAAx] le one Q) (hL : Γ ⊢[PRAAx] le one L) (hd : Γ ⊢[PRAAx] le (q*d) Q)
    (hB : Γ ⊢[PRAAx] le one B) (hH : Γ ⊢[PRAAx] le H (J+num 12))
    (lateness : Γ ⊢[PRAAx] le (minimumSplitStage ks B) k)
    (phase : Γ ⊢[PRAAx] le (phasePrecisionFloor (phaseClock B)) (succ ks))
    (hz : Γ ⊢[PRAAx] canonical z) :
    let R := resolution Q J B
    (Γ ⊢[PRAAx] passNet q d J ks (points J (denominatorT Q L H R) H (firstT Q L H R)) B) →
    (Γ ⊢[PRAAx] le ((num 8*L+one)*rawDen z+(num 16*L)*realNegative z)
      ((num 16*L)*realPositive J z)) →
    (Γ ⊢[PRAAx] le (realPositive J z) (two*rawDen z+realNegative z)) →
    (Γ ⊢[PRAAx] le (imagPositive z) (rawDen z*H+imagNegative z)) →
    (Γ ⊢[PRAAx] le (imagNegative z) (rawDen z*H+imagPositive z)) →
    (Γ ⊢[PRAAx] factorsApart (twistedRoots q d J k) z one (scale q d J B) ⋏
      bounded (rootSum (twistedRoots q d J k) (length (twistedRoots q d J k)) z)
        (succ (count q)*(two*derivativeCap Q J*B+one)) one) := by
  intro R passes cut right up down
  have bound := at_recoded_control q d Q J L H B ks k z prime odd hq cop hQ hL hd hB hH lateness phase
    passes cut right up down
  have mul : Γ ⊢[PRAAx] le one (num 16*L) := by ipra_pos with [hL]
  have lo := Common.mul_cancel_le mul (le_trans (le_add_left _ _) cut)
  have eq : Γ ⊢[PRAAx] recoded J z ≐ z := GridCoverVertex.canonical_signed J z hz lo
  have apart : Γ ⊢[PRAAx] factorsApart (twistedRoots q d J k) z one (scale q d J B) := by
    ipra_transport bound.andE₂.andE₁ with [eq]
  exact .andI apart
    (bound_congr (root_sum_congr (.eqRefl _) (.eqRefl _) eq) (.eqRefl _) (.eqRefl _) bound.andE₂.andE₂)

theorem at_point (q d Q J L H B ks k z : PTm n)
    (prime : Γ ⊢[PRAAx] Primes.prime d) (odd : Γ ⊢[PRAAx] par d ≐ one)
    (hq : Γ ⊢[PRAAx] le one q) (cop : Γ ⊢[PRAAx] gcd q d ≐ one)
    (hQ : Γ ⊢[PRAAx] le one Q) (hL : Γ ⊢[PRAAx] le one L) (hd : Γ ⊢[PRAAx] le (q*d) Q)
    (hB : Γ ⊢[PRAAx] le one B) (hH : Γ ⊢[PRAAx] le H (J+num 12))
    (lateness : Γ ⊢[PRAAx] le (minimumSplitStage ks B) k)
    (phase : Γ ⊢[PRAAx] le (phasePrecisionFloor (phaseClock B)) (succ ks))
    (hz : Γ ⊢[PRAAx] canonical z) :
    let R := resolution Q J B
    (Γ ⊢[PRAAx] passNet q d J ks (points J (denominatorT Q L H R) H (firstT Q L H R)) B) →
    (Γ ⊢[PRAAx] le ((num 8*L+one)*rawDen z+(num 16*L)*realNegative z)
      ((num 16*L)*realPositive J z)) →
    (Γ ⊢[PRAAx] le (realPositive J z) (two*rawDen z+realNegative z)) →
    (Γ ⊢[PRAAx] le (imagPositive z) (rawDen z*H+imagNegative z)) →
    (Γ ⊢[PRAAx] le (imagNegative z) (rawDen z*H+imagPositive z)) →
    (Γ ⊢[PRAAx] factorsApart (twistedRoots q d J k) z one (scale q d J B)) := by
  intro R passes cut right up down
  exact (at_point_control q d Q J L H B ks k z prime odd hq cop hQ hL hd hB hH lateness phase hz
    passes cut right up down).andE₁

/-- Apply the margin at the canonical recoding of a hypothetical root.
Its distance from the raw list entry is zero, contradicting separation. -/
theorem entry_outside (q d Q J L H B ks k i : PTm n)
    (prime : Γ ⊢[PRAAx] Primes.prime d) (odd : Γ ⊢[PRAAx] par d ≐ one)
    (hq : Γ ⊢[PRAAx] le one q) (cop : Γ ⊢[PRAAx] gcd q d ≐ one)
    (hQ : Γ ⊢[PRAAx] le one Q) (hL : Γ ⊢[PRAAx] le one L) (hd : Γ ⊢[PRAAx] le (q*d) Q)
    (hB : Γ ⊢[PRAAx] le one B) (hH : Γ ⊢[PRAAx] le H (J+num 12))
    (lateness : Γ ⊢[PRAAx] le (minimumSplitStage ks B) k)
    (phase : Γ ⊢[PRAAx] le (phasePrecisionFloor (phaseClock B)) (succ ks))
    (hi : Γ ⊢[PRAAx] lt i (length (twistedRoots q d J k))) :
    let z := entry (twistedRoots q d J k) i
    let R := resolution Q J B
    (Γ ⊢[PRAAx] passNet q d J ks (points J (denominatorT Q L H R) H (firstT Q L H R)) B) →
    (Γ ⊢[PRAAx] le ((num 8*L+one)*rawDen z+(num 16*L)*realNegative z)
      ((num 16*L)*realPositive J z)) →
    (Γ ⊢[PRAAx] le (realPositive J z) (two*rawDen z+realNegative z)) →
    (Γ ⊢[PRAAx] le (imagPositive z) (rawDen z*H+imagNegative z)) →
    (Γ ⊢[PRAAx] le (imagNegative z) (rawDen z*H+imagPositive z)) →
    (Γ ⊢[PRAAx] Fm.bot) := by
  intro z R passes cut right up down
  let F := scale q d J B
  have hF := scale_positive q d J B hB
  ipra_rcases at_recoded q d Q J L H B ks k z prime odd hq cop hQ hL hd hB hH lateness phase
    passes cut right up down as ⟨zeroErr,apart⟩
  exact lower_bounded_absurd _ one F zero one Fm.bot hF (le_refl _)
    (factor_at _ _ _ _ i apart hi) zeroErr (by ipra_le!)

#print axioms at_point_control
#print axioms at_point
#print axioms entry_outside

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaReportClearance
