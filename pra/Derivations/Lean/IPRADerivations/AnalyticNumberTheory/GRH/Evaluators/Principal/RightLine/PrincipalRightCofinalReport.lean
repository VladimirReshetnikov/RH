import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightStageDerivativeComparison

/-! Original report lengths give a cofinal schedule for the principal right quotient. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightCofinalReport

open_ipra
open LeanProofs.IPRA.Analysis
open CountedDiskPrincipalSplitChart (reportSplitStage)
open GaussianCoefficientNameBounds (unit)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalMetric (distanceBounded)
open GaussianRootSchedule (binaryLength binary_length_correct)
open PrincipalRightScheduledQuotient (scheduledPrincipalRow)
open PrincipalRightStageDerivativeComparison (later_quotients_at_vertex quotientStage)
open PrincipalTaylorPrescribedBudget (majorant_caps prescribedStage prescribed_stage_eq)
open QuadraticRightBoxGrid (centeredVertex)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def reportLength (t : PTm n) : PTm n := num 8*unit (succ t)

theorem stage_paid (q J t L : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (reportLength t) L) :
    Γ ⊢[PRAAx] le (num 8) L ⋏ le t (succ (reportSplitStage q J L)) := by
  let u := unit t
  let v := unit (succ t)
  let x := num 128*L
  let b := binaryLength x
  let K := num 13+num 11*b
  have hu : Γ ⊢[PRAAx] le one u := by ipra_pos
  have hv : Γ ⊢[PRAAx] le one v := by ipra_pos
  have huv : Γ ⊢[PRAAx] lt u v := by ipra_le! with [hu, pw_succ two t] using [u, v, unit]
  have hL₀ : Γ ⊢[PRAAx] le (num 8) L := by ipra_le! with [hL, hv] using [reportLength, v]
  have hvL : Γ ⊢[PRAAx] le v L := by ipra_le! with [hL] using [reportLength, v]
  have hb : Γ ⊢[PRAAx] lt t b := (lt_or_le t b).orE Prf.hyp0 (by
    have bx : (le b t :: Γ) ⊢[PRAAx] le x (unit b) := (binary_length_correct x).andE₁
    have hm := unit_monotone (Prf.hyp0 : (le b t :: Γ) ⊢[PRAAx] le b t)
    exact not_succ_le_self u _ (by ipra_le! with [huv.wk, hvL.wk, bx, hm] using [x, u, v]))
  have large : Γ ⊢[PRAAx] le K (prescribedStage q J L) := by
    ipra_le! with [(majorant_caps q J hq).andE₁, prescribed_stage_eq q J L] using [K, b, x]
  have positive : Γ ⊢[PRAAx] le one (prescribedStage q J L) := by ipra_le! with [large] using [K]
  exact .andI hL₀ (le_congr (.eqRefl _) (Common.pos_of_one_le positive) (by ipra_le! with [hb, large] using [K]))

/-- All original reports past one explicit level agree to the chosen
precision in their scheduled principal quotient at the fixed vertex. -/
theorem later_reports_quotients_at_vertex (q J r S H j L L' : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hS : Γ ⊢[PRAAx] le one S)
    (hj : Γ ⊢[PRAAx] le j (two*(S*H))) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hL : Γ ⊢[PRAAx] le (reportLength (quotientStage q J r S H j)) L)
    (hL' : Γ ⊢[PRAAx] le (reportLength (quotientStage q J r S H j)) L') :
    let z := centeredVertex J S H (two*S) j
    Γ ⊢[PRAAx] distanceBounded (scheduledPrincipalRow q J L z) (scheduledPrincipalRow q J L' z)
      one (unit r) :=
  let first := stage_paid q J (quotientStage q J r S H j) L hq hL
  let second := stage_paid q J (quotientStage q J r S H j) L' hq hL'
  later_quotients_at_vertex q J r S H j L L' hq hS hj hH first.andE₁ second.andE₁ first.andE₂ second.andE₂

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightCofinalReport
