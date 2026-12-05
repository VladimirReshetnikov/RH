import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedLowOrdinateBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedOriginalUniformCollar

/-! On the complete horizontal band |Im(s)| ≤ 8, the original retained
certificate is paid in a wider strip about Re(s)=1. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLowOrdinateReport

open_ipra
open LeanProofs.IPRA.Analysis
open RetainedLowOrdinateMargin (radiusDenominator radius_positive targetClock scaled_lower)
open RetainedReportVertexMinimum (minimumAt)
open RetainedAxisReportCollar (axisSelected)
open GaussianRootSchedule (binaryLength)
open GaussianRationalHorner (positive_product)
open CountedGridResolutionTerm (resolutionT)
open OneSidedReportScaleTerms (reportJT reportLT)
open PrincipalTaylorPrescribedBudget (prescribedStage)
open PrincipalPoleOrdinateFloor (height)
open GaussianCoefficientNameBounds (unit)
open RetainedAxisReportPrecision (size)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def outside (q J S i j : PTm n) : Fm PTm n :=
  let H := J+num 8
  let E := radiusDenominator q J
  lt (j+S*num 8) (S*H) ⋎ (lt (S*H+S*num 8) j ⋎ lt S (num 4*E*height i S))

theorem minimum (q y N S i j : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hS : Γ ⊢[PRAAx] le one S) :
    let J := reportJT q y
    let L := reportLT N
    let H := J+num 8
    (Γ ⊢[PRAAx] le j (two*(S*H))) → (Γ ⊢[PRAAx] le (S*H) (j+S*num 8)) →
    (Γ ⊢[PRAAx] le j (S*H+S*num 8)) → (Γ ⊢[PRAAx] le (num 4*radiusDenominator q J*height i S) S) →
    (Γ ⊢[PRAAx] minimumAt q J (resolutionT q L H) S H i j) := by
  intro J L H hj lo hi near
  let E := radiusDenominator q J
  let o := axisSelected q J L S i j
  let s := binaryLength (num 8*(two*E))
  let t := targetClock q o J S H j+s
  let k := prescribedStage q J L
  have hE := radius_positive (Γ := Γ) q J
  have four := le_congr (Common.mul_one_right (num 4)) (.eqRefl _) (mul_le_mul_left (num 4) hE)
  have chart := RetainedUniformReportCollar.chart_of_quarter_width S i
    (le_trans (mul_le_mul_right (height i S) four) near)
  apply RetainedOriginalUniformCollar.selected_minimum q J L S i j E hE (RetainedLowOrdinateBudget.precision_pays q y N hq)
  intro live hk pay
  exact RetainedHorizontalVertexDistance.stored_vertex q o J S H i j E s t k hq.wk live hS.wk
    chart.andE₁.wk chart.andE₂.wk hj.wk (le_refl _) hE.wk (le_add_left _ _) hk pay near.wk
    (scaled_lower q o J S H j t hq.wk live hS.wk lo.wk hi.wk (le_add_right _ _))

theorem minimum_of_outside (q y N S i j : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hS : Γ ⊢[PRAAx] le one S) :
    let J := reportJT q y
    let H := J+num 8
    let T := minimumAt q J (resolutionT q (reportLT N) H) S H i j
    (Γ ⊢[PRAAx] le j (two*(S*H))) → (Γ ⊢[PRAAx] outside q J S i j ⟶ T) → (Γ ⊢[PRAAx] T) := by
  intro J H T hj tail
  let a := S*H
  let b := S*num 8
  let X := num 4*radiusDenominator q J*height i S
  refine (lt_or_le (j+b) a).orE (tail.wk.impE (.orI₁ Prf.hyp0)) ?_
  let Δ := le a (j+b) :: Γ
  refine (lt_or_le (Γ := Δ) (a+b) j).orE (tail.wk.wk.impE (.orI₂ (.orI₁ Prf.hyp0))) ?_
  let Θ := le j (a+b) :: Δ
  refine (lt_or_le (Γ := Θ) S X).orE (tail.wk.wk.wk.impE (.orI₂ (.orI₂ Prf.hyp0))) ?_
  exact minimum q y N S i j hq.wk.wk.wk hS.wk.wk.wk hj.wk.wk.wk
    (Prf.hyp0 (Γ := Γ) (φ := le a (j+b))).wk.wk (Prf.hyp0 (Γ := Δ) (φ := le j (a+b))).wk Prf.hyp0

theorem polynomial_minimum (q y N S i j : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hS : Γ ⊢[PRAAx] le one S) :
    let J := reportJT q y
    let H := J+num 8
    let A := (unit (num 854)*pw (succ q) (num 10))*pw (size q J) (num 5)
    (Γ ⊢[PRAAx] le j (two*(S*H))) → (Γ ⊢[PRAAx] le (S*H) (j+S*num 8)) →
    (Γ ⊢[PRAAx] le j (S*H+S*num 8)) → (Γ ⊢[PRAAx] le (A*height i S) S) →
    (Γ ⊢[PRAAx] minimumAt q J (resolutionT q (reportLT N) H) S H i j) := by
  intro J H A hj lo hi near
  exact minimum q y N S i j hq hS hj lo hi
    (le_trans (mul_le_mul_right (height i S) (RetainedLowOrdinateBudget.spatial_bound q J hq)) near)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLowOrdinateReport
