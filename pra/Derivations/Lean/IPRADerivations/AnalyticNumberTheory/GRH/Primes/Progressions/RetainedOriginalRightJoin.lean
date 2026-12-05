import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedOriginalUniformCollar

/-! At the original counted scale, the horizontal collar includes all
remaining columns to the right of one before the reciprocal bound starts. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedOriginalRightJoin

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GaussianExponentialReference (unit_monotone)
open CountedGridResolutionTerm (precisionExponentT)
open RetainedAxisReportPrecision (size size_lower)
open PrincipalCanonicalCostBound (commonBase retained_bounds original_budget)
open PrincipalReportCostBound (Fits raise product digit dyadic)
open OneSidedReportScaleTerms (reportJT reportLT)
open RetainedOriginalUniformCollar (widthDenominator compactDenominator)
open RetainedReportLinearRateFloor (rate)
open RetainedEulerCenterReadback (stepDen)
open RetainedOffAxisReportCollar (doubledChart)
open LeanProofs.IPRA.Foundations.DemandClosure (maximum_le)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem small_factor (q y N x : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (h : Fits Γ (commonBase q (reportJT q y)) (x*unit (num 10)) 525 67) :
    Γ ⊢[PRAAx] le x (rate q (reportJT q y) (reportLT N)) := by
  let J := reportJT q y
  let L := reportLT N
  let e := RetainedReportRateFloor.rate q J L
  let E := precisionExponentT q L (J+num 8)
  let X := x*unit (num 10)
  let b := binaryLength X
  have ex : Γ ⊢[PRAAx] e+num 549 ≐ E :=
    (RetainedReportRateFloor.rate_paid q J L hq (QuarticTaylorBudgets.strictBinaryLength_positive _)).andE₂
  have charge := original_budget q y N X h
  have up : Γ ⊢[PRAAx] le (X*unit (num 539)) (unit E) :=
    le_trans (le_congr (.eqRefl _) (pw_add two b _).eqSymm
      (mul_le_mul_right (unit (num 539)) (binary_length_correct X).andE₁)) (unit_monotone charge)
  have scale : Γ ⊢[PRAAx] unit (num 10)*unit (num 539) ≐ unit (num 549) :=
    (pw_add two _ _).eqSymm.eqTrans (congrAp2 powF (by ipra_ring) (.eqRefl _))
  have left : Γ ⊢[PRAAx] X*unit (num 539) ≐ unit (num 549)*x :=
    (mul_assoc x _ _).eqTrans ((congrMul (.eqRefl _) scale).eqTrans (mul_comm _ _))
  have right : Γ ⊢[PRAAx] unit E ≐ unit (num 549)*unit e :=
    (congrAp2 powF ex.eqSymm (.eqRefl _)).eqTrans ((pw_add two _ _).eqTrans (mul_comm _ _))
  exact Common.mul_cancel_le (unit_positive _) (le_congr left right up)

/-- The collar width denominator never exceeds the original
exponential reciprocal rate, even at the smallest report inputs. -/
theorem width_le_rate (q y N : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    let J := reportJT q y
    Γ ⊢[PRAAx] le (widthDenominator q J) (rate q J (reportLT N)) := by
  intro J
  let V := commonBase q J
  let U := size q J
  let L := reportLT N
  let e := RetainedReportRateFloor.rate q J L
  let E := precisionExponentT q L (J+num 8)
  let R := PrincipalCanonicalCostBound.retainedRate q J
  let C := compactDenominator q J
  let D := stepDen q J (doubledChart J)
  let A := RetainedAxisCenter.centerDenominator q J
  let T := num 8*(two*D)
  let B := num 8*(two*A)
  have hU : Γ ⊢[PRAAx] le one U := le_trans (unit_positive _) (size_lower q y)
  have hV : Γ ⊢[PRAAx] le one V := le_trans hU
    (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right U (Common.one_le_succ (num 31))))
  have compact := retained_bounds q J hq
  have tw : Fits Γ V two 1 0 := le_congr (by ipra_ring : Γ ⊢[PRAAx] num 2 ≐ two) (.eqRefl _) (digit V 2 1 (by decide))
  have ar := small_factor q y N (two*R) hq (raise hV (by decide) (by decide)
    (product (product tw compact.1) (dyadic V 10)))
  have ac := small_factor q y N (num 4*C) hq (raise hV (by decide) (by decide)
    (product (product (digit V 4 2 (by decide)) compact.2) (dyadic V 10)))
  have ex : Γ ⊢[PRAAx] e+num 549 ≐ E :=
    (RetainedReportRateFloor.rate_paid q J L hq (QuarticTaylorBudgets.strictBinaryLength_positive _)).andE₂
  have bits := RetainedDoubledChartBudget.nine_bits (Γ := Γ) q J
  have axis := RetainedAxisReportPrecision.precision_pays_with_slack q y N (num 19) hq
    (le_of_eq_add (d := num 131) (by ipra_ring))
  have combined : Γ ⊢[PRAAx] le (binaryLength T+num 549) E :=
    le_trans (le_congr (.eqRefl _) (by ipra_ring : Γ ⊢[PRAAx] (binaryLength B+num 9)+num 549 ≐
      (binaryLength B+num 539)+num 19) (add_le_add_right (num 549) bits)) axis
  have rb : Γ ⊢[PRAAx] le (binaryLength T) e := le_of_add_le_add_right (le_congr (.eqRefl _) ex.eqSymm combined)
  have nd : Γ ⊢[PRAAx] le (num 4*D) T := le_of_eq_add (d := num 12*D) (by dsimp only [T]; ipra_ring)
  exact maximum_le ar (maximum_le ac (le_trans nd (le_trans (binary_length_correct T).andE₁ (unit_monotone rb))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedOriginalRightJoin
