import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedOffAxisReportCollar
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedAxisCenter
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedAxisReportPrecision

/-! Compare the nonprincipal-square margin on the doubled chart with
the common real-axis margin. Nine extra precision bits cover the
original cubed shift at every doubled ordinate. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedDoubledChartBudget

open_ipra
open LeanProofs.IPRA.Analysis
open QuarticTaylorCoefficientProgram (anchor)
open RetainedTaylorDegreeBudget (magnitude blockSize outerNumerator radius_numerators)
open RetainedEulerCenterReadback (lipschitz squareCap stepDen)
open RetainedOffAxisReportCollar (doubledChart)
open RetainedAxisCenter (centerDenominator)
open NonrealEulerCenterPayment (requiredDenominator)
open RetainedReportRadiusBudget (binary_length_le_of_unit)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GaussianCoefficientNameBounds (unit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem anchor_doubled (J : PTm n) :
    Γ ⊢[PRAAx] le (anchor (doubledChart J)) (num 4*anchor J) := by
  let v := J+num 12
  have top : Γ ⊢[PRAAx] le (doubledChart J+num 12) (two*v) :=
    le_of_eq_add (d := num 4) (by dsimp only [doubledChart,v]; ipra_ring)
  have sq := (pw_mul_bases (Γ := Γ) two v two).eqTrans (congrMul (pw_numeral 2 2) (.eqRefl _))
  have h := mul_le_mul_left (pw two (num 10)) (le_congr (.eqRefl _) sq (pw_le_pw two top))
  exact le_congr (.eqRefl _) (by dsimp only [anchor,v]; ipra_ring) h

private theorem magnitude_doubled (q J : PTm n) :
    Γ ⊢[PRAAx] le (magnitude q (doubledChart J)) (num 16*magnitude q J) := by
  let a := succ (anchor J)
  have top := anchor_doubled (Γ := Γ) J
  have adj : Γ ⊢[PRAAx] le (succ (anchor (doubledChart J))) (num 4*a) := by
    dsimp only [a]
    ipra_le sl top + 3*sl (zero_le one)
  have sq := (pw_mul_bases (Γ := Γ) (num 4) a two).eqTrans (congrMul (pw_numeral 4 2) (.eqRefl _))
  have h := mul_le_mul_left (pw two (num 11)*succ q) (le_congr (.eqRefl _) sq (pw_le_pw two adj))
  exact le_congr (.eqRefl _) (by dsimp only [magnitude,a]; ipra_ring) h

private theorem outer_doubled (J : PTm n) :
    Γ ⊢[PRAAx] le (outerNumerator (doubledChart J)) (num 8*outerNumerator J) := by
  let B := outerNumerator J
  have a := mul_le_mul_left (pw two (num 7)) (anchor_doubled (Γ := Γ) J)
  have blocks : Γ ⊢[PRAAx] le (blockSize (doubledChart J)) (num 4*blockSize J) :=
    le_congr (.eqRefl _) (by dsimp only [blockSize]; ipra_ring) a
  have h := radius_numerators (Γ := Γ) J
  have grow : Γ ⊢[PRAAx] le (num 4*succ B) (num 8*B) := by ipra_le 4*sl h.andE₁
  exact le_trans (radius_numerators _).andE₂.andE₁
    (le_trans blocks (le_congr (congrMul (.eqRefl _) h.andE₂.andE₂.eqSymm) (.eqRefl _) grow))

theorem square_cap_doubled (q J : PTm n) :
    Γ ⊢[PRAAx] le (squareCap q (doubledChart J)) (num 128*squareCap q J) := by
  let b := magnitude q J*outerNumerator J
  let b' := magnitude q (doubledChart J)*outerNumerator (doubledChart J)
  have h : Γ ⊢[PRAAx] le b' (num 128*b) :=
    le_congr (.eqRefl _) (by dsimp only [b]; ipra_ring)
      (Common.mul_le_mul (magnitude_doubled (Γ := Γ) q J) (outer_doubled J))
  change Γ ⊢[PRAAx] le (two+b') (num 128*(two+b))
  ipra_le sl h + 254*sl (zero_le one)

/-- The smaller principal-factor constant in the all-ordinate
nonprincipal-square argument absorbs sixteen of the above 128. -/
theorem shift_doubled (q J : PTm n) :
    Γ ⊢[PRAAx] le (stepDen q J (doubledChart J)) (num 512*centerDenominator q J) := by
  let L := lipschitz q J
  let M := squareCap q J
  let M' := squareCap q (doubledChart J)
  let a := requiredDenominator (num 6*L) (M'*two)
  let b := requiredDenominator (num 12*L) (M*two)
  let V := pw (num 6*L) (num 4)
  have e : Γ ⊢[PRAAx] num 12*L ≐ two*(num 6*L) := by ipra_ring
  have k : Γ ⊢[PRAAx] pw (num 12*L) (num 4) ≐ num 16*V :=
    (congrAp2 powF (.eqRefl (num 4)) e).eqTrans
      ((pw_mul_bases _ _ (num 4)).eqTrans (congrMul (pw_numeral 2 4) (.eqRefl _)))
  have old : Γ ⊢[PRAAx] num 8*b ≐ num 8*((num 128*(num 16*V))*(M*two)) :=
    congrMul (.eqRefl _) (congrMul (congrMul (.eqRefl _) k) (.eqRefl _))
  have small : Γ ⊢[PRAAx] le a (num 8*b) :=
    le_congr (.eqRefl _) ((by ipra_ring : Γ ⊢[PRAAx] num 128*V*((num 128*M)*two) ≐
      num 8*((num 128*(num 16*V))*(M*two))).eqTrans old.eqSymm)
      (mul_le_mul_left (num 128*V) (mul_le_mul_right two (square_cap_doubled q J)))
  have paid : Γ ⊢[PRAAx] le (succ a) (num 8*succ b) := by ipra_le sl small + 7*sl (zero_le one)
  exact le_congr (.eqRefl _) ((pw_mul_bases _ _ (num 3)).eqTrans (congrMul (pw_numeral 8 3) (.eqRefl _)))
    (pw_le_pw (num 3) paid)

/-- The original rate for the nonprincipal square on the doubled chart
needs at most nine additional precision bits compared to the axis. -/
theorem nine_bits (q J : PTm n) :
    Γ ⊢[PRAAx] le (binaryLength (num 8*(two*stepDen q J (doubledChart J))))
      (binaryLength (num 8*(two*centerDenominator q J))+num 9) := by
  let A := centerDenominator q J
  let T := num 8*(two*A)
  let b := binaryLength T
  have h := mul_le_mul_left (num 8) (mul_le_mul_left two (shift_doubled (Γ := Γ) q J))
  have enlarge : Γ ⊢[PRAAx] le (num 8*(two*stepDen q J (doubledChart J))) (T*num 512) :=
    le_congr (.eqRefl _) (by dsimp only [T,A]; ipra_ring) h
  have k := mul_le_mul_right (num 512) (binary_length_correct (Γ := Γ) T).andE₁
  have pay : Γ ⊢[PRAAx] unit b*num 512 ≐ unit (b+num 9) :=
    (congrMul (.eqRefl _) (pw_numeral 2 9).eqSymm).eqTrans (pw_add two b (num 9)).eqSymm
  exact binary_length_le_of_unit _ _ (le_trans enlarge (le_congr (.eqRefl _) pay k))

open OneSidedReportScaleTerms (reportJT reportLT)

/-- Every original report pays the doubled-chart nonprincipal-square
margin at its actual counted precision. -/
theorem original_precision (q y N : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    let J := reportJT q y
    Γ ⊢[PRAAx] RetainedReportRadiusBudget.precisionPays q J (reportLT N) (two*stepDen q J (doubledChart J)) := by
  intro J
  let b := binaryLength (num 8*(two*centerDenominator q J))
  have delta := add_le_add_right (num 539) (nine_bits (Γ := Γ) q J)
  have stage := RetainedAxisReportPrecision.precision_pays_with_slack q y N (num 9) hq
    (le_of_eq_add (d := num 141) (by ipra_ring))
  exact le_trans (le_congr (.eqRefl _) (by ipra_ring : Γ ⊢[PRAAx] (b+num 9)+num 539 ≐ (b+num 539)+num 9) delta) stage

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedDoubledChartBudget
