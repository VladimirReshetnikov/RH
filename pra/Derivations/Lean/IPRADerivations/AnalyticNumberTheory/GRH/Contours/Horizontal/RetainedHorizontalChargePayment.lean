import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.OneSidedReportScaleTerms
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalReportCharge
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftCommonCharge
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Foundations.PowerTactics

/-! Pay the original horizontal harmonic charge inside iPRA using a
finite dyadic harmonic bound. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalChargePayment

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S hB)
open RetainedHorizontalReportCharge (chargeArgument denominator upperNumerator denominator_positive)
open RetainedLeftCommonCharge (chargeDenominator chargeNumerator)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A linear upper bound in the report height pays its literal computed
upper logarithmic charge. -/
theorem charge_le_linear (q J : PTm n) (hJ : Γ ⊢[PRAAx] le one J) :
    Γ ⊢[PRAAx] le (chargeNumerator q J) (num 16*((q+num 35)*J)) := by
  let P : PTm n := chargeDenominator
  let X := P*chargeArgument q J
  let F := Products.fact X
  let B := denominator q J P
  let A := upperNumerator q J P
  let J₁ := J+num 8
  let k := num 15+q+J₁+J₁
  have qBound : Γ ⊢[PRAAx] le q (pw two q) :=
    le_trans (le_succ_self q) (RationalClosure.succ_le_two_pow q)
  have JBound : Γ ⊢[PRAAx] le J₁ (pw two J₁) :=
    le_trans (le_succ_self J₁) (RationalClosure.succ_le_two_pow J₁)
  have CBound : Γ ⊢[PRAAx] le (num 25600) (pw two (num 15)) :=
    le_congr (.eqRefl _) (pw_numeral 2 15).eqSymm (by ipra_le! : Γ ⊢[PRAAx] le (num 25600) (num 32768))
  have product := Common.mul_le_mul (Common.mul_le_mul (Common.mul_le_mul CBound qBound) JBound) JBound
  have XBound : Γ ⊢[PRAAx] le X (pw two k) := by
    refine le_congr ?_ ?_ product
    · unfold X P chargeDenominator chargeArgument J₁
      ipra_ring
    · dsimp only [k]
      ipra_pow_eq
  have size : Γ ⊢[PRAAx] le (S X F) (succ k*F) :=
    le_trans (LeanProofs.IPRA.AnalyticNumberTheory.SumReindex.sum_le_bound hB XBound)
      (LeanProofs.IPRA.AnalyticNumberTheory.HarmonicUpper.harmonic_upper (k := k) F)
  have diff : Γ ⊢[PRAAx] le (monus (S X F) (S P F)) (succ k*F) :=
    le_trans (GaussianRationalMonicReconstruction.monus_le_left _ _) size
  let C := P*succ k+one
  have scaled : Γ ⊢[PRAAx] le A (F*C) := le_trans (add_le_add_right F (mul_le_mul_left P diff)) (by ipra_le! using [C])
  have dividend : Γ ⊢[PRAAx] le (P*A) (B*C) := le_congr (.eqRefl _) (mul_assoc P F C).eqSymm (mul_le_mul_left P scaled)
  have hBPos : Γ ⊢[PRAAx] le one B := denominator_positive q J P (by ipra_pos)
  have rounded : Γ ⊢[PRAAx] le (chargeNumerator q J) (succ C) := Division.quo_lt_of_lt_mul (Common.pos_of_one_le hBPos)
    (lt_of_le_of_lt dividend (Order.mul_lt_mul_left hBPos (Order.lt_succ_of_le (le_refl C))))
  exact le_trans rounded (by
    ipra_le! with [mul_le_mul_left (num 16*(q+num 33)) hJ] using [C, P, chargeDenominator, k, J₁])

private theorem charge_payment (q J y h C : PTm n)
    (hJ : Γ ⊢[PRAAx] le one J) (hh : Γ ⊢[PRAAx] le one h)
    (hC : Γ ⊢[PRAAx] le (num 4*C) (num 1000000))
    (height : Γ ⊢[PRAAx] le (num 1000000*pw (q+num 20) two*pw (y+h+one) (num 3)) J) :
    Γ ⊢[PRAAx] le (C*chargeNumerator q J*(pw (y+h) (num 3)+pw y (num 3)))
      (chargeDenominator*(h*(J*J))) := by
  let Y := y+h
  let Q := q+num 20
  let Z := pw Y (num 3)
  have charge : Γ ⊢[PRAAx] le (chargeNumerator q J) (num 32*Q*J) := by
    ipra_le! with [charge_le_linear q J hJ] using [Q]
  have pCap : Γ ⊢[PRAAx] le (Z+pw y (num 3)) (two*Z) := by
    ipra_le! with [pw_le_pw (num 3) (le_add_right y h)] using [Z, Y]
  have arch : Γ ⊢[PRAAx] le (num 4*C*Q*Z) J := by
    have base : Γ ⊢[PRAAx] le (num 4*C*Q) (num 1000000*pw Q two) := by
      ipra_le! with [mul_le_mul_right Q hC, Common.pw_two Q] using [Q]
    exact le_trans (Common.mul_le_mul base (pw_le_pw (num 3) (le_add_right Y one))) height
  ipra_le! with [mul_le_mul_left C (Common.mul_le_mul charge pCap),
    mul_le_mul_left (num 16*J) arch, mul_le_mul_right (num 16*(J*J)) hh] using [chargeDenominator, Z, Y, Q]

/-- The common report height reserves at least seven eighths of the
unit budget after paying either sharp horizontal exterior fold. -/
theorem sharp_exterior_payment (q J y h : PTm n)
    (hJ : Γ ⊢[PRAAx] le one J) (hh : Γ ⊢[PRAAx] le one h)
    (height : Γ ⊢[PRAAx] le (num 1000000*pw (q+num 20) two*pw (y+h+one) (num 3)) J) :
    Γ ⊢[PRAAx] le (num 8*(num 5100*chargeNumerator q J*(pw (y+h) (num 3)+pw y (num 3))))
      (chargeDenominator*(h*(J*J))) :=
  le_congr (by ipra_ring) (.eqRefl _) (charge_payment q J y h (num 40800) hJ hh (by ipra_le!) height)

open OneSidedReportScaleTerms (reportHT reportJT)

private theorem charge_payment_at_report (q y C : PTm n)
    (hh : Γ ⊢[PRAAx] le one (reportHT y)) (hC : Γ ⊢[PRAAx] le (num 4*C) (num 1000000)) :
    let J := reportJT q y
    let h := reportHT y
    Γ ⊢[PRAAx] le (C*chargeNumerator q J*(pw (y+h) (num 3)+pw y (num 3)))
      (chargeDenominator*(h*(J*J))) := by
  intro J h
  have hJ : Γ ⊢[PRAAx] le one J := by ipra_le! using [J, reportJT]
  have floor : Γ ⊢[PRAAx] le (num 1000000*pw (q+num 20) two*pw (y+h+one) (num 3)) J :=
    le_congr (congrMul (congrMul (pw_numeral 10 6) (.eqRefl _)) (.eqRefl _)) (.eqRefl _) (le_add_left _ _)
  exact charge_payment q J y h C hJ hh hC floor

/-- The scheduled report uses the same paid height and smoothing width. -/
theorem sharp_exterior_payment_at_report (q y : PTm n) (hh : Γ ⊢[PRAAx] le one (reportHT y)) :
    let J := reportJT q y
    let h := reportHT y
    Γ ⊢[PRAAx] le (num 8*(num 5100*chargeNumerator q J*(pw (y+h) (num 3)+pw y (num 3))))
      (chargeDenominator*(h*(J*J))) :=
  le_congr (by ipra_ring) (.eqRefl _) (charge_payment_at_report q y (num 40800) hh (by ipra_le!))

/-- The same original height pays either selected horizontal fold
within one quarter of the report's unit budget. -/
theorem selected_payment_at_report (q y : PTm n) (hh : Γ ⊢[PRAAx] le one (reportHT y)) :
    let J := reportJT q y
    let h := reportHT y
    Γ ⊢[PRAAx] le (num 4*(num 22080*chargeNumerator q J*(pw (y+h) (num 3)+pw y (num 3))))
      (chargeDenominator*(h*(J*J))) :=
  le_congr (by ipra_ring) (.eqRefl _) (charge_payment_at_report q y (num 88320) hh (by ipra_le!))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalChargePayment
