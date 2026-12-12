import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealModelInitial
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ScheduleGuardsHorizon
import IPRADerivations.Foundations.PowerTactics

/-! A single initial demand pays the regularized germ and the
radius-64 Cauchy tail. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealInitialClock

open_ipra
open LeanProofs.IPRA.Analysis
open ActualScheduleClock (degreeProgram)
open GaussianCoefficientNameBounds (unit)
open GaussianRootSchedule (binaryLength binary_length_correct)
open RHContourRealModelError (errorNumerator)
open ScheduleGuardsHorizon (degree_floor degree_upper)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def cost (R S F M A0 AR A : PTm n) :=
  let base := errorNumerator R S F M zero A0 AR
  base+A0*AR+(one+(base+A))*two

def floor (R S F M A0 AR A : PTm n) :=
  num 5*(num 6+binaryLength (cost R S F M A0 AR A))

private theorem linear_error (R S F M A0 AR d : PTm n) :
    Γ ⊢[PRAAx] le (errorNumerator R S F M d A0 AR)
      (succ d*(errorNumerator R S F M zero A0 AR+A0*AR)) := by
  unfold errorNumerator
  ipra_rw [add_monus' d d]
  ipra_le!

theorem paid (R S F M A0 AR A t p x : PTm n)
    (hp : Γ ⊢[PRAAx] le (floor R S F M A0 AR A) p) :
    let d := inst3 degreeProgram t p x
    let cap := errorNumerator R S F M zero A0 AR+A
    Γ ⊢[PRAAx] le (errorNumerator R S F M d A0 AR*unit (p+two)) (pw (num 128) (succ d)) ⋏
      le ((one+cap)*two*unit (succ p)) (pw (num 64) (succ d)) := by
  intro d cap
  let X := cost R S F M A0 AR A
  let b := binaryLength X
  let q := succ d
  have hp5 : Γ ⊢[PRAAx] le (num 5) p := by ipra_le! with [hp] using [floor]
  have room : Γ ⊢[PRAAx] le (num 6+b) q := degree_floor t p x _ hp5 hp
  have upper : Γ ⊢[PRAAx] le p (num 5*q+num 4) := degree_upper t p x hp5
  have hX : Γ ⊢[PRAAx] le X (unit b) := (binary_length_correct _).andE₁
  have ePart : Γ ⊢[PRAAx] le (errorNumerator R S F M zero A0 AR+A0*AR) X := by
    exact le_add_right _ _
  have capPart : Γ ⊢[PRAAx] le ((one+cap)*two) X := by
    exact le_add_left _ _
  have hq : Γ ⊢[PRAAx] le q (unit q) := le_trans (le_succ_self q) (RationalClosure.succ_le_two_pow q)
  have errBound : Γ ⊢[PRAAx] le (errorNumerator R S F M d A0 AR*unit (p+two))
      (unit q*unit b*unit (p+two)) :=
    mul_le_mul_right _ (le_trans (linear_error R S F M A0 AR d)
      (Common.mul_le_mul hq (le_trans ePart hX)))
  have capBound : Γ ⊢[PRAAx] le ((one+cap)*two*unit (succ p)) (unit b*unit (succ p)) :=
    mul_le_mul_right _ (le_trans capPart hX)
  have eRoom : Γ ⊢[PRAAx] le (q+b+(p+two)) (num 7*q) := by ipra_le! with [room,upper]
  have cRoom : Γ ⊢[PRAAx] le (b+succ p) (num 6*q) := by ipra_le! with [room,upper]
  have ep : Γ ⊢[PRAAx] unit q*unit b*unit (p+two) ≐ unit (q+b+(p+two)) := by ipra_pow_eq using [unit]
  have cp : Γ ⊢[PRAAx] unit b*unit (succ p) ≐ unit (b+succ p) := by ipra_pow_eq using [unit]
  have eScale : Γ ⊢[PRAAx] unit (num 7*q) ≐ pw (num 128) q := by ipra_pow_eq using [unit]
  have cScale : Γ ⊢[PRAAx] unit (num 6*q) ≐ pw (num 64) q := by ipra_pow_eq using [unit]
  exact .andI (le_trans (le_congr (.eqRefl _) ep errBound)
    (le_congr (.eqRefl _) eScale (pw_le_pw_exp Common.one_le_two eRoom)))
    (le_trans (le_congr (.eqRefl _) cp capBound)
      (le_congr (.eqRefl _) cScale (pw_le_pw_exp Common.one_le_two cRoom)))

#print axioms paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealInitialClock
