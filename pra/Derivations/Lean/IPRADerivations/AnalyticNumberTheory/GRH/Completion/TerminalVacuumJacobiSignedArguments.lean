import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSignedGeometry
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiVerticalArguments

/-! The independent signed radial and phase linearizations combine
to the actual complex displacement times the Fourier slope. -/

set_option autoImplicit false
set_option maxHeartbeats 300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSignedArguments

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (code re im eval_re_code eval_im_code oneCode)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianFourierPhasePoint (native)
open GaussianRationalHorner (qmul qadd qadd_canonical qmul_canonical qmul_represents ofGaussian_represents)
open GaussianRootAlgebra (equal_of_values re_zero im_zero re_one im_one re_add im_add
  re_mul im_mul re_scale im_scale re_neg im_neg)
open GaussianSineProductImaginaryLogDerivative (axisNumerator)
open TerminalVacuumJacobiCoefficient (numerator denominator)
open TerminalVacuumJacobiGaugeSamples (denominator_positive)
open TerminalVacuumJacobiNativeSlope (signedSlope)
open TerminalVacuumJacobiPhaseLinear (angleNumerator angleDenominator)
open TerminalVacuumJacobiSignedGeometry (realCoordinate displacement displacementNumerator)
open TerminalVacuumJacobiSignedPhaseLinear (signed)
open TerminalVacuumJacobiSummand (phaseOrder order_positive)
open TerminalVacuumJacobiVerticalArguments (radialLinear radialNumerator argument_represents)
open TerminalVacuumJacobiVerticalPhase (linear)
open TwistThetaGaussianSchedule (piNumerator piDenominator pi_guard)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

private theorem radial_real (negative : Bool) (N c g : PTm n) (F v : ZT n)
    (sign : Γ ⊢[PRAAx] ZT.eq (F*v) (signed negative g)) :
    ZT.toZ Γ (re (radialNumerator negative (TerminalVacuumJacobiVerticalRadial.step N c one g))) =
      -(4*𝔞 c*𝔞 N*ZT.toZ Γ F*ZT.toZ Γ v) := by
  have e := ZT.toZ_eq sign
  cases negative <;>
    simp only [radialNumerator,TerminalVacuumJacobiVerticalRadial.step,signed,Bool.false_eq_true,
      if_false,if_true,re_neg,re_scale,re_one,ZT.toZ_ofNat,ZT.toZ_neg,ZT.toZ_mul] at e ⊢ <;>
    ipra_simps <;> linear_combination 4*𝔞 c*𝔞 N*e

private theorem radial_im (negative : Bool) (s : PTm n) :
    ZT.toZ Γ (im (radialNumerator negative s)) = 0 := by
  cases negative <;> simp only [radialNumerator,Bool.false_eq_true,if_false,if_true,im_neg,im_scale,
    im_one] <;> ring

private theorem phase_real (negative : Bool) (A : PTm n) :
    ZT.toZ Γ (re (native negative A)) = 0 := by
  cases negative <;> simp only [native,Bool.false_eq_true,if_false,if_true,axisNumerator,
    re_neg,eval_re_code,ZT.toZ_ofNat,Q.mk_zero,map_zero,neg_zero]

private theorem phase_im (negative : Bool) (h N g : PTm n) (F P : ZT n)
    (sign : Γ ⊢[PRAAx] ZT.eq (F*P) (signed negative g)) :
    ZT.toZ Γ (im (native negative (angleNumerator h (TerminalVacuumJacobiVerticalPhase.step N one g)))) =
      8*𝔞 N*𝔞(piNumerator h)*ZT.toZ Γ F*ZT.toZ Γ P := by
  have e := ZT.toZ_eq sign
  cases negative <;>
    simp only [native,axisNumerator,angleNumerator,TerminalVacuumJacobiVerticalPhase.step,signed,
      Bool.false_eq_true,if_false,if_true,im_neg,eval_im_code,ZT.toZ_ofNat,ZT.toZ_neg,ZT.toZ_mul] at e ⊢ <;>
    ipra_simps <;> linear_combination -8*𝔞 N*𝔞(piNumerator h)*e

/-- The two cleared linear arguments represent delta times the same
complex derivative multiplier for any signed coordinate step. -/
theorem argument_eq (phaseNegative radialNegative : Bool) (d h N gP gV : PTm n) (F u v : ZT n)
    (hN : Γ ⊢[PRAAx] le one N)
    (phaseSign : Γ ⊢[PRAAx] ZT.eq (F*realCoordinate u v) (signed phaseNegative gP))
    (radialSign : Γ ⊢[PRAAx] ZT.eq (F*v) (signed radialNegative gV)) :
    let c := numerator d h
    let e := denominator h
    let D := TerminalVacuumJacobiGaugeSamples.denominator N e
    Γ ⊢[PRAAx] qadd (radialLinear radialNegative N c one gV D) (linear phaseNegative h N one gP) ≐
      qmul (displacement d h N u v) (signedSlope h F) := by
  intro c e D
  let B := angleDenominator h (phaseOrder N)
  let K := N*(two*unit h)
  let E := piDenominator h
  let z := displacementNumerator d h u v
  let l := code (ZT.ofNat zero) (ZT.ofNat (piNumerator h)*F)
  have hE : Γ ⊢[PRAAx] le one E := (pi_guard h).andE₁
  have hI := Common.one_le_mul _ _ Common.one_le_two (unit_positive (Γ := Γ) h)
  have hK : Γ ⊢[PRAAx] le one K := Common.one_le_mul _ _ hN hI
  have he : Γ ⊢[PRAAx] le one e := Common.one_le_mul _ _ hE hI
  have hD := denominator_positive N e hN he
  have hB : Γ ⊢[PRAAx] le one B := Common.one_le_mul _ _ (order_positive N hN) hE
  have left := argument_represents phaseNegative radialNegative h N c one gP gV D hD hN
  have right := qmul_represents (displacement d h N u v) (signedSlope h F) z l K E hK hE
    (ofGaussian_represents z K hK) (ofGaussian_represents l E hE)
  apply GaussianFieldTactics.eq_of_reps (qadd_canonical _ _) (qmul_canonical _ _)
    (Common.one_le_mul _ _ hD hB) (Common.one_le_mul _ _ hK hE) left right
  apply equal_of_values
  · have read := radial_real radialNegative N c gV F v radialSign
    simp only [c,numerator] at read
    simp only [re_scale,re_add,re_mul,read,phase_real,
      c,e,D,B,K,E,z,l,numerator,denominator,TerminalVacuumJacobiGaugeSamples.denominator,
      displacementNumerator,angleDenominator,phaseOrder,eval_re_code,eval_im_code,ZT.toZ_ofNat,ZT.toZ_mul]
    ipra_simps
    ring
  · simp only [im_scale,im_add,im_mul,radial_im,phase_im phaseNegative h N gP F _ phaseSign,
      c,e,D,B,K,E,z,l,numerator,denominator,TerminalVacuumJacobiGaugeSamples.denominator,
      displacementNumerator,angleDenominator,phaseOrder,eval_re_code,eval_im_code,ZT.toZ_ofNat,ZT.toZ_mul]
    ipra_simps
    ring

#print axioms argument_eq

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSignedArguments
