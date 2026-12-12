import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiComplexSlope
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiVerticalRadial
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiVerticalPhase
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics

/-! The two native factors of one vertical step have the joint
complex linear coefficient dictated by the CM chart. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiVerticalArguments

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (oneCode scale eval_re_code eval_im_code)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator)
open GaussianEulerIntegrandName (decayPoint)
open GaussianFourierPhasePoint (point native)
open GaussianPositiveRationalLogarithm (fraction)
open GaussianRationalHorner
  (qadd qmul represents qmul_represents ofGaussian_represents qadd_canonical qmul_canonical)
open GaussianRationalMetric (qnegative qnegative_represents)
open GaussianRootAlgebra (equal_of_values re_zero im_zero re_one im_one re_add im_add
  re_mul im_mul re_scale im_scale re_neg im_neg)
open GaussianRationalSyntheticDivision (qone)
open GaussianSineProductImaginaryLogDerivative (axisNumerator)
open TerminalVacuumJacobiCoefficient (numerator denominator)
open TerminalVacuumJacobiComplexSlope (verticalSlope verticalNumerator)
open TerminalVacuumJacobiGaugeSamples (denominator_positive)
open TerminalVacuumJacobiPhaseLinear (angleNumerator angleDenominator)
open TerminalVacuumJacobiSignedPhaseLinear (signed)
open TerminalVacuumJacobiSummand (phaseOrder order_positive)
open TerminalVacuumJacobiVerticalPhase (linear)
open TerminalVacuumJacobiVerticalRadial (linearFactor)
open TwistThetaGaussianSchedule (pi_guard)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def radialLinear (negative : Bool) (N c f u D : PTm n) :=
  let a := decayPoint (TerminalVacuumJacobiVerticalRadial.step N c f u) D
  if negative then qnegative a else a

theorem radial_factor (negative : Bool) (N c f u D : PTm n) :
    qadd qone (radialLinear negative N c f u D) = linearFactor negative N c f u D := by
  cases negative <;> rfl

/-- At the actual Gaussian and pi sample, the joint linear argument
is the vertical physical step times its Fourier derivative. -/
theorem argument_eq (negative : Bool) (d h N f u : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    let c := numerator d h
    let e := denominator h
    let D := TerminalVacuumJacobiGaugeSamples.denominator N e
    Γ ⊢[PRAAx] qadd (radialLinear negative N c f u D) (linear negative h N f u) ≐
      qmul (radiusPoint u N) (verticalSlope d h (signed negative f)) := by
  intro c e D
  have hp := (pi_guard (Γ := Γ) h).andE₁
  have he : Γ ⊢[PRAAx] le one e :=
    Common.one_le_mul _ _ hp (Common.one_le_mul _ _ Common.one_le_two (unit_positive h))
  have hD : Γ ⊢[PRAAx] le one D := denominator_positive N e hN he
  let A := angleNumerator h (TerminalVacuumJacobiVerticalPhase.step N f u)
  let B := angleDenominator h (phaseOrder N)
  let v := TerminalVacuumJacobiVerticalRadial.step N c f u
  let w := scale v oneCode
  let r := ComplexLogarithmRemainder.neg w
  let rn := if negative then ComplexLogarithmRemainder.neg r else r
  have hB : Γ ⊢[PRAAx] le one B :=
    Common.one_le_mul _ _ (order_positive N hN) hp
  have realBase : Γ ⊢[PRAAx] represents (decayPoint v D) r D :=
    qnegative_represents _ _ _ (ofGaussian_represents w D hD)
  have real : Γ ⊢[PRAAx] represents (radialLinear negative N c f u D) rn D := by
    cases negative
    · exact realBase
    · exact qnegative_represents _ _ _ realBase
  have imag := ofGaussian_represents (native negative A) B hB
  have left := GaussianFieldTactics.qadd_represents_cross hD hB real imag
  have right := qmul_represents (radiusPoint u N) (verticalSlope d h (signed negative f)) _ _ N e hN he
    (ofGaussian_represents (radiusNumerator u) N hN)
    (ofGaussian_represents (verticalNumerator d h (signed negative f)) e he)
  apply GaussianFieldTactics.eq_of_reps (qadd_canonical _ _) (qmul_canonical _ _)
    (Common.one_le_mul _ _ hD hB) (Common.one_le_mul _ _ hN he) left right
  apply equal_of_values
  all_goals
    cases negative <;>
      simp only [rn,r,w,v,c,e,D,A,B,native,axisNumerator,signed,verticalNumerator,
        radiusNumerator,oneCode,numerator,denominator,TerminalVacuumJacobiGaugeSamples.denominator,
        TerminalVacuumJacobiVerticalRadial.step,TerminalVacuumJacobiVerticalPhase.step,
        angleNumerator,angleDenominator,phaseOrder,Bool.false_eq_true,if_false,if_true,
        re_add,im_add,re_scale,im_scale,re_neg,im_neg,re_mul,im_mul,
        eval_re_code,eval_im_code,ZT.toZ_mul,ZT.toZ_neg,ZT.toZ_ofNat] <;>
      ipra_simps <;> ring

#print axioms argument_eq

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiVerticalArguments
