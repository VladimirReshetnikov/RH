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
open ComplexLogarithmRemainder (code oneCode scale eval_re_code eval_im_code)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator)
open GaussianEulerIntegrandName (decayPoint)
open GaussianFourierPhasePoint (point native)
open GaussianPositiveRationalLogarithm (fraction)
open GaussianRationalHorner
  (qadd qmul ofGaussian represents qmul_represents ofGaussian_represents qadd_canonical qmul_canonical)
open GaussianRationalMetric (qnegative qnegative_represents)
open GaussianRootAlgebra (equal_of_values re_zero im_zero re_one im_one re_add im_add
  re_mul im_mul re_scale im_scale re_neg im_neg)
open GaussianRationalSyntheticDivision (qone)
open GaussianSineProductImaginaryLogDerivative (axisNumerator)
open TerminalVacuumJacobiCoefficient (root numerator denominator)
open TerminalVacuumJacobiComplexSlope (verticalSlope verticalNumerator)
open TerminalVacuumJacobiGaugeSamples (denominator_positive)
open TerminalVacuumJacobiNativeSlope (signedSlope)
open TerminalVacuumJacobiPhaseLinear (angleNumerator angleDenominator)
open TerminalVacuumJacobiSignedPhaseLinear (signed)
open TerminalVacuumJacobiSummand (phaseOrder order_positive)
open TerminalVacuumJacobiVerticalPhase (linear)
open TerminalVacuumJacobiVerticalRadial (linearFactor)
open TwistThetaGaussianSchedule (piNumerator piDenominator pi_guard)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def radialLinear (negative : Bool) (N c f u D : PTm n) :=
  let a := decayPoint (TerminalVacuumJacobiVerticalRadial.step N c f u) D
  if negative then qnegative a else a

theorem radial_factor (negative : Bool) (N c f u D : PTm n) :
    qadd qone (radialLinear negative N c f u D) = linearFactor negative N c f u D := by
  cases negative <;> rfl

def radialNumerator (negative : Bool) (s : PTm n) :=
  let r := ComplexLogarithmRemainder.neg (scale s oneCode)
  if negative then ComplexLogarithmRemainder.neg r else r

theorem argument_represents (phaseNegative radialNegative : Bool) (h N c f u v D : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hN : Γ ⊢[PRAAx] le one N) :
    let A := angleNumerator h (TerminalVacuumJacobiVerticalPhase.step N f u)
    let B := angleDenominator h (phaseOrder N)
    let s := TerminalVacuumJacobiVerticalRadial.step N c f v
    Γ ⊢[PRAAx] represents (qadd (radialLinear radialNegative N c f v D) (linear phaseNegative h N f u))
      (ComplexLogarithmRemainder.add (scale B (radialNumerator radialNegative s)) (scale D (native phaseNegative A)))
      (D*B) := by
  intro A B s
  have hB : Γ ⊢[PRAAx] le one B :=
    Common.one_le_mul _ _ (order_positive N hN) (pi_guard h).andE₁
  let w := scale s oneCode
  have realBase : Γ ⊢[PRAAx] represents (decayPoint s D) (ComplexLogarithmRemainder.neg w) D :=
    qnegative_represents _ _ _ (ofGaussian_represents w D hD)
  have real : Γ ⊢[PRAAx] represents (radialLinear radialNegative N c f v D) (radialNumerator radialNegative s) D := by
    cases radialNegative
    · exact realBase
    · exact qnegative_represents _ _ _ realBase
  exact GaussianFieldTactics.qadd_represents_cross hD hB real (ofGaussian_represents (native phaseNegative A) B hB)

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
  let B := angleDenominator h (phaseOrder N)
  have hB : Γ ⊢[PRAAx] le one B := Common.one_le_mul _ _ (order_positive N hN) hp
  have left := argument_represents negative negative h N c f u u D hD hN
  have right := qmul_represents (radiusPoint u N) (verticalSlope d h (signed negative f)) _ _ N e hN he
    (ofGaussian_represents (radiusNumerator u) N hN)
    (ofGaussian_represents (verticalNumerator d h (signed negative f)) e he)
  apply GaussianFieldTactics.eq_of_reps (qadd_canonical _ _) (qmul_canonical _ _)
    (Common.one_le_mul _ _ hD hB) (Common.one_le_mul _ _ hN he) left right
  apply equal_of_values
  all_goals
    cases negative <;>
      simp only [radialNumerator,c,e,D,B,native,axisNumerator,signed,verticalNumerator,
        radiusNumerator,oneCode,numerator,denominator,TerminalVacuumJacobiGaugeSamples.denominator,
        TerminalVacuumJacobiVerticalRadial.step,TerminalVacuumJacobiVerticalPhase.step,
        angleNumerator,angleDenominator,phaseOrder,Bool.false_eq_true,if_false,if_true,
        re_add,im_add,re_scale,im_scale,re_neg,im_neg,re_mul,im_mul,
        eval_re_code,eval_im_code,ZT.toZ_mul,ZT.toZ_neg,ZT.toZ_ofNat] <;>
      ipra_simps <;> ring

def displacementNumerator (d h u v : PTm n) :=
  code (ZT.ofNat (unit h*(two*u+v))) (ZT.ofNat (root d h*v))

def displacement (d h N u v : PTm n) :=
  ofGaussian (displacementNumerator d h u v) (N*(two*unit h))

/-- The native radial and wrapped phase linear terms sum to the
actual complex displacement times the signed Fourier slope. -/
theorem argument_eq_at (negative : Bool) (d h N f u v : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    let c := numerator d h
    let e := denominator h
    let D := TerminalVacuumJacobiGaugeSamples.denominator N e
    Γ ⊢[PRAAx] qadd (radialLinear negative N c f v D) (linear negative h N f (two*u+v)) ≐
      qmul (displacement d h N u v) (signedSlope h (signed negative f)) := by
  intro c e D
  let B := angleDenominator h (phaseOrder N)
  let K := N*(two*unit h)
  let F := piDenominator h
  let z := displacementNumerator d h u v
  let l := code (ZT.ofNat zero) (ZT.ofNat (piNumerator h)*signed negative f)
  have hF : Γ ⊢[PRAAx] le one F := (pi_guard h).andE₁
  have hI := Common.one_le_mul _ _ Common.one_le_two (unit_positive (Γ := Γ) h)
  have hK : Γ ⊢[PRAAx] le one K := Common.one_le_mul _ _ hN hI
  have he : Γ ⊢[PRAAx] le one e := Common.one_le_mul _ _ hF hI
  have hD := denominator_positive N e hN he
  have hB : Γ ⊢[PRAAx] le one B := Common.one_le_mul _ _ (order_positive N hN) hF
  have left := argument_represents negative negative h N c f (two*u+v) v D hD hN
  have right := qmul_represents (displacement d h N u v) (signedSlope h (signed negative f)) z l K F hK hF
    (ofGaussian_represents z K hK) (ofGaussian_represents l F hF)
  apply GaussianFieldTactics.eq_of_reps (qadd_canonical _ _) (qmul_canonical _ _)
    (Common.one_le_mul _ _ hD hB) (Common.one_le_mul _ _ hK hF) left right
  apply equal_of_values
  all_goals
    cases negative <;>
      simp only [radialNumerator,c,e,D,B,K,F,z,l,native,axisNumerator,signed,displacementNumerator,
        oneCode,numerator,denominator,TerminalVacuumJacobiGaugeSamples.denominator,
        TerminalVacuumJacobiVerticalRadial.step,TerminalVacuumJacobiVerticalPhase.step,
        angleNumerator,angleDenominator,phaseOrder,Bool.false_eq_true,if_false,if_true,
        re_add,im_add,re_scale,im_scale,re_neg,im_neg,re_mul,im_mul,
        eval_re_code,eval_im_code,ZT.toZ_mul,ZT.toZ_neg,ZT.toZ_ofNat] <;>
      ipra_simps <;> ring

#print axioms argument_eq
#print axioms argument_eq_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiVerticalArguments
