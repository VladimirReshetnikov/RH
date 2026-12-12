import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiNativeSlope

/-! Both coordinate slopes use the same frozen CM parameter. The
vertical real part is the literal radial coefficient, and the
vertical imaginary part is half the horizontal imaginary slope. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiComplexSlope

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (code eval_re_code eval_im_code)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalHorner
  (qmul ofGaussian ofGaussian_canonical ofGaussian_represents canonical_unique qmul_canonical
   qmul_represents represents_congr)
open GaussianRootAlgebra (equal_of_values re_mul im_mul)
open TerminalVacuumJacobiCoefficient (root numerator denominator)
open TerminalVacuumJacobiNativeSlope (signedSlope)
open TwistThetaGaussianSchedule (piNumerator piDenominator pi_guard)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def betaNumerator (d h : PTm n) :=
  code (ZT.ofNat (unit h)) (ZT.ofNat (root d h))

def betaSample (d h : PTm n) :=
  ofGaussian (betaNumerator d h) (two*unit h)

def verticalNumerator (d h : PTm n) (f : ZT n) :=
  code (-(ZT.ofNat (numerator d h)*f)) (ZT.ofNat (piNumerator h*unit h)*f)

def verticalSlope (d h : PTm n) (f : ZT n) :=
  ofGaussian (verticalNumerator d h f) (denominator h)

/-- The actual signed vertical slope is the horizontal complex slope
times the original observation of the CM chart generator. -/
theorem vertical_eq (d h : PTm n) (f : ZT n) :
    Γ ⊢[PRAAx] verticalSlope d h f ≐ qmul (signedSlope h f) (betaSample d h) := by
  let A := piDenominator h
  let B := two*unit h
  let x := code (ZT.ofNat zero) (ZT.ofNat (piNumerator h)*f)
  let y := betaNumerator d h
  let z := verticalNumerator d h f
  have hA := (pi_guard (Γ := Γ) h).andE₁
  have hB : Γ ⊢[PRAAx] le one B := Common.one_le_mul _ _ Common.one_le_two (unit_positive h)
  have hD := Common.one_le_mul _ _ hA hB
  have mul := qmul_represents (signedSlope h f) (betaSample d h) x y A B hA hB
    (ofGaussian_represents x A hA) (ofGaussian_represents y B hB)
  have image : Γ ⊢[PRAAx] GaussianRootAlgebra.equal (ComplexLogarithmRemainder.mul x y) z := by
    apply equal_of_values
    all_goals
      simp only [x,y,z,betaNumerator,verticalNumerator,numerator,re_mul,im_mul,
        eval_re_code,eval_im_code,ZT.toZ_mul,ZT.toZ_neg,ZT.toZ_ofNat]
      ipra_simps
      ring
  exact (canonical_unique _ _ z (A*B)
    (qmul_canonical _ _) (ofGaussian_canonical z _ hD) hD
    (represents_congr (.eqRefl _) image (.eqRefl _) mul) (ofGaussian_represents z _ hD)).eqSymm

#print axioms vertical_eq

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiComplexSlope
