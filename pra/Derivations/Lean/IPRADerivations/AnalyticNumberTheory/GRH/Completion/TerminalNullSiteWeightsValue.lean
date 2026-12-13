import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSourceEvaluationFilling
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorLiftResidue

/-! Evaluate a filling with natural representatives of its integer coefficients.
The source radix is unrestricted, and the horizon fixes the exact sum length. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Fermat (subst_prime)
open GaussianRationalLowCoefficientConvolution (exponentCoefficient subst_exponentCoefficient)
open TerminalFillingPolynomialProduct (fillingPolynomial fillingHorizon subst_fillingPolynomial
  subst_fillingHorizon filling_polynomial_length)
open GaussianRationalHorner (evaluate)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def weightCoefficient : PTm 2 :=
  let q := fstT (var 1)
  let c := sndT (var 1)
  rem (integerLift q (exponentCoefficient (fstT c) (sndT c) (var 0))) q

theorem weight_coefficient_at (q C d i : PTm n) :
    Γ ⊢[PRAAx] inst2 weightCoefficient i (pairT q (pairT C d)) ≐
      rem (integerLift q (exponentCoefficient C d i)) q := by
  ipra_eval [weightCoefficient,subst_integerLift,subst_exponentCoefficient]

def weightValue (q F b r z : PTm n) :=
  VectorGrid.value weightCoefficient (succ (fillingHorizon F b r))
    (pairT q (pairT (fillingPolynomial F b r) (fillingHorizon F b r))) z
ipra_subst weightValue [VectorGrid.subst_value]

theorem weight_value (p k F b r z : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] qAgrees p k (visibleNat (weightValue (pw p k) F b r z))
      (evaluate (fillingPolynomial F b r) (visibleNat z)) := by
  unfold weightValue VectorGrid.value
  refine q_agree_congr (visible_sum _ _ _).eqSymm
    (SourceEvaluation.expansion _ _ _ (filling_polynomial_length _ _ _)).eqSymm ?_
  refine q_agree_sum _ _ _ _ _ _ _ hp ?_
  ipra_enter [_hi] with [hp] using [subst_prime,SourceEvaluation.subst_data,subst_pairT,
    subst_fillingPolynomial,subst_fillingHorizon,subst_visibleNat]
  rw [SourceEvaluation.embedded_at]
  refine q_agree_congr ((visible_congr ((SourceEvaluation.monomial_at _ _ _ _).eqTrans
    (congrMul (weight_coefficient_at _ _ _ _) (.eqRefl _)))).eqTrans (visible_mul _ _)).eqSymm
    (SourceEvaluation.body_at _ _ _ _).eqSymm ?_
  exact q_agree_mul hp (visible_integral _ _ hp) (visible_integral _ _ hp)
    (MinorLift.coefficient_residue _ _ _ _ _ _ hp)
    (q_agree_congr (.eqRefl _) (SourceEvaluation.natural_power _ _).eqSymm (q_agree_self _ _ hp))

#print axioms weight_coefficient_at
#print axioms weight_value

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead
